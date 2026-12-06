import { byId } from './dom.js';
import type {
  Board, CaptureEntry, CaptureMove, Color, ConfirmMode, GameState,
  Move, Pos, RematchMap, Role, Room, RoomMeta, Sequence, SimpleEntry, SimpleMove, Step,
  UsernameClaim, Winner
} from './types.js';
import './admin.js';

const SIZE = 8;
const DIRS: ReadonlyArray<readonly [number, number]> = [[-1,-1],[-1,1],[1,-1],[1,1]];
let board: Board = [];
let current: Color = 'black'; // black moves up (row decreasing), gray moves down
let selected: Pos | null = null;
let legalMoves: Move[] = [];
let mandatoryPieces: CaptureEntry[] = [];
let chainActive = false;
let gameOver = false;
let isAIGame = false;
let isOnline = false;      // true while playing a Firebase room
let myColor: Color = 'black';     // my side in an online match
let flipped = false;       // guest sees the board rotated 180 degrees
let animating = false;     // replaying the opponent's move
let turnSteps: Sequence = [];        // steps of my turn in progress
let localMoveNo = -1;      // last move number applied locally
let gameNo = 0;            // increments on every rematch
let gameStartMs: number | null = null;    // server time the current game started (for history)
let turnStartedAtSrv = 0;  // server-time start of the current turn
const ANIM_DURATION = 1.4;
const animStart = Date.now();
const TURN_TIME_LIMIT = 25;
let turnTimeLeft = TURN_TIME_LIMIT;
let turnTimerInterval: ReturnType<typeof setInterval> | undefined;
function updateTurnTimerDisplay(){
  const turnTimerEl = byId('turnTimer');
  if (turnTimerEl) turnTimerEl.textContent = String(turnTimeLeft);
}
function startTurnTimer(){
  clearInterval(turnTimerInterval);
  if (isOnline){ startOnlineTimer(); return; }
  turnTimeLeft = TURN_TIME_LIMIT;
  updateTurnTimerDisplay();
  turnTimerInterval = setInterval(() => {
    turnTimeLeft--;
    updateTurnTimerDisplay();
    if (turnTimeLeft <= 0){
      clearInterval(turnTimerInterval);
      gameOver = true;
      const winnerColor = current==='black' ? 'gray' : 'black';
      showWinnerScreen(winnerColor);
    }
  }, 1000);
}
function stopTurnTimer(){
  clearInterval(turnTimerInterval);
}
let audioCtx: AudioContext | null = null;
let moveBuffer: AudioBuffer | null = null;
let captureBuffer: AudioBuffer | null = null;
function getAudioContext(): AudioContext {
  if (!audioCtx){
    audioCtx = new (window.AudioContext || window.webkitAudioContext!)();
  }
  if (audioCtx.state === 'suspended'){
    audioCtx.resume();
  }
  return audioCtx;
}
function buildMoveBuffer(ctx: AudioContext): AudioBuffer {
  const duration = 0.09;
  const sampleRate = ctx.sampleRate;
  const buffer = ctx.createBuffer(1, sampleRate * duration, sampleRate);
  const data = buffer.getChannelData(0);
  for (let i=0; i<data.length; i++){
    const t = i / sampleRate;
    const env = Math.exp(-t * 40);
    data[i] = Math.sin(2 * Math.PI * 620 * t) * env * 0.5;
  }
  return buffer;
}
function buildCaptureBuffer(ctx: AudioContext): AudioBuffer {
  const duration = 0.22;
  const sampleRate = ctx.sampleRate;
  const buffer = ctx.createBuffer(1, sampleRate * duration, sampleRate);
  const data = buffer.getChannelData(0);
  for (let i=0; i<data.length; i++){
    const t = i / sampleRate;
    const env = Math.exp(-t * 14);
    const tone = Math.sin(2 * Math.PI * 180 * t) * 0.6;
    const noise = (Math.random() * 2 - 1) * 0.4;
    data[i] = (tone + noise) * env;
  }
  return buffer;
}
function preloadSounds(){
  const ctx = getAudioContext();
  if (!moveBuffer) moveBuffer = buildMoveBuffer(ctx);
  if (!captureBuffer) captureBuffer = buildCaptureBuffer(ctx);
}
function playBuffer(buffer: AudioBuffer | null){
  if (!buffer) return;
  const ctx = getAudioContext();
  const source = ctx.createBufferSource();
  source.buffer = buffer;
  source.connect(ctx.destination);
  source.start(0);
}
function playMoveSound(){
  playBuffer(moveBuffer);
}
function playCaptureSound(){
  playBuffer(captureBuffer);
}
function inBounds(r: number, c: number): boolean { return r>=0 && r<SIZE && c>=0 && c<SIZE; }
function initBoard(){
  board = Array.from({length:SIZE}, () => Array(SIZE).fill(null));
  for (let r=0;r<SIZE;r++){
    for (let c=0;c<SIZE;c++){
      if ((r+c)%2===1){
        if (r<3) board[r][c] = {color:'gray', king:false};
        else if (r>4) board[r][c] = {color:'black', king:false};
      }
    }
  }
}
function getCaptures(r: number, c: number): CaptureMove[] {
  const piece = board[r][c];
  const caps: CaptureMove[] = [];
  if (!piece) return caps;
  if (piece.king){
    for (const [dr,dc] of DIRS){
      let step=1, foundEnemy=false, er=-1, ec=-1;
      while(true){
        const rr=r+dr*step, cc=c+dc*step;
        if (!inBounds(rr,cc)) break;
        const p = board[rr][cc];
        if (!foundEnemy){
          if (p===null){ step++; continue; }
          if (p.color===piece.color) break;
          foundEnemy=true; er=rr; ec=cc; step++;
          continue;
        } else {
          if (p===null){
            caps.push({toRow:rr, toCol:cc, capRow:er, capCol:ec});
            step++; continue;
          } else break;
        }
      }
    }
  } else {
    for (const [dr,dc] of DIRS){
      const mr=r+dr, mc=c+dc;
      const lr=r+2*dr, lc=c+2*dc;
      if (!inBounds(lr,lc)) continue;
      const mid = inBounds(mr,mc) ? board[mr][mc] : null;
      if (mid && mid.color!==piece.color && board[lr][lc]===null){
        caps.push({toRow:lr, toCol:lc, capRow:mr, capCol:mc});
      }
    }
  }
  return caps;
}
function getSimpleMoves(r: number, c: number): SimpleMove[] {
  const piece = board[r][c];
  const moves: SimpleMove[] = [];
  if (!piece) return moves;
  if (piece.king){
    for (const [dr,dc] of DIRS){
      let step=1;
      while(true){
        const rr=r+dr*step, cc=c+dc*step;
        if (!inBounds(rr,cc) || board[rr][cc]!==null) break;
        moves.push({toRow:rr, toCol:cc});
        step++;
      }
    }
  } else {
    const dir = piece.color==='black' ? -1 : 1;
    for (const dc of [-1,1]){
      const rr=r+dir, cc=c+dc;
      if (inBounds(rr,cc) && board[rr][cc]===null) moves.push({toRow:rr, toCol:cc});
    }
  }
  return moves;
}
function allCapturesFor(color: Color): CaptureEntry[] {
  const list: CaptureEntry[] = [];
  for (let r=0;r<SIZE;r++) for (let c=0;c<SIZE;c++){
    const p = board[r][c];
    if (p && p.color===color){
      const caps = getCaptures(r,c);
      if (caps.length) list.push({r,c,caps});
    }
  }
  return list;
}
function allSimpleFor(color: Color): SimpleEntry[] {
  const list: SimpleEntry[] = [];
  for (let r=0;r<SIZE;r++) for (let c=0;c<SIZE;c++){
    const p = board[r][c];
    if (p && p.color===color){
      const mv = getSimpleMoves(r,c);
      if (mv.length) list.push({r,c,moves:mv});
    }
  }
  return list;
}
function refreshMandatory(){
  mandatoryPieces = allCapturesFor(current);
}
function tryPromote(r: number, c: number): boolean {
  const piece = board[r][c];
  if (!piece || piece.king) return false;
  if ((piece.color==='black' && r===0) || (piece.color==='gray' && r===SIZE-1)){
    piece.king = true;
    return true;
  }
  return false;
}
function switchTurn(){
  current = current==='black' ? 'gray' : 'black';
  selected = null; legalMoves = []; chainActive = false;
  refreshMandatory();
  checkGameOver();
  if (!gameOver){
    startTurnTimer();
    if (isAIGame && current==='gray'){
      performAITurn();
    }
  }
}
function checkGameOver(){
  const caps = allCapturesFor(current);
  const simples = allSimpleFor(current);
  if (caps.length===0 && simples.length===0){
    gameOver = true;
    const winnerColor = current==='black' ? 'gray' : 'black';
    showWinnerScreen(winnerColor);
  }
}
function selectPiece(r: number, c: number){
  const piece = board[r][c];
  if (!piece || piece.color!==current) return;
  if (mandatoryPieces.length>0){
    const entry = mandatoryPieces.find(m=>m.r===r && m.c===c);
    if (!entry) return;
    selected = {r,c};
    legalMoves = entry.caps;
  } else {
    const mv = getSimpleMoves(r,c);
    if (!mv.length) return;
    selected = {r,c};
    legalMoves = mv;
  }
  render();
}
function movePiece(dest: Move){
  const {r,c} = selected!;
  const piece = board[r][c];
  const isCapture = dest.capRow!==undefined;
  if (isCapture){ playCaptureSound(); } else { playMoveSound(); }
  board[r][c] = null;
  board[dest.toRow][dest.toCol] = piece;
  if (isCapture){
    board[dest.capRow!][dest.capCol!] = null;
  }
  const promoted = tryPromote(dest.toRow, dest.toCol);
  if (isOnline){
    const st: Step = {fromR:r, fromC:c, toRow:dest.toRow, toCol:dest.toCol};
    if (isCapture){ st.capRow = dest.capRow; st.capCol = dest.capCol; }
    turnSteps.push(st);
  }
  if (isCapture && !promoted){
    const further = getCaptures(dest.toRow, dest.toCol);
    if (further.length){
      selected = {r:dest.toRow, c:dest.toCol};
      legalMoves = further;
      chainActive = true;
      render();
      return;
    }
  }
  if (isOnline){
    submitOnlineMove();
    render();
    return;
  }
  switchTurn();
  render();
}
function handleCellTap(r: number, c: number){
  if (gameOver) return;
  if (isOnline && (current!==myColor || animating)) return;
  if (selected){
    const mv = legalMoves.find(m=>m.toRow===r && m.toCol===c);
    if (mv){ movePiece(mv); return; }
    if (chainActive) return;
  }
  selectPiece(r,c);
}
function render(){
  const boardEl = byId('board');
  boardEl.innerHTML = '';
  const mandatoryKeys = new Set(mandatoryPieces.map(m => m.r+','+m.c));
  for (let ri=0;ri<SIZE;ri++){
    for (let ci=0;ci<SIZE;ci++){
      const r = flipped ? SIZE-1-ri : ri;
      const c = flipped ? SIZE-1-ci : ci;
      const cell = document.createElement('div');
      cell.className = 'cell ' + (((r+c)%2===0) ? 'light' : 'dark');
      if (selected && selected.r===r && selected.c===c) cell.classList.add('selected');
      const piece = board[r][c];
      if (piece){
        const pEl = document.createElement('div');
        const isMovable = (!isOnline || (current===myColor && !animating)) && !(isAIGame && current==='gray') && (mandatoryPieces.length>0 ? mandatoryKeys.has(r+','+c) : piece.color===current);
        pEl.className = 'piece ' + piece.color + (piece.king ? ' king' : '') + (isMovable ? ' movable' : '');
        if (isMovable){
          const elapsed = ((Date.now() - animStart) / 1000) % ANIM_DURATION;
          pEl.style.animationDelay = '-' + elapsed + 's';
        }
        cell.appendChild(pEl);
      }
      if (selected && legalMoves.some(m=>m.toRow===r && m.toCol===c)){
        const dot = document.createElement('div');
        dot.className = 'dot';
        cell.appendChild(dot);
      }
      cell.addEventListener('click', () => handleCellTap(r,c));
      boardEl.appendChild(cell);
    }
  }
}
function cloneBoard(b: Board): Board {
  return b.map(row => row.map(cell => cell ? {color:cell.color, king:cell.king} : null));
}
function boardGetCaptures(b: Board, r: number, c: number): CaptureMove[] {
  const piece = b[r][c];
  const caps: CaptureMove[] = [];
  if (!piece) return caps;
  if (piece.king){
    for (const [dr,dc] of DIRS){
      let step=1, foundEnemy=false, er=-1, ec=-1;
      while(true){
        const rr=r+dr*step, cc=c+dc*step;
        if (!inBounds(rr,cc)) break;
        const p = b[rr][cc];
        if (!foundEnemy){
          if (p===null){ step++; continue; }
          if (p.color===piece.color) break;
          foundEnemy=true; er=rr; ec=cc; step++;
          continue;
        } else {
          if (p===null){
            caps.push({toRow:rr, toCol:cc, capRow:er, capCol:ec});
            step++; continue;
          } else break;
        }
      }
    }
  } else {
    for (const [dr,dc] of DIRS){
      const mr=r+dr, mc=c+dc;
      const lr=r+2*dr, lc=c+2*dc;
      if (!inBounds(lr,lc)) continue;
      const mid = inBounds(mr,mc) ? b[mr][mc] : null;
      if (mid && mid.color!==piece.color && b[lr][lc]===null){
        caps.push({toRow:lr, toCol:lc, capRow:mr, capCol:mc});
      }
    }
  }
  return caps;
}
function boardGetSimpleMoves(b: Board, r: number, c: number): SimpleMove[] {
  const piece = b[r][c];
  const moves: SimpleMove[] = [];
  if (!piece) return moves;
  if (piece.king){
    for (const [dr,dc] of DIRS){
      let step=1;
      while(true){
        const rr=r+dr*step, cc=c+dc*step;
        if (!inBounds(rr,cc) || b[rr][cc]!==null) break;
        moves.push({toRow:rr, toCol:cc});
        step++;
      }
    }
  } else {
    const dir = piece.color==='black' ? -1 : 1;
    for (const dc of [-1,1]){
      const rr=r+dir, cc=c+dc;
      if (inBounds(rr,cc) && b[rr][cc]===null) moves.push({toRow:rr, toCol:cc});
    }
  }
  return moves;
}
function boardAllCapturesFor(b: Board, color: Color): CaptureEntry[] {
  const list: CaptureEntry[] = [];
  for (let r=0;r<SIZE;r++) for (let c=0;c<SIZE;c++){
    const p = b[r][c];
    if (p && p.color===color){
      const caps = boardGetCaptures(b,r,c);
      if (caps.length) list.push({r,c,caps});
    }
  }
  return list;
}
function boardAllSimpleFor(b: Board, color: Color): SimpleEntry[] {
  const list: SimpleEntry[] = [];
  for (let r=0;r<SIZE;r++) for (let c=0;c<SIZE;c++){
    const p = b[r][c];
    if (p && p.color===color){
      const mv = boardGetSimpleMoves(b,r,c);
      if (mv.length) list.push({r,c,moves:mv});
    }
  }
  return list;
}
function boardTryPromote(b: Board, r: number, c: number): boolean {
  const piece = b[r][c];
  if (!piece || piece.king) return false;
  if ((piece.color==='black' && r===0) || (piece.color==='gray' && r===SIZE-1)){
    piece.king = true;
    return true;
  }
  return false;
}
function generateCaptureSequences(b: Board, r: number, c: number, path: Sequence): Sequence[] {
  const caps = boardGetCaptures(b, r, c);
  if (!caps.length) return [path];
  const sequences: Sequence[] = [];
  for (const cap of caps){
    const nb = cloneBoard(b);
    const piece = nb[r][c];
    nb[r][c] = null;
    nb[cap.toRow][cap.toCol] = piece;
    nb[cap.capRow][cap.capCol] = null;
    const step: Step = {fromR:r, fromC:c, toRow:cap.toRow, toCol:cap.toCol, capRow:cap.capRow, capCol:cap.capCol};
    const promoted = boardTryPromote(nb, cap.toRow, cap.toCol);
    if (promoted){
      sequences.push([...path, step]);
    } else {
      sequences.push(...generateCaptureSequences(nb, cap.toRow, cap.toCol, [...path, step]));
    }
  }
  return sequences;
}
function generateFullMoves(b: Board, color: Color): Sequence[] {
  const captures = boardAllCapturesFor(b, color);
  if (captures.length){
    const sequences: Sequence[] = [];
    for (const entry of captures){
      sequences.push(...generateCaptureSequences(b, entry.r, entry.c, []));
    }
    return sequences;
  }
  const simples = boardAllSimpleFor(b, color);
  const moves: Sequence[] = [];
  for (const entry of simples){
    for (const mv of entry.moves){
      moves.push([{fromR:entry.r, fromC:entry.c, toRow:mv.toRow, toCol:mv.toCol}]);
    }
  }
  return moves;
}
function applyFullMove(b: Board, sequence: Sequence): Board {
  const nb = cloneBoard(b);
  for (const step of sequence){
    const piece = nb[step.fromR][step.fromC];
    nb[step.fromR][step.fromC] = null;
    nb[step.toRow][step.toCol] = piece;
    if (step.capRow!==undefined){
      nb[step.capRow][step.capCol!] = null;
    }
  }
  const last = sequence[sequence.length-1];
  boardTryPromote(nb, last.toRow, last.toCol);
  return nb;
}
function evaluateBoard(b: Board, color: Color): number {
  let score = 0;
  for (let r=0;r<SIZE;r++){
    for (let c=0;c<SIZE;c++){
      const p = b[r][c];
      if (!p) continue;
      let val = p.king ? 5.5 : 3;
      if (!p.king){
        val += (p.color==='black' ? (SIZE-1-r) : r) * 0.08;
      }
      val += (3.5 - Math.abs(c-3.5)) * 0.03;
      if (r===0 || r===SIZE-1 || c===0 || c===SIZE-1) val -= 0.05;
      score += (p.color===color) ? val : -val;
    }
  }
  const opp = color==='black' ? 'gray' : 'black';
  const myMobility = generateFullMoves(b, color).length;
  const oppMobility = generateFullMoves(b, opp).length;
  score += (myMobility - oppMobility) * 0.04;
  return score;
}
let aiSearchDeadline = Infinity;
function minimaxSearch(b: Board, depth: number, alpha: number, beta: number, maximizing: boolean, aiColor: Color, humanColor: Color): number {
  const color = maximizing ? aiColor : humanColor;
  const moves = generateFullMoves(b, color);
  if (moves.length===0){
    return maximizing ? (-1000 + depth) : (1000 - depth);
  }
  if (depth===0){
    return evaluateBoard(b, aiColor);
  }
  if (Date.now() > aiSearchDeadline){
    return evaluateBoard(b, aiColor);
  }
  if (maximizing){
    let best = -Infinity;
    for (const seq of moves){
      const nb = applyFullMove(b, seq);
      const val = minimaxSearch(nb, depth-1, alpha, beta, false, aiColor, humanColor);
      if (val > best) best = val;
      if (val > alpha) alpha = val;
      if (beta <= alpha) break;
    }
    return best;
  } else {
    let best = Infinity;
    for (const seq of moves){
      const nb = applyFullMove(b, seq);
      const val = minimaxSearch(nb, depth-1, alpha, beta, true, aiColor, humanColor);
      if (val < best) best = val;
      if (val < beta) beta = val;
      if (beta <= alpha) break;
    }
    return best;
  }
}
function shuffleArray<T>(arr: T[]): T[] {
  for (let i=arr.length-1; i>0; i--){
    const j = Math.floor(Math.random()*(i+1));
    [arr[i],arr[j]] = [arr[j],arr[i]];
  }
  return arr;
}
function chooseAIMove(b: Board, color: Color): Sequence | null {
  const humanColor = color==='black' ? 'gray' : 'black';
  let moves = generateFullMoves(b, color);
  if (!moves.length) return null;
  moves = shuffleArray(moves.slice());
  const depth = 4 + Math.floor(Math.random()*3);
  const styleJitter = (Math.random() - 0.5) * 0.4;
  const sliceMs = Math.max(8, 300 / moves.length);
  const scored = moves.map(seq => {
    const nb = applyFullMove(b, seq);
    aiSearchDeadline = Date.now() + sliceMs;
    const positional = minimaxSearch(nb, depth-1, -Infinity, Infinity, false, color, humanColor);
    const noise = Math.random() * 0.2;
    const chainBonus = (seq.length - 1) * styleJitter;
    return {seq, val: positional + noise + chainBonus};
  });
  aiSearchDeadline = Infinity;
  scored.sort((a,z) => z.val - a.val);
  const best = scored[0].val;
  const topCandidates = scored.filter(s => (best - s.val) < 0.35);
  return topCandidates[Math.floor(Math.random()*topCandidates.length)].seq;
}
function performAIStep(sequence: Sequence, idx: number){
  if (gameOver) return;
  if (idx >= sequence.length){
    switchTurn();
    render();
    return;
  }
  const step = sequence[idx];
  const piece = board[step.fromR][step.fromC];
  const isCapture = step.capRow !== undefined;
  if (isCapture){ playCaptureSound(); } else { playMoveSound(); }
  board[step.fromR][step.fromC] = null;
  board[step.toRow][step.toCol] = piece;
  if (isCapture){
    board[step.capRow!][step.capCol!] = null;
  }
  tryPromote(step.toRow, step.toCol);
  render();
  setTimeout(() => performAIStep(sequence, idx+1), isCapture ? 420 : 300);
}
function performAITurn(){
  if (gameOver) return;
  setTimeout(() => {
    if (gameOver) return;
    const sequence = chooseAIMove(board, 'gray');
    if (!sequence || !sequence.length) return;
    performAIStep(sequence, 0);
  }, 500 + Math.random()*400);
}
initBoard();
refreshMandatory();
render();
const chatBubble = byId('chatBubble');
const chatPage = byId('chatPage');
const chatBack = byId('chatBack');
const chatMessages = byId('chatMessages');
const chatInput = byId<HTMLInputElement>('chatInput');
const chatSend = byId('chatSend');
const chatBadge = byId('chatBadge');
let unreadChat = 0;
function updateChatBadge(){
  if (unreadChat > 0){
    chatBadge.textContent = unreadChat > 99 ? '99+' : String(unreadChat);
    chatBadge.classList.add('show');
  } else {
    chatBadge.textContent = '';
    chatBadge.classList.remove('show');
  }
}
function clearChatBadge(){
  unreadChat = 0;
  updateChatBadge();
}
chatBubble.addEventListener('click', () => {
  chatPage.classList.add('open');
  clearChatBadge();
});
chatBack.addEventListener('click', () => {
  chatPage.classList.remove('open');
});
function sendChatMessage(){
  const text = chatInput.value.trim();
  if (!text) return;
  if (isOnline){
    sendOnlineChat(text);
    chatInput.value = '';
    return;
  }
  const msg = document.createElement('div');
  msg.className = 'chatMsg me';
  msg.textContent = text;
  chatMessages.appendChild(msg);
  chatMessages.scrollTop = chatMessages.scrollHeight;
  chatInput.value = '';
}
chatSend.addEventListener('click', sendChatMessage);
chatInput.addEventListener('keydown', (e) => {
  if (e.key === 'Enter') sendChatMessage();
});
const landingScreen = byId('landingScreen');
const playButton = byId<HTMLButtonElement>('playButton');
const gameWrap = byId('wrap');
const modeScreen = byId('modeScreen');
const hostBtn = byId('hostBtn');
const joinBtn = byId('joinBtn');
const aiBtn = byId('aiBtn');
const backBtn = byId('backBtn');
const hostScreen = byId('hostScreen');
const roomIdDisplay = byId('roomIdDisplay');
const hostBackBtn = byId('hostBackBtn');
const joinScreen = byId('joinScreen');
const roomIdInput = byId<HTMLInputElement>('roomIdInput');
const joinBackBtn = byId('joinBackBtn');
const joinConfirmBtn = byId<HTMLButtonElement>('joinConfirmBtn');
function startMatch(skipTimer?: boolean){
  preloadSounds();
  modeScreen.classList.remove('open');
  hostScreen.classList.remove('open');
  joinScreen.classList.remove('open');
  landingScreen.classList.add('hidden');
  gameWrap.classList.remove('hiddenWrap');
  gameWrap.classList.add('fadeIn');
  if (!skipTimer) startTurnTimer();
}
playButton.addEventListener('click', () => {
  isAIGame = false;
  document.body.classList.remove('aiMode');
  landingScreen.classList.add('hidden');
  modeScreen.classList.add('open');
});
function generateRoomId(){
  let id;
  do {
    id = Math.floor(Math.random()*900) + 100;
  } while (id === 666);
  return id;
}
hostBtn.addEventListener('click', () => {
  roomIdDisplay.textContent = '...';
  modeScreen.classList.remove('open');
  hostScreen.classList.add('open');
  hostRoom();
});
joinBtn.addEventListener('click', () => {
  roomIdInput.value = '';
  modeScreen.classList.remove('open');
  joinScreen.classList.add('open');
});
aiBtn.addEventListener('click', () => { isAIGame = true; document.body.classList.add('aiMode'); startMatch(); });
hostBackBtn.addEventListener('click', () => {
  cancelHostRoom();
  hostScreen.classList.remove('open');
  modeScreen.classList.add('open');
});
joinBackBtn.addEventListener('click', () => {
  joinScreen.classList.remove('open');
  modeScreen.classList.add('open');
});
roomIdInput.addEventListener('input', () => {
  roomIdInput.value = roomIdInput.value.replace(/\D/g, '').slice(0, 3);
});
joinConfirmBtn.addEventListener('click', () => {
  joinRoom(roomIdInput.value);
});
backBtn.addEventListener('click', () => {
  modeScreen.classList.remove('open');
  landingScreen.classList.remove('hidden');
});
const landingAvatar = byId('landingAvatar');
const profileModal = byId('profileModal');
const profileAvatarBig = byId('profileAvatarBig');
const usernameInput = byId<HTMLInputElement>('usernameInput');
const profileSaveBtn = byId('profileSaveBtn');
const profileBackBtn = byId('profileBackBtn');
let username = 'Player';
try {
  const savedName = localStorage.getItem('dk_username');
  if (savedName){ username = savedName.slice(0, 10); playButton.disabled = false; }
} catch(e){}
function updateAvatarLetter(){
  const val = usernameInput.value.trim();
  const letter = val.length ? val.charAt(0).toUpperCase() : '';
  profileAvatarBig.textContent = letter;
}
landingAvatar.addEventListener('click', () => {
  usernameInput.value = username === 'Player' ? '' : username;
  updateAvatarLetter();
  profileModal.classList.add('open');
});
usernameInput.addEventListener('input', () => {
  if (usernameInput.value.length > 10){
    usernameInput.value = usernameInput.value.slice(0, 10);
  }
  updateAvatarLetter();
});
profileSaveBtn.addEventListener('click', () => {
  profileModal.classList.remove('open');
  const val = usernameInput.value.trim();
  const applyName = () => {
    username = val.length ? val.slice(0, 10) : 'Player';
    playButton.disabled = !val.length;
    profileModal.classList.remove('open');
  };
  if (!val.length){ releaseUsername(); applyName(); return; }
  const name = val.slice(0, 10);
  whenReady(() => {
    claimUsername(name, (ok, failed) => {
      if (ok){ saveUsername(name); applyName(); }
      else if (!failed){ toast('Username already taken'); }
    });
  }, () => { saveUsername(name); applyName(); });
});
profileBackBtn.addEventListener('click', () => {
  profileModal.classList.remove('open');
});
const winnerScreen = byId('winnerScreen');
const winnerName = byId('winnerName');
const trophyIcon = byId('trophyIcon');
const resultWord = byId('resultWord');
const confettiLeft = byId('confettiLeft');
const confettiRight = byId('confettiRight');
const rematchBtn = byId<HTMLButtonElement>('rematchBtn');
const menuBtn = byId('menuBtn');
const confettiColors = ['#f0c98a', '#d8b184', '#ffffff', '#2b6cf6', '#e0bc8f'];
function spawnConfettiBurst(container: HTMLElement, direction: 'left' | 'right'){
  for (let i=0; i<25; i++){
    const piece = document.createElement('div');
    piece.className = 'confettiPiece';
    const angle = direction==='left' ? (Math.random()*60 + 20) : (Math.random()*60 + 100);
    const distance = 200 + Math.random()*260;
    const rad = angle * Math.PI/180;
    const tx = Math.cos(rad) * distance;
    const ty = -Math.sin(rad) * distance;
    piece.style.setProperty('--tx', tx + 'px');
    piece.style.setProperty('--ty', ty + 'px');
    piece.style.setProperty('--rot', (Math.random()*720-360) + 'deg');
    piece.style.background = confettiColors[Math.floor(Math.random()*confettiColors.length)];
    piece.style.animationDelay = (Math.random()*0.3) + 's';
    container.appendChild(piece);
    setTimeout(() => piece.remove(), 2000);
  }
}
function showWinnerScreen(winnerColor: Winner, label?: string){
  stopTurnTimer();
  winnerName.textContent = label !== undefined ? label : (winnerColor==='black' ? username : 'Gray');
  if (winnerColor === 'black' || winnerColor === 'gray'){
    const youWon = winnerColor === (isOnline ? myColor : 'black');
    trophyIcon.textContent = youWon ? '🏆' : '☠️';
    resultWord.textContent = youWon ? 'VICTORY' : 'DEFEAT';
    resultWord.className = youWon ? 'victory' : 'defeat';
    winnerName.textContent = '';
  } else {
    trophyIcon.textContent = '🏆';
    resultWord.textContent = '';
    resultWord.className = '';
  }
  winnerScreen.classList.add('open');
  if (resultWord.className !== 'defeat'){
    spawnConfettiBurst(confettiLeft, 'left');
    spawnConfettiBurst(confettiRight, 'right');
  }
}
function resetGame(){
  initBoard();
  current = 'black';
  selected = null;
  legalMoves = [];
  mandatoryPieces = [];
  chainActive = false;
  gameOver = false;
  refreshMandatory();
  render();
}
rematchBtn.addEventListener('click', () => {
  if (isOnline){ requestRematch(); return; }
  winnerScreen.classList.remove('open');
  resetGame();
  startTurnTimer();
});
menuBtn.addEventListener('click', () => {
  if (isOnline) leaveOnline();
  winnerScreen.classList.remove('open');
  resetGame();
  stopTurnTimer();
  gameWrap.classList.add('hiddenWrap');
  gameWrap.classList.remove('fadeIn');
  landingScreen.classList.remove('hidden');
});
const surrenderBubble = byId('surrenderBubble');
const drawBubble = byId('drawBubble');
const confirmModal = byId('confirmModal');
const confirmText = byId('confirmText');
const confirmButtons = byId('confirmButtons');
const confirmYesBtn = byId('confirmYesBtn');
const confirmNoBtn = byId('confirmNoBtn');
const confirmLoading = byId('confirmLoading');
const confirmCancelBtn = byId('confirmCancelBtn');
let confirmMode: ConfirmMode | null = null;
function openConfirmModal(mode: 'surrender' | 'draw'){
  confirmMode = mode;
  confirmText.textContent = mode==='surrender' ? 'ARE YOU SURE?' : 'REQUEST DRAW?';
  confirmText.style.display = 'block';
  confirmButtons.style.display = 'flex';
  confirmLoading.style.display = 'none';
  confirmCancelBtn.style.display = 'none';
  confirmModal.classList.add('open');
  gameWrap.classList.add('blurred');
}
function closeConfirmModal(){
  confirmModal.classList.remove('open');
  confirmYesBtn.textContent = 'YES';
  confirmNoBtn.textContent = 'NO';
  gameWrap.classList.remove('blurred');
}
surrenderBubble.addEventListener('click', () => openConfirmModal('surrender'));
drawBubble.addEventListener('click', () => openConfirmModal('draw'));
confirmNoBtn.addEventListener('click', () => {
  if (confirmMode === 'drawIncoming') respondDraw(false);
  if (confirmMode === 'rematchIncoming') respondRematch(false);
  closeConfirmModal();
});
confirmYesBtn.addEventListener('click', () => {
  if (confirmMode === 'rematchIncoming'){
    respondRematch(true);
    closeConfirmModal();
    return;
  }
  if (confirmMode === 'drawIncoming'){
    respondDraw(true);
    closeConfirmModal();
    return;
  }
  if (isOnline && confirmMode === 'draw'){ sendDrawRequest(); }
  if (confirmMode === 'draw'){
    confirmText.style.display = 'none';
    confirmButtons.style.display = 'none';
    confirmText.textContent = 'Requesting';
    confirmText.style.display = 'block';
    confirmLoading.style.display = 'flex';
    confirmCancelBtn.style.display = 'block';
  } else {
    if (isOnline){
      closeConfirmModal();
      claimResult(myColor==='black' ? 'gray' : 'black', 'surrender');
      return;
    }
    closeConfirmModal();
    gameOver = true;
    const winnerColor = current==='black' ? 'gray' : 'black';
    showWinnerScreen(winnerColor);
  }
});
confirmCancelBtn.addEventListener('click', () => {
  if (isOnline && confirmMode === 'draw') cancelDrawRequest();
  closeConfirmModal();
});
/* =====================================================================
   FIREBASE REALTIME MULTIPLAYER LAYER
   ---------------------------------------------------------------------
   Everything below plugs into the original game code above. The
   original rules / AI / UI are untouched; online play reuses them.
   ===================================================================== */
// For Firebase JS SDK v7.20.0 and later, measurementId is optional
const firebaseConfig = {
  apiKey: "AIzaSyCpb7A9iOx-lpibus6IuCERiPU8otRvIQs",
  authDomain: "kings-12.firebaseapp.com",
  databaseURL: "https://kings-12-default-rtdb.asia-southeast1.firebasedatabase.app",
  projectId: "kings-12",
  storageBucket: "kings-12.firebasestorage.app",
  messagingSenderId: "316753834128",
  appId: "1:316753834128:web:86b6531e0d4f65aacfa815",
  measurementId: "G-1C6GKMK7SF"
};
const netToast = byId('netToast');
let toastTimer: ReturnType<typeof setTimeout> | undefined;
function toast(msg: string, sticky?: boolean){
  netToast.textContent = msg;
  netToast.classList.add('show');
  clearTimeout(toastTimer);
  if (!sticky) toastTimer = setTimeout(() => netToast.classList.remove('show'), 2600);
}
function hideToast(){
  clearTimeout(toastTimer);
  netToast.classList.remove('show');
}
let db: firebase.database.Database | null = null;
let auth: firebase.auth.Auth | null = null;
let myUid: string | null = null;
let netReady = false;
let serverOffset = 0;          // server clock - local clock (ms)
let rtt = 150;                 // smoothed round-trip estimate (ms)
let roomId: string | null = null;
let roomRef: firebase.database.Reference | null = null;
let myRole: Role | null = null;
let roomMeta: RoomMeta | null = null;
let matchStarted = false;
let listeners: Array<[firebase.database.Query, string, (snap: firebase.database.DataSnapshot) => void]> = [];
let pingTimer: ReturnType<typeof setInterval> | null = null;
let pendingState: GameState | null = null;       // state that arrived while a remote move was animating
let opponentGoneTimer: ReturnType<typeof setTimeout> | null = null;
let lastClaimAt = 0;
let rematchPending = false;
let rematchStarting = false;
let drawIncoming = false;
let rematchIncoming = false;
let lastRematch: RematchMap = {};
let wasOffline = false;
let attachTime = 0;
const readyQueue: Array<() => void> = [];
function serverNow(){ return Date.now() + serverOffset; }
function oppColor(): Color { return myColor === 'black' ? 'gray' : 'black'; }
function oppUid(): string | null {
  if (!roomMeta) return null;
  return myRole === 'host' ? (roomMeta.guest || null) : (roomMeta.host || null);
}
function timeoutGrace(){ return Math.min(5000, Math.max(1500, rtt * 2 + 800)); }
function listen(ref: firebase.database.Query, evt: string, fn: (snap: firebase.database.DataSnapshot) => void){
  ref.on(evt, fn);
  listeners.push([ref, evt, fn]);
}
function detachAll(){
  listeners.forEach(l => { try { l[0].off(l[1], l[2]); } catch(e){} });
  listeners = [];
}
/* ---------- serialization (compact 64-char board string) ---------- */
function serializeBoard(b: Board): string {
  let s = '';
  for (let r=0;r<SIZE;r++) for (let c=0;c<SIZE;c++){
    const p = b[r][c];
    s += !p ? '.' : (p.color==='black' ? (p.king ? 'B' : 'b') : (p.king ? 'G' : 'g'));
  }
  return s;
}
function deserializeBoard(str: string): Board {
  const b: Board = Array.from({length:SIZE}, () => Array(SIZE).fill(null));
  for (let i=0;i<64;i++){
    const ch = str.charAt(i);
    if (ch === '.') continue;
    b[Math.floor(i/SIZE)][i%SIZE] = {
      color: (ch==='b' || ch==='B') ? 'black' : 'gray',
      king: (ch==='B' || ch==='G')
    };
  }
  return b;
}
function initialBoardString(){
  let s = '';
  for (let r=0;r<SIZE;r++) for (let c=0;c<SIZE;c++){
    if ((r+c)%2===1){ s += r<3 ? 'g' : (r>4 ? 'b' : '.'); } else s += '.';
  }
  return s;
}
function freshState(gn: number, t: number): GameState {
  return { board: initialBoardString(), turn: 'black', moveNo: 0, gameNo: gn, turnStartedAt: t };
}
function toArray<T>(x: T[] | Record<string, T> | null | undefined): T[] { return Array.isArray(x) ? x : (x ? Object.values(x) : []); }
function normalizeSeq(x: GameState['lastMove']): Sequence {
  return toArray(x).map(s => ({fromR:s.fromR, fromC:s.fromC, toRow:s.toRow, toCol:s.toCol, capRow:s.capRow, capCol:s.capCol}));
}
function sameSeq(a: Sequence, b: Sequence): boolean {
  if (a.length !== b.length) return false;
  for (let i=0;i<a.length;i++){
    if (a[i].fromR!==b[i].fromR || a[i].fromC!==b[i].fromC || a[i].toRow!==b[i].toRow || a[i].toCol!==b[i].toCol) return false;
    if (a[i].capRow!==b[i].capRow || a[i].capCol!==b[i].capCol) return false;
  }
  return true;
}
function seqDuration(seq: Sequence): number {
  return seq.reduce((t, st) => t + (st.capRow !== undefined ? 420 : 300), 0);
}
function isStaleRoom(r: Room): boolean {
  const t = (r.state && r.state.turnStartedAt) || (r.meta && r.meta.createdAt) || 0;
  return serverNow() - t > 30*60*1000;
}
function effectiveStart(s: GameState): number {
  if (s.moveNo === 0 && s.gameNo === 1 && roomMeta && roomMeta.startedAt) return roomMeta.startedAt;
  return s.turnStartedAt;
}
/* ---------- session persistence (resume after refresh) ---------- */
function saveSession(){
  try { localStorage.setItem('dk_session', JSON.stringify({room: roomId, name: username})); } catch(e){}
}
function clearSession(){
  try { localStorage.removeItem('dk_session'); } catch(e){}
}
/* ---------- unique usernames (claimed in the database, saved locally) ---------- */
const USERNAME_HOLD_MS = 1800000;     // an offline player keeps their name for 30 min
let nameRef: firebase.database.Reference | null = null;
let nameConn: firebase.database.Reference | null = null;
function usernameKey(n: string): string {
  return Array.from(String(n).trim().toLowerCase())
    .map(ch => /[a-z0-9]/.test(ch) ? ch : '_' + ch.codePointAt(0)!.toString(16)).join('');
}
function saveUsername(n: string){
  try { localStorage.setItem('dk_username', n); localStorage.setItem('dk_username_at', String(serverNow())); } catch(e){}
}
function armUsername(){
  if (!nameRef) return;
  const r = nameRef, TS = firebase.database.ServerValue.TIMESTAMP;
  r.onDisconnect().update({online: false, t: TS}).then(() => r.update({online: true, t: TS})).catch(() => {});
}
function holdUsername(key: string){
  if (nameRef && nameRef.key !== key){
    nameRef.onDisconnect().cancel();
    nameRef.remove().catch(() => {});
  }
  nameRef = db!.ref('usernames/' + key);
  armUsername();
  if (!nameConn){
    nameConn = db!.ref('.info/connected');
    nameConn.on('value', snap => { if (snap.val() === true) armUsername(); });
  }
}
function releaseUsername(){
  let n = null;
  try { n = localStorage.getItem('dk_username'); localStorage.removeItem('dk_username'); } catch(e){}
  if (nameRef){
    nameRef.onDisconnect().cancel();
    nameRef.remove().catch(() => {});
    nameRef = null;
  } else if (db && myUid && n){
    db.ref('usernames/' + usernameKey(n)).remove().catch(() => {});
  }
}
function claimUsername(name: string, cb: (ok: boolean, failed?: boolean) => void){
  const key = usernameKey(name);
  const ref = db!.ref('usernames/' + key);
  primed(ref, (snap, done) => {
    ref.transaction(cur => {
      if (cur && cur.uid !== myUid && (cur.online || serverNow() - cur.t < USERNAME_HOLD_MS)) return;
      return {uid: myUid, name: name, online: true, t: serverNow()};
    }, (err, committed) => {
      done();
      if (err){ toast('Could not verify username'); cb(false, true); return; }
      if (committed){
        let prev = null;
        try { prev = localStorage.getItem('dk_username'); } catch(e){}
        if (prev && usernameKey(prev) !== key) db!.ref('usernames/' + usernameKey(prev)).remove().catch(() => {});
        holdUsername(key);
      }
      cb(committed);
    }, false);
  });
}
function verifySavedUsername(){
  let n = null;
  try { n = localStorage.getItem('dk_username'); } catch(e){}
  if (!n) return;
  const proceed = () => claimUsername(n, (ok, failed) => {
    if (ok || failed) return;
    try { localStorage.removeItem('dk_username'); } catch(e){}
    username = 'Player';
    usernameInput.value = '';
    updateAvatarLetter();
    playButton.disabled = true;
    toast('Username "' + n + '" is taken, choose another');
  });
  db!.ref('settings/usernamesResetAt').once('value').then(s => {
    let at = 0;
    try { at = Number(localStorage.getItem('dk_username_at')) || 0; } catch(e){}
    const resetAt = s.val() || 0;
    if (resetAt && at < resetAt){
      try { localStorage.removeItem('dk_username'); localStorage.removeItem('dk_username_at'); } catch(e){}
      username = 'Player';
      usernameInput.value = '';
      updateAvatarLetter();
      playButton.disabled = true;
      return;
    }
    proceed();
  }).catch(proceed);
}
/* ---------- init: Firebase app + anonymous auth + clock offset ---------- */
function whenReady(fn: () => void, onFail?: () => void){
  if (!db){ toast('Multiplayer unavailable (offline)'); if (onFail) onFail(); return; }
  if (netReady){ fn(); return; }
  toast('Connecting...', true);
  readyQueue.push(fn);
}
function onAuthReady(){
  if (netReady) return;
  netReady = true;
  db!.ref('.info/serverTimeOffset').on('value', s => { serverOffset = s.val() || 0; });
  if (readyQueue.length) hideToast();
  readyQueue.splice(0).forEach(f => f());
  verifySavedUsername();
  tryResume();
}
function initFirebase(){
  if (typeof firebase === 'undefined'){ console.warn('Firebase SDK not loaded'); return; }
  try {
    firebase.initializeApp(firebaseConfig);
    db = firebase.database();
    auth = firebase.auth();
    auth.onAuthStateChanged(user => {
      if (user){ myUid = user.uid; onAuthReady(); }
    });
    auth.signInAnonymously().catch(err => {
      console.warn('Anonymous sign-in failed (enable it in Firebase console > Authentication):', err);
      let u = null;
      try { u = localStorage.getItem('dk_uid'); } catch(e){}
      if (!u){
        u = 'u' + Math.random().toString(36).slice(2) + Date.now().toString(36);
        try { localStorage.setItem('dk_uid', u); } catch(e){}
      }
      myUid = u;
      onAuthReady();
    });
  } catch(e){
    console.warn('Firebase init failed', e);
    db = null;
  }
}
/* ---------- room lifecycle: host ---------- */
function primed(ref: firebase.database.Reference, run: (snap: firebase.database.DataSnapshot, done: () => void) => void){
  const keep = () => {};
  ref.on('value', keep);
  ref.once('value').then(
    snap => run(snap, () => ref.off('value', keep)),
    () => { ref.off('value', keep); toast('Connection error'); }
  );
}
function hostRoom(attempt = 0){

  whenReady(() => {
    if (!hostScreen.classList.contains('open')) return;
    if (attempt > 12){ roomIdDisplay.textContent = '-'; toast('No free rooms, try again'); return; }
    const id = String(generateRoomId());
    const ref = db!.ref('rooms/' + id);
    primed(ref, (snap, done) => {
      const cur = snap.val();
      if (cur && !isStaleRoom(cur)){ done(); hostRoom(attempt + 1); return; }
      const now = serverNow();
      ref.transaction(c => {
        if (c && !isStaleRoom(c)) return;
        return {
          meta: {host: myUid, hostName: username, status: 'waiting', createdAt: now},
          state: freshState(1, now)
        };
      }, (err, committed) => {
        done();
        if (err){ toast('Connection error'); return; }
        if (!committed){ hostRoom(attempt + 1); return; }
        if (!hostScreen.classList.contains('open')){ ref.remove(); return; }
        roomIdDisplay.textContent = id;
        attachRoom(id, 'host');
        ref.onDisconnect().remove();      // waiting room vanishes if host disappears
        toast('Waiting for opponent...', true);
      }, false);
    });
  }, () => { hostScreen.classList.remove('open'); modeScreen.classList.add('open'); });
}
function cancelHostRoom(){
  hideToast();
  if (roomRef && myRole === 'host' && !matchStarted){
    const r = roomRef;
    detachAll();
    r.onDisconnect().cancel();
    r.remove();
    roomRef = null; roomId = null; myRole = null; roomMeta = null;
  }
}
/* ---------- room lifecycle: join ---------- */
function joinRoom(raw: string){
  const id = String(raw || '').replace(/\D/g, '');
  if (id.length !== 3){ toast('Enter a 3-digit room ID'); return; }
  whenReady(() => {
    joinConfirmBtn.disabled = true;
    const metaRef = db!.ref('rooms/' + id + '/meta');
    primed(metaRef, (snap, done) => {
      let reason: 'notfound' | 'own' | 'full' | null = null;
      const t = serverNow();
      metaRef.transaction(cur => {
        if (!cur){ reason = 'notfound'; return; }
        if (cur.host === myUid){ reason = 'own'; return; }
        if (cur.guest && cur.guest !== myUid){ reason = 'full'; return; }
        if (cur.status !== 'waiting' && cur.guest !== myUid){ reason = 'full'; return; }
        cur.guest = myUid;
        cur.guestName = username;
        cur.status = 'playing';
        cur.startedAt = cur.startedAt || t;
        return cur;
      }, (err, committed) => {
        done();
        joinConfirmBtn.disabled = false;
        if (err){ toast('Connection error'); return; }
        if (!committed){
          toast(reason === 'full' ? 'Room is full' : (reason === 'own' ? "That's your room" : 'Room not found'));
          return;
        }
        attachRoom(id, 'guest');
      }, false);
    });
  });
}
function attachRoom(id: string, role: Role){
  detachAll();
  roomId = id; myRole = role; roomRef = db!.ref('rooms/' + id);
  matchStarted = false; roomMeta = null;
  listen(roomRef.child('meta'), 'value', snap => {
    const m = snap.val();
    if (!m){
      if (matchStarted && !gameOver) toast('Room closed');
      return;
    }
    roomMeta = m;
    if (m.guest && !matchStarted) beginMatch();
  });
}
function tryResume(){
  let s = null;
  try { s = JSON.parse(localStorage.getItem('dk_session') || 'null'); } catch(e){}
  if (!s || !s.room) return;
  db!.ref('rooms/' + s.room).once('value').then(snap => {
    const r = snap.val();
    const ok = r && r.meta && r.state && !r.state.winner && r.meta.guest &&
               (r.meta.host === myUid || r.meta.guest === myUid) &&
               !(r.left && Object.keys(r.left).length) && !isStaleRoom(r);
    if (!ok){ clearSession(); return; }
    if (s.name) username = s.name;
    attachRoom(s.room, r.meta.host === myUid ? 'host' : 'guest');
  }).catch(() => {});
}
/* ---------- match start: attach all realtime channels ---------- */
function beginMatch(){
  matchStarted = true;
  isOnline = true; isAIGame = false;
  document.body.classList.remove('aiMode');
  myColor = myRole === 'host' ? 'black' : 'gray';
  flipped = (myColor === 'gray');
  gameOver = false; localMoveNo = -1; gameNo = 0; animating = false;
  pendingState = null; turnSteps = []; rematchPending = false; rematchStarting = false; rematchIncoming = false; lastRematch = {};
  drawIncoming = false; wasOffline = false;
  attachTime = serverNow();
  chatMessages.innerHTML = '';
  clearChatBadge();
  initBoard(); current = 'black'; selected = null; legalMoves = []; chainActive = false;
  refreshMandatory(); render();
  if (myRole === 'host') roomRef!.onDisconnect().cancel();
  hideToast();
  saveSession();
  startMatch(true);
  const opp = oppUid();
  // 1) authoritative game state (moves, turn, clock, winner)
  listen(roomRef!.child('state'), 'value', onStateValue);
  // 2) connection + presence (onDisconnect marks me offline server-side)
  listen(db!.ref('.info/connected'), 'value', snap => {
    if (snap.val() === true){
      const p = roomRef!.child('presence/' + myUid);
      const TS = firebase.database.ServerValue.TIMESTAMP;
      p.onDisconnect().set({online: false, lastSeen: TS}).then(() => p.set({online: true, lastSeen: TS}));
      if (wasOffline){ wasOffline = false; toast('Back online'); }
    } else if (matchStarted){
      wasOffline = true;
      if (!gameOver) toast('Reconnecting...', true);
    }
  });
  if (opp){
    listen(roomRef!.child('presence/' + opp), 'value', snap => {
      const p = snap.val();
      if (p && p.online){
        if (opponentGoneTimer){ clearTimeout(opponentGoneTimer ?? undefined); opponentGoneTimer = null; toast('Opponent reconnected'); }
        return;
      }
      if (!(p && p.online === false) || gameOver || opponentGoneTimer) return;
      toast('Opponent disconnected...', true);
      opponentGoneTimer = setTimeout(() => {
        opponentGoneTimer = null;
        if (!gameOver) claimResult(myColor, 'disconnect');
      }, 30000);
    });
  }
  // 3) chat
  listen(roomRef!.child('chat').limitToLast(50), 'child_added', snap => {
    const m = snap.val();
    if (!m || typeof m.text !== 'string') return;
    const el = document.createElement('div');
    el.className = 'chatMsg ' + (m.uid === myUid ? 'me' : 'them');
    el.textContent = m.text;
    chatMessages.appendChild(el);
    chatMessages.scrollTop = chatMessages.scrollHeight;
    if (m.uid !== myUid && m.t && m.t > attachTime && !chatPage.classList.contains('open')){
      unreadChat++;
      updateChatBadge();
      toast('New message');
    }
  });
  // 4) draw offers
  listen(roomRef!.child('draw'), 'value', snap => {
    const d = snap.val();
    if (!d){
      if (drawIncoming){ drawIncoming = false; if (confirmMode === 'drawIncoming') closeConfirmModal(); }
      return;
    }
    if (d.from === myUid){
      if (d.status === 'declined'){
        closeConfirmModal();
        toast('Draw declined');
        roomRef!.child('draw').remove();
      }
      return;
    }
    if (d.status === 'pending' && !gameOver && !drawIncoming){
      drawIncoming = true;
      confirmMode = 'drawIncoming';
      confirmText.textContent = 'ACCEPT DRAW?';
      confirmText.style.display = 'block';
      confirmButtons.style.display = 'flex';
      confirmLoading.style.display = 'none';
      confirmCancelBtn.style.display = 'none';
      confirmModal.classList.add('open');
      gameWrap.classList.add('blurred');
    }
  });
  // 5) rematch handshake (host performs the reset once both agreed)
  listen(roomRef!.child('rematch'), 'value', snap => {
    const r = snap.val() || {};
    const o = oppUid();
    if (myRole === 'host' && gameOver && o && r[myUid!] && r[o] && !rematchStarting) hostStartRematch();
    lastRematch = r;
    if (r.declined && r.declined === o){
      rematchPending = false;
      rematchBtn.textContent = 'Rematch';
      toast('Rematch request declined.');
      roomRef!.child('rematch').remove();
      return;
    }
    checkIncomingRematch();
  });
  // 6) opponent left the room
  listen(roomRef!.child('left'), 'value', snap => {
    const l = snap.val() || {};
    const o = oppUid();
    if (o && l[o]){
      toast('Opponent left the room');
      lastRematch = {};
      rematchIncoming = false;
      if (confirmMode === 'rematchIncoming') closeConfirmModal();
      rematchBtn.disabled = true;
      rematchBtn.style.opacity = '0.5';
    }
  });
  // 7) latency probe: RTT of a tiny acknowledged write, smoothed
  clearInterval(pingTimer ?? undefined);
  pingTimer = setInterval(() => {
    if (!roomRef) return;
    const t0 = performance.now();
    roomRef.child('ping/' + myUid).set(Date.now(), err => {
      if (!err) rtt = rtt * 0.7 + (performance.now() - t0) * 0.3;
    });
  }, 5000);
}
/* ---------- state synchronisation ---------- */
function onStateValue(snap: firebase.database.DataSnapshot){
  const s = snap.val();
  if (!s || !isOnline) return;
  if (animating){ pendingState = s; return; }
  applyServerState(s);
}
function applyServerState(s: GameState){
  if (s.gameNo !== gameNo){ startFresh(s); return; }
  if (s.moveNo === localMoveNo){
    // echo of my own move, or a no-move update (timeout / surrender / draw)
    const st = effectiveStart(s);
    if (st !== turnStartedAtSrv && !s.winner){ turnStartedAtSrv = st; startTurnTimer(); }
    if (s.winner && !gameOver) finishFromState(s);
    return;
  }
  if (s.moveNo === localMoveNo + 1 && s.lastBy && s.lastBy !== myUid && s.lastMove){
    const seq = normalizeSeq(s.lastMove);
    const legal = seq.length && (s.turn === myColor || s.winner) &&
                  generateFullMoves(board, oppColor()).some(m => sameSeq(m, seq));
    if (!legal){
      if (s.winner){ hardSync(s); } else { claimResult(myColor, 'illegal'); }
      return;
    }
    playRemoteMove(s, seq);
    return;
  }
  hardSync(s);     // missed updates, rollback, reconnect: snapshot wins
}
function hardSync(s: GameState){
  board = deserializeBoard(s.board);
  current = s.turn;
  localMoveNo = s.moveNo;
  selected = null; legalMoves = []; chainActive = false; turnSteps = [];
  refreshMandatory();
  render();
  turnStartedAtSrv = effectiveStart(s);
  if (s.winner){ finishFromState(s); }
  else { gameOver = false; startTurnTimer(); }
}
function startFresh(s: GameState){
  gameNo = s.gameNo;
  gameStartMs = s.moveNo === 0 ? effectiveStart(s) : ((s.gameNo === 1 && roomMeta && roomMeta.startedAt) || null);
  gameOver = false;
  rematchPending = false; rematchStarting = false; rematchIncoming = false; lastRematch = {};
  winnerScreen.classList.remove('open');
  rematchBtn.textContent = 'Rematch';
  closeConfirmModal();
  hardSync(s);
}
function playRemoteMove(s: GameState, seq: Sequence){
  animating = true;
  clearInterval(turnTimerInterval);
  selected = null; legalMoves = [];
  let i = 0;
  const finish = () => {
    board = deserializeBoard(s.board);              // authoritative result
    current = s.turn;
    localMoveNo = s.moveNo;
    animating = false;
    refreshMandatory();
    render();
    turnStartedAtSrv = s.turnStartedAt;
    if (s.winner) finishFromState(s); else startTurnTimer();
    if (pendingState){ const p = pendingState; pendingState = null; applyServerState(p); }
  };
  const next = () => {
    if (!isOnline) return;
    if (i >= seq.length){ finish(); return; }
    const st = seq[i++];
    const piece = board[st.fromR][st.fromC];
    const cap = st.capRow !== undefined;
    if (cap) playCaptureSound(); else playMoveSound();
    board[st.fromR][st.fromC] = null;
    board[st.toRow][st.toCol] = piece;
    if (cap) board[st.capRow!][st.capCol!] = null;
    tryPromote(st.toRow, st.toCol);
    render();
    setTimeout(next, cap ? 420 : 300);
  };
  next();
}
function finishFromState(s: GameState){
  if (gameOver && winnerScreen.classList.contains('open')) return;
  gameOver = true;
  stopTurnTimer();
  closeConfirmModal();
  drawIncoming = false;
  clearTimeout(opponentGoneTimer ?? undefined); opponentGoneTimer = null;
  let label;
  if (s.winner === 'draw') label = 'Draw';
  else if (s.winner === 'black') label = (roomMeta && roomMeta.hostName) || 'Black';
  else label = (roomMeta && roomMeta.guestName) || 'Gray';
  if (s.winner === 'black' || s.winner === 'gray') recordHistory(s);
  showWinnerScreen(s.winner!, label);
  checkIncomingRematch();
}
/* ---------- sending my move (optimistic + transactional) ---------- */
function submitOnlineMove(){
  const seq = turnSteps; turnSteps = [];
  const opp = oppColor();
  const expected = localMoveNo;
  const nextNo = expected + 1;
  const winner = generateFullMoves(board, opp).length > 0 ? null : myColor;
  const dur = seqDuration(seq);
  const boardStr = serializeBoard(board);
  // optimistic local commit: UI never waits for the network
  current = opp; selected = null; legalMoves = []; chainActive = false;
  localMoveNo = nextNo;
  refreshMandatory();
  turnStartedAtSrv = serverNow() + dur;
  startTurnTimer();
  roomRef!.child('state').transaction(cur => {
    if (!cur || cur.winner || cur.gameNo !== gameNo || cur.moveNo !== expected || cur.turn !== myColor) return;
    const ns: GameState = {
      board: boardStr, turn: opp, moveNo: nextNo, gameNo: gameNo,
      turnStartedAt: serverNow() + dur, lastMove: seq, lastBy: myUid!
    };
    if (winner){ ns.winner = winner; ns.reason = 'nomoves'; }
    return ns;
  }, (err, committed, snap) => {
    if (committed) return;
    const s = snap && snap.val();
    if (s){ toast('Resynced'); hardSync(s); }
  }, true);
}
/* ---------- match history (one record per finished game) ---------- */
function recordHistory(s: GameState){
  try {
    if (!db || !roomId || !roomMeta) return;
    const hostN = roomMeta.hostName || 'Black';
    const guestN = roomMeta.guestName || 'Gray';
    const key = roomId + '_' + (roomMeta.createdAt || 0) + '_' + (s.gameNo || 0);
    const w = s.winner === 'black' ? hostN : guestN;
    const l = s.winner === 'black' ? guestN : hostN;
    const st = gameStartMs || (s.gameNo === 1 && roomMeta.startedAt) || null;
    db.ref('history/' + key).transaction(cur => {
      if (!cur) return {winner: w, loser: l, t: firebase.database.ServerValue.TIMESTAMP, startedAt: st};
      if (!cur.startedAt && st){ cur.startedAt = st; return cur; }
      return undefined;
    }).catch(() => {});
  } catch(e){}
}
window.dkLoadHistory = function(cb){
  whenReady(() => {
    db!.ref('history').orderByChild('t').limitToLast(200).once('value').then(snap => {
      const out: HistoryRow[] = [];
      snap.forEach(ch => { out.push(ch.val()); });
      cb(out.reverse());
    }).catch(() => cb(null));
  }, () => cb(null));
};
/* ---------- leaderboard (history after the last clear + saved totals) & admin clears ---------- */
const noSnap = {val: () => null, forEach: () => {}} as unknown as firebase.database.DataSnapshot;
window.dkLoadLeaderboard = function(cb){
  whenReady(() => {
    const safe = (p: Promise<firebase.database.DataSnapshot>) => p.catch(() => noSnap);
    Promise.all([
      db!.ref('history').orderByChild('t').limitToLast(200).once('value'),
      safe(db!.ref('settings/leaderboardClearedAt').once('value')),
      safe(db!.ref('settings/leaderboardBase').once('value'))
    ]).then(r => {
      const cut = r[1].val() || 0;
      const stats: Record<string, LeaderboardEntry> = {};
      r[2].forEach(ch => {
        const v = ch.val();
        if (v && v.name) stats[ch.key!] = {name: v.name, w: v.w || 0, l: v.l || 0};
      });
      r[0].forEach(ch => {
        const v = ch.val();
        if (!v || (v.t || 0) <= cut) return;
        const wk = usernameKey(v.winner), lk = usernameKey(v.loser);
        if (!stats[wk]) stats[wk] = {name: v.winner, w: 0, l: 0};
        if (!stats[lk]) stats[lk] = {name: v.loser, w: 0, l: 0};
        stats[wk].w++;
        stats[lk].l++;
      });
      cb(Object.values(stats));
    }).catch(() => cb(null));
  }, () => cb(null));
};
window.dkLoadUsernameCount = function(cb){
  whenReady(() => {
    db!.ref('usernames').once('value').then(snap => {
      let n = 0;
      snap.forEach(() => { n++; });
      cb(n);
    }).catch(() => cb(null));
  }, () => cb(null));
};
window.dkAdminClear = function(what, cb){
  whenReady(() => {
    const TS = firebase.database.ServerValue.TIMESTAMP;
    const done = (p: Promise<unknown>) => p.then(() => cb(true)).catch(() => cb(false));
    if (what === 'usernames'){
      done(db!.ref('settings/usernamesResetAt').set(TS).then(() => db!.ref('usernames').remove()));
    } else if (what === 'leaderboard'){
      done(db!.ref('settings').update({leaderboardClearedAt: TS, leaderboardBase: null}));
    } else if (what === 'history'){
      window.dkLoadLeaderboard!(list => {
        if (!list){ cb(false); return; }
        const base: Record<string, LeaderboardEntry> = {};
        list.forEach(p => { base[usernameKey(p.name)] = {name: p.name, w: p.w, l: p.l}; });
        done(db!.ref().update({'settings/leaderboardBase': list.length ? base : null, 'history': null}));
      });
    } else { cb(false); }
  }, () => cb(false));
};
/* ---------- game end claims (idempotent, first writer wins) ---------- */
function claimResult(winner: Winner, reason: string){
  if (!roomRef) return;
  const now = Date.now();
  if (now - lastClaimAt < 1500) return;
  lastClaimAt = now;
  roomRef.child('state').transaction(cur => {
    if (!cur || cur.winner || cur.gameNo !== gameNo) return;
    cur.winner = winner;
    cur.reason = reason;
    return cur;
  });
}
/* ---------- server-time turn clock ---------- */
function startOnlineTimer(){
  clearInterval(turnTimerInterval);
  const tick = () => {
    if (gameOver){ clearInterval(turnTimerInterval); return; }
    const elapsed = (serverNow() - turnStartedAtSrv) / 1000;
    turnTimeLeft = Math.max(0, Math.min(TURN_TIME_LIMIT, Math.ceil(TURN_TIME_LIMIT - elapsed)));
    updateTurnTimerDisplay();
    if (animating) return;
    const overMs = (elapsed - TURN_TIME_LIMIT) * 1000;
    if (current === myColor){
      if (overMs >= 0) claimResult(oppColor(), 'timeout');
    } else if (overMs >= timeoutGrace()){
      claimResult(myColor, 'timeout');     // opponent stalled / offline
    }
  };
  tick();
  turnTimerInterval = setInterval(tick, 250);
}
/* ---------- chat / draw / rematch / leave ---------- */
function sendOnlineChat(text: string){
  if (!roomRef) return;
  roomRef.child('chat').push({uid: myUid, text: text.slice(0, 200), t: firebase.database.ServerValue.TIMESTAMP});
}
function sendDrawRequest(){
  if (roomRef) roomRef.child('draw').set({from: myUid, status: 'pending'});
}
function cancelDrawRequest(){
  if (roomRef) roomRef.child('draw').remove();
}
function respondDraw(accept: boolean){
  drawIncoming = false;
  if (!roomRef) return;
  if (accept){
    claimResult('draw', 'draw');
    roomRef.child('draw').remove();
  } else {
    roomRef.child('draw').update({status: 'declined'});
  }
}
function requestRematch(){
  if (rematchPending || !roomRef) return;
  rematchPending = true;
  rematchBtn.textContent = 'Waiting...';
  roomRef.child('rematch').update({[myUid!]: true, declined: null});
}
function checkIncomingRematch(){
  const r = lastRematch || {};
  const o = oppUid();
  const pending = !!(roomRef && o && r[o] && !r[myUid!] && !r.declined);
  if (pending && gameOver && winnerScreen.classList.contains('open') && !rematchIncoming){
    rematchIncoming = true;
    confirmMode = 'rematchIncoming';
    confirmText.textContent = 'REMATCH REQUEST';
    confirmText.style.display = 'block';
    confirmYesBtn.textContent = 'Accept';
    confirmNoBtn.textContent = 'Decline';
    confirmButtons.style.display = 'flex';
    confirmLoading.style.display = 'none';
    confirmCancelBtn.style.display = 'none';
    confirmModal.classList.add('open');
    gameWrap.classList.add('blurred');
  } else if (!pending && rematchIncoming){
    rematchIncoming = false;
    if (confirmMode === 'rematchIncoming') closeConfirmModal();
  }
}
function respondRematch(accept: boolean){
  rematchIncoming = false;
  if (!roomRef) return;
  if (accept){
    roomRef.child('rematch/' + myUid).set(true);
  } else {
    roomRef.child('rematch').set({declined: myUid});
  }
}
function hostStartRematch(){
  rematchStarting = true;
  const base = 'rooms/' + roomId;
  const upd: Record<string, unknown> = {};
  upd[base + '/state'] = freshState(gameNo + 1, serverNow() + 800);
  upd[base + '/rematch'] = null;
  upd[base + '/draw'] = null;
  db!.ref().update(upd).catch(() => { rematchStarting = false; });
}
function resetOnlineVars(){
  detachAll();
  clearInterval(pingTimer ?? undefined); pingTimer = null;
  clearTimeout(opponentGoneTimer ?? undefined); opponentGoneTimer = null;
  isOnline = false; myColor = 'black'; flipped = false; animating = false;
  pendingState = null; turnSteps = [];
  roomRef = null; roomId = null; roomMeta = null; myRole = null; matchStarted = false;
  rematchPending = false; rematchStarting = false; drawIncoming = false; rematchIncoming = false; lastRematch = {};
  rematchBtn.textContent = 'Rematch';
  rematchBtn.disabled = false;
  rematchBtn.style.opacity = '';
  clearChatBadge();
}
function leaveOnline(){
  hideToast();
  if (roomRef){
    const ref = roomRef, o = oppUid(), me = myUid;
    ref.child('presence/' + me).onDisconnect().cancel();
    ref.child('left').once('value').then(s => {
      const l = s.val() || {};
      if (!o || l[o]) ref.remove(); else ref.child('left/' + me).set(true);
    }).catch(() => {});
  }
  clearSession();
  resetOnlineVars();
}
initFirebase();

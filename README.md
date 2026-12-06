# Dama King (TypeScript)

Typed port of `training.html`: Dama/checkers with an AI opponent and Firebase realtime multiplayer.

    npm install      # installs TypeScript
    npm run build    # tsc -> dist/
    npm run serve    # then open http://localhost:3000

Layout
- `index.html`        markup + CSS (unchanged) and the Firebase compat SDK CDN scripts
- `src/main.ts`       game rules, AI, UI wiring, Firebase multiplayer layer
- `src/admin.ts`      admin dashboard, history and leaderboard pages
- `src/types.ts`      Board/Move/Step/GameState/RoomMeta... types
- `src/firebase.d.ts` minimal typings for the compat SDK subset used
- `src/globals.d.ts`  `window.dk*` helpers and AudioContext fallback
- `docs/FIREBASE_ARCHITECTURE.txt` the original architecture notes and database rules

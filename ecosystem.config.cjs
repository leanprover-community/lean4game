/*
 * Start with `pm2 start ecosystem.config.cjs` from the repository root
 * after `npm run build`.
 * See `doc/server/server.md` for all environment variables.
 */

const path = require('node:path')

module.exports = {
  apps: [
    {
      name: 'leangame',
      script: path.join(__dirname, 'server', 'dist', 'index.js'),
      cwd: path.join(__dirname, 'server'),
      env: {
        NODE_ENV: 'production',
        // specified explicitely, so it cannot happen that this is taken
        // from the environment by accident.
        NO_BWRAP: 'false',
        PORT: 8000,
        // only reachable through nginx, see `deploy/nginx/leangame.conf`
        HOST: '127.0.0.1',
        LEANGAME_GITHUB_TOKEN: '',
        LEANGAME_GITHUB_USER: '',
      },
    },
  ],
}

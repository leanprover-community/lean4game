import { readFileSync } from 'node:fs'

import tailwindcss from '@tailwindcss/vite'
import react from '@vitejs/plugin-react'
import { defineConfig } from 'vite'

const { version } = JSON.parse(
  readFileSync(new URL('../package.json', import.meta.url), 'utf8'),
) as { version: string }
const clientPort = process.env.CLIENT_PORT || 3000
const serverPort = process.env.PORT || 8000

// https://vite.dev/config/
export default defineConfig({
  plugins: [react(), tailwindcss()],
  define: { LEAN4GAME_VERSION: JSON.stringify(version) },
  build: {
    chunkSizeWarningLimit: 1000, // kB
  },
  server: {
    host: true,
    port: Number(clientPort),
    proxy: {
      '/api': { target: `http://localhost:${serverPort}` },
      '/stats': { target: `http://localhost:${serverPort}` },
    },
  },
})

import path from 'node:path'

import express from 'express'

import type { ApiClientConfig, ApiLeanInstance } from './api.js'
import { serveClient } from './client.js'
import { readConfig } from './config.js'
import {
  gameDataFilePath,
  i18nFilePath,
  isTestGame,
  listGames,
  requireGame,
} from './gameData.js'
import { getImportStatus, startImport } from './import/gameImport.js'
import {
  countActiveInstances,
  getInstance,
  instancePhase,
  startInstance,
  stopInstance,
  touchInstance,
} from './lean/leanInstances.js'
import { logPrefix } from './lean/logging.js'
import {
  CheckSupersededError,
  CheckTimeoutError,
  LeanExitedError,
} from './lean/openDocuments.js'
import { checkProof, preloadLevel } from './lean/proofCheck.js'
import { getServerLoad } from './serverLoad.js'
// TODO: import { listGameActivity, listImportStats, recordCheck } from './stats.js'
import { recordCheck } from './stats.js'
import { isDevMode } from './utils/devMode.js'
import { realPathInside } from './utils/path.js'
import { sendJsonFile } from './utils/response.js'
// TODO: import `statsGamesQuerySchema` here once `/stats/games` is enabled
import {
  docSchema,
  startGameSchema,
  i18nSchema,
  importSchema,
  instanceSchema,
  levelSchema,
  preloadSchema,
  proofCheckSchema,
  validate,
  imagesSchema,
  gameInfoSchema,
} from './validation.js'

const PORT = Number(process.env.PORT) || 8000
/** e.g. `127.0.0.1` to only accept connections from a reverse proxy on the same machine */
const HOST = process.env.HOST
const parseMemoryLimit = (value: string | undefined, fallback: number) => {
  if (!value) return fallback
  const parsed = Number(value)
  return Number.isFinite(parsed) ? parsed : fallback
}

/** Refuse starting new Lean instances once memory usage reaches this share */
const MAX_MEMORY_USAGE = parseMemoryLimit(process.env.MAX_MEMORY_USAGE, 0.9)
/** Higher RAM cap for trusted networks */
const PRIORITY_MAX_MEMORY_USAGE = parseMemoryLimit(
  process.env.PRIORITY_MAX_MEMORY_USAGE,
  0.97,
)
// nginx sets this to 1 for trusted networks and 0 for everyone else
const hasPriorityAccess = (req: express.Request) =>
  req.get('X-Priority-Access') === '1'
/** The LSP error code of a request to a document which was closed meanwhile */
const LSP_CONTENT_MODIFIED = -32_801
const app = express()
app.use(express.json())

app.post('/api/lean/start/:owner/:game', (req, res) => {
  const params = validate(startGameSchema, req.params, res)
  if (!params) return
  const { owner, game } = params
  const gamePath = requireGame(owner, game, res)
  if (!gamePath) return
  const { memory } = getServerLoad()
  const memoryLimit = hasPriorityAccess(req)
    ? PRIORITY_MAX_MEMORY_USAGE
    : MAX_MEMORY_USAGE
  if (memory >= memoryLimit) {
    console.warn(
      `[lean:${owner}/${game}] refused to start, memory usage ${Math.round(memory * 100)}% (limit ${Math.round(memoryLimit * 100)}%)`,
    )
    res.status(503).json({ error: 'Server is currently overloaded' })
    return
  }
  try {
    const instance = startInstance(
      gamePath,
      { owner: owner.toLowerCase(), repo: game.toLowerCase() },
      isTestGame(owner, game),
    )
    res.status(201).json({
      id: instance.id,
      status: instance.status,
      startedAt: instance.startedAt,
    })
  } catch (error) {
    console.error(`[lean:${owner}/${game}] failed to start:`, error)
    // TODO: do not expose error message, write to logs instead
    res.status(500).json({
      error: `Failed to start Lean server: ${(error as Error).message}`,
    })
  }
})

// // TODO: this is for debugging only. We should remove it eventually
// app.get('/api/lean/instances', (req, res) => {
//   const instances = getAllInstances()
//   res.json(
//     instances.map(instance => ({
//       id: instance.id,
//       status: instance.status,
//       startedAt: instance.startedAt,
//       exitCode: instance.exitCode,
//     })),
//   )
// })

// must be registered before '/api/lean/instances/:id'
app.get('/api/lean/instances/count', (_req, res) => {
  res.json(countActiveInstances())
})

app.get('/api/lean/instances/:id', (req, res) => {
  const params = validate(instanceSchema, req.params, res)
  if (!params) return
  const instance = getInstance(params.id)
  if (!instance) {
    res.status(404).json({ error: 'Instance not found' })
    return
  }
  res.json({
    id: instance.id,
    status: instance.status,
    startedAt: instance.startedAt.toISOString(),
    exitCode: instance.exitCode,
    phase: instancePhase(instance),
  } satisfies ApiLeanInstance)
})

// note: this is identical to the `/stop` below.
app.delete('/api/lean/instances/:id', (req, res) => {
  const params = validate(instanceSchema, req.params, res)
  if (!params) return
  const found = stopInstance(params.id)
  if (!found) {
    res.status(404).json({ error: 'Instance not found' })
    return
  }
  const instance = getInstance(params.id)!
  res.json({ id: instance.id, status: instance.status })
})

// same as `DELETE` on `/api/lean/instances/:id`, for convenience
app.post('/api/lean/instances/:id/stop', (req, res) => {
  const params = validate(instanceSchema, req.params, res)
  if (!params) return
  const found = stopInstance(params.id)
  if (!found) {
    res.status(404).json({ error: 'Instance not found' })
    return
  }
  const instance = getInstance(params.id)!
  res.json({ id: instance.id, status: instance.status })
})

app.post('/api/lean/instances/:id/keepalive', (req, res) => {
  const params = validate(instanceSchema, req.params, res)
  if (!params) return
  if (!touchInstance(params.id)) {
    res.status(404).json({ error: 'Instance not found' })
    return
  }
  res.status(204).end()
})

app.post('/api/lean/instances/:id/preload', (req, res) => {
  const params = validate(instanceSchema, req.params, res)
  const input = params && validate(preloadSchema, req.body, res)
  if (!params || !input) return
  const instance = getInstance(params.id)
  if (!instance || !touchInstance(instance.id)) {
    res.status(404).json({ error: 'Instance not found' })
    return
  }
  // in the background: Lean loads the imports while the player reads, e.g. an introduction
  preloadLevel(instance, input.world, input.level).catch((error: unknown) => {
    // the instance exited meanwhile, the next check restarts it
    if (error instanceof LeanExitedError) return
    console.error(`${logPrefix(instance)} preload failed:`, error)
  })
  res.status(202).end()
})

app.post('/api/lean/instances/:id/check', async (req, res) => {
  const params = validate(instanceSchema, req.params, res)
  const input = params && validate(proofCheckSchema, req.body, res)
  if (!params || !input) return
  const instance = getInstance(params.id)
  if (!instance || !touchInstance(instance.id)) {
    res.status(404).json({ error: 'Instance not found' })
    return
  }
  recordCheck(instance, input.language, req.acceptsLanguages())
  try {
    const result = await checkProof({ ...input, instance })
    res.json(result)
  } catch (error) {
    if (error instanceof CheckSupersededError) {
      res.status(409).json({ error: error.message })
      return
    }
    // Lean closed the document under the running check, so its result is outdated
    if ((error as { code?: unknown } | null)?.code === LSP_CONTENT_MODIFIED) {
      res.status(409).json({ error: 'Superseded by a newer check' })
      return
    }
    // the client starts a new instance on a 404
    if (error instanceof LeanExitedError) {
      res.status(404).json({ error: 'Instance not found' })
      return
    }
    if (error instanceof CheckTimeoutError) {
      res.status(504).json({ error: error.message })
      return
    }
    console.error(`${logPrefix(instance)} check failed:`, error)
    res.status(500).json({ error: `Failed to check proof.` })
  } finally {
    // a long check must not count as idle time
    touchInstance(instance.id)
  }
})

app.get('/api/games', async (_req, res) => {
  res.json(await listGames())
})

app.get('/api/config', async (_req, res) => {
  const {
    announcements,
    contact,
    impressum,
    privacy,
    estimatedCapacity,
    memoryBuffer,
    memoryCooldown,
    externalGames,
  } = await readConfig()
  res.json({
    announcements,
    contact,
    impressum,
    privacy,
    estimatedCapacity,
    disableLinksMemory: MAX_MEMORY_USAGE - memoryBuffer,
    enableLinksMemory: MAX_MEMORY_USAGE - memoryBuffer - memoryCooldown,
    externalGames,
  } satisfies ApiClientConfig)
})

app.get('/api/load', (_req, res) => {
  res.json(getServerLoad())
})

app.post('/api/import/:owner/:repo/trigger', (req, res) => {
  const params = validate(importSchema, req.params, res)
  if (!params) return
  const result = startImport(params.owner, params.repo)
  if ('retryAfterSeconds' in result) {
    res
      .status(429)
      .set('Retry-After', String(result.retryAfterSeconds))
      .json({ error: `Rate limit of ${result.label} reached` })
    return
  }
  res.status(202).json(result)
})

app.get('/api/import/:owner/:repo', (req, res) => {
  const params = validate(importSchema, req.params, res)
  if (!params) return
  const status = getImportStatus(params.owner, params.repo)
  if (!status) {
    res.status(404).json({ error: 'No import found' })
    return
  }
  res.json(status)
})

app.get('/api/data/:owner/:game/game', (req, res) => {
  const params = validate(gameInfoSchema, req.params, res)
  const gamePath = params && requireGame(params.owner, params.game, res)
  if (!gamePath) return
  void sendJsonFile(res, gameDataFilePath(gamePath, 'game.json'), gamePath)
})

app.get('/api/data/:owner/:game/inventory', (req, res) => {
  const params = validate(gameInfoSchema, req.params, res)
  const gamePath = params && requireGame(params.owner, params.game, res)
  if (!gamePath) return
  void sendJsonFile(
    res,
    path.join(gamePath, '.lake', 'gamedata', 'inventory.json'),
    gamePath,
  )
})

app.get('/api/data/:owner/:game/level/:world/:level', (req, res) => {
  const params = validate(levelSchema, req.params, res)
  const gamePath = params && requireGame(params.owner, params.game, res)
  if (!params || !gamePath) return
  void sendJsonFile(
    res,
    gameDataFilePath(gamePath, `level__${params.world}__${params.level}.json`),
    gamePath,
  )
})

app.get('/api/data/:owner/:game/doc/:kind/:name', (req, res) => {
  const params = validate(docSchema, req.params, res)
  const gamePath = params && requireGame(params.owner, params.game, res)
  if (!params || !gamePath) return
  void sendJsonFile(
    res,
    gameDataFilePath(gamePath, `doc__${params.kind}__${params.name}.json`),
    gamePath,
  )
})

app.get('/api/data/:owner/:game/images/*file', async (req, res) => {
  const params = validate(imagesSchema, req.params, res)
  const gamePath = params && requireGame(params.owner, params.game, res)
  if (!params || !gamePath) return
  // with `root`, `sendFile` refuses paths outside the `images/` folder and only refuses
  // dotfiles below it, not the `.lake` folder in `root` itself
  const root = path.join(gamePath, '.lake', 'gamedata', 'images')
  const file = params.file.join('/')
  // `sendFile` follows symlinks, so check where they point
  if (!(await realPathInside(path.join(root, file), gamePath))) {
    res.status(404).json({ error: 'Not found' })
    return
  }
  res.sendFile(file, { root }, err => {
    if (err && !res.headersSent) res.status(404).json({ error: 'Not found' })
  })
})

app.get('/api/i18n/:owner/:game/:lang', (req, res) => {
  const params = validate(i18nSchema, req.params, res)
  const gamePath = params && requireGame(params.owner, params.game, res)
  if (!params || !gamePath) return
  void sendJsonFile(res, i18nFilePath(gamePath, params.lang), gamePath)
})

// // TODO: this endpoint needs some sort of authentification
// app.get('/stats/games', (req, res) => {
//   const query = validate(statsGamesQuerySchema, req.query, res)
//   if (!query) return
//   res.json(listGameActivity(query))
// })

// // TODO: this endpoint needs some sort of authentification
// app.get('/stats/imports', async (_req, res) => {
//   res.json(await listImportStats())
// })

// in development, Vite serves the client
if (!isDevMode()) serveClient(app)

// Express 5 passes listen errors (e.g. `EADDRINUSE`) to this callback instead of throwing
const onListening = (error?: Error) => {
  if (error) {
    console.error(`Failed to listen on ${HOST ?? ''}:${PORT}:`, error.message)
    process.exit(1)
  }
  console.log(`Server listening on ${HOST ?? ''}:${PORT}`)
}
// without a host, Node listens on all addresses (IPv4 and IPv6)
if (HOST) app.listen(PORT, HOST, onListening)
else app.listen(PORT, onListening)

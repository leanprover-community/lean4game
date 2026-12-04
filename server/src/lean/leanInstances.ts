import type { ChildProcessWithoutNullStreams } from 'node:child_process'
import { randomUUID } from 'node:crypto'

import type { ApiLeanPhase } from '../api.js'
import { recordClose } from '../stats.js'
import { logPrefix, uptime } from './logging.js'
import { createLspClient, type LspClient } from './lspClient.js'
import { forgetInstanceDocs, isCheckRunning } from './openDocuments.js'
import { noBwrap, spawnGame } from './sandbox.js'

export interface LeanInstance {
  id: string
  gamePath: string
  /** where the `gamePath` is mounted inside the bubblewrap containter. */
  gamePathBwrap: string
  process: ChildProcessWithoutNullStreams
  status: LeanInstanceStatus
  startedAt: Date
  exitCode: number | null
  client: LspClient
  /** resolves once the LSP `initialize`/`initialized` handshake has completed */
  lspReady: Promise<void>
  /** whether `lspReady` has resolved */
  ready: boolean
  /**
   * The first lines of the ranges Lean is still processing, by document URI, from
   * `$/lean/fileProgress`. Line `0` means it is still loading the imports.
   */
  processing: Map<string, number[]>
  /** the game as requested by the player, lower case, for the play statistics */
  game: { owner: string; repo: string }
  /** time in ms of the last start, check or keepalive, instances idle for too long are stopped */
  lastActivityAt: number
  /** time in ms when the process exited */
  exitedAt?: number
  /** time in ms when the instance was asked to stop, see `terminate` */
  stoppingSince?: number
  /** time of the last check in ms, for the play statistics */
  lastCheckAt?: number
  /** the languages of the last check, a closed session is counted under them */
  lastCheckLanguages?: { language: string; preferredLanguage: string }
}

export type LeanInstanceStatus = 'starting' | 'running' | 'exited'

const instances = new Map<string, LeanInstance>()

/** Instances without a check or keepalive for this long are stopped */
const IDLE_MS = (Number(process.env.LEAN_IDLE_MINUTES) || 5) * 60_000
const CLEANUP_INTERVAL_MS = 30_000
/** Time a process gets to exit after `SIGTERM`, before it is killed with `SIGKILL` */
const KILL_TIMEOUT_MS = 10_000

export function startInstance(
  gamePath: string,
  /** the game as requested by the player, lower case, for the play statistics */
  game: { owner: string; repo: string },
  /** The GameSkeleton doesn't have its own copy of the server and needs leangame as a local dependency */
  includeServerCopy?: boolean,
): LeanInstance {
  const child = spawnGame(gamePath, ['lake', 'serve', '--'], includeServerCopy)

  const client = createLspClient(child)

  const handshake = client
    .request('initialize', {
      processId: process.pid,
      rootUri: null,
      capabilities: {},
    })
    .then(() => client.notify('initialized', {}))
    .then(() => undefined)
  // the `initialize` request never settles if the process dies, so fail explicitly
  const exited = new Promise<never>((_, reject) =>
    child.once('exit', code =>
      reject(new Error(`Lean server exited with code ${code}`)),
    ),
  )
  const lspReady = Promise.race([handshake, exited])
  // the real error surfaces to whoever awaits `lspReady`; this just stops
  // Node from complaining about an unhandled rejection in the meantime
  lspReady.catch(() => {})

  const instance: LeanInstance = {
    id: randomUUID(),
    gamePath,
    gamePathBwrap: noBwrap ? gamePath : '/game',
    process: child,
    status: 'starting',
    startedAt: new Date(),
    exitCode: null,
    lastActivityAt: Date.now(),
    client,
    lspReady,
    ready: false,
    processing: new Map(),
    game,
  }
  lspReady.then(
    () => (instance.ready = true),
    () => {},
  )

  client.onNotification(
    '$/lean/fileProgress',
    (params: {
      textDocument: { uri: string }
      processing: { range: { start: { line: number } } }[]
    }) => {
      const lines = params.processing.map(p => p.range.start.line)
      if (lines.length === 0)
        instance.processing.delete(params.textDocument.uri)
      else instance.processing.set(params.textDocument.uri, lines)
    },
  )

  child.stderr.on('data', (chunk: Buffer) => {
    console.error(`${logPrefix(instance)} ${chunk.toString()}`)
  })

  child.once('spawn', () => {
    instance.status = 'running'
  })

  /** `exit` and `error` can both fire, the session is closed only once */
  const markExited = () => {
    instance.status = 'exited'
    if (instance.exitedAt !== undefined) return
    instance.exitedAt = Date.now()
    recordClose(instance)
    // rejects the running check, and then the pending LSP requests
    forgetInstanceDocs(instance.id)
    client.dispose()
  }

  child.once('exit', (code, signal) => {
    instance.exitCode = code
    markExited()
    // logging
    const how = signal ?? `code ${code}`
    const unexpected =
      instance.stoppingSince === undefined ? ' unexpectedly' : ''
    console.log(
      `${logPrefix(instance)} exited${unexpected} with ${how} (up ${uptime(instance)})`,
    )
  })

  child.once('error', err => {
    markExited()
    console.error(`${logPrefix(instance)} failed to start:`, err)
  })

  instances.set(instance.id, instance)
  console.log(`${logPrefix(instance)} started`)
  return instance
}

export function getInstance(id: string): LeanInstance | undefined {
  return instances.get(id)
}

/** What the instance is doing, see `ApiLeanPhase` */
export function instancePhase(instance: LeanInstance): ApiLeanPhase {
  if (instance.status === 'exited') return 'idle'
  if (!instance.ready) return 'starting'
  const lines = [...instance.processing.values()].flat()
  // while loading the imports, Lean reports one range from the first line on
  if (lines.includes(0)) return 'loading'
  if (lines.length > 0 || isCheckRunning(instance.id)) return 'checking'
  return 'idle'
}

// TODO: this is for debugging only. We should remove it eventually
export function getAllInstances(): LeanInstance[] {
  return Array.from(instances.values())
}

/** The number of instances which have not exited */
export function countActiveInstances(): number {
  let count = 0
  for (const instance of instances.values()) {
    if (instance.status !== 'exited') count++
  }
  return count
}

/** Marks the instance as active, returns `false` if it doesn't exist, has exited or is stopping */
export function touchInstance(id: string): boolean {
  const instance = instances.get(id)
  if (
    !instance ||
    instance.status === 'exited' ||
    instance.stoppingSince !== undefined
  )
    return false
  instance.lastActivityAt = Date.now()
  return true
}

/**
 * Asks the process to stop with `SIGTERM`, and kills it with `SIGKILL` if it hasn't exited
 * after `KILL_TIMEOUT_MS`. Repeated calls while it is stopping do nothing.
 *
 * Killing `bwrap` is enough to stop everything inside the sandbox, as it runs in its own
 * pid namespace (`--unshare-pid`) with `--die-with-parent`.
 */
function terminate(instance: LeanInstance) {
  if (instance.status === 'exited' || instance.stoppingSince !== undefined)
    return
  instance.stoppingSince = Date.now()
  instance.process.kill('SIGTERM')
  const timeout = setTimeout(() => {
    if (instance.status === 'exited') return
    console.warn(
      `${logPrefix(instance)} did not exit within ${KILL_TIMEOUT_MS / 1000}s of SIGTERM, sending SIGKILL (up ${uptime(instance)})`,
    )
    instance.process.kill('SIGKILL')
  }, KILL_TIMEOUT_MS)
  timeout.unref()
  instance.process.once('exit', () => clearTimeout(timeout))
}

export function stopInstance(id: string): boolean {
  const instance = instances.get(id)
  if (!instance) return false
  terminate(instance)
  return true
}

/** Stops all running instances of a game, returns how many were stopped */
export function stopGameInstances(gamePath: string): number {
  let stopped = 0
  for (const instance of instances.values()) {
    if (instance.gamePath === gamePath && instance.status !== 'exited') {
      terminate(instance)
      stopped++
    }
  }
  return stopped
}

// Stops the instances of players who have left without stopping their instance, e.g. by
// closing the tab, and forgets instances which have exited a while ago
setInterval(() => {
  const now = Date.now()
  for (const instance of instances.values()) {
    if (instance.status !== 'exited') {
      if (
        now - instance.lastActivityAt > IDLE_MS &&
        instance.stoppingSince === undefined
      ) {
        console.log(
          `${logPrefix(instance)} stopping idle instance (up ${uptime(instance)})`,
        )
        terminate(instance)
      } else if (
        instance.stoppingSince !== undefined &&
        now - instance.stoppingSince > KILL_TIMEOUT_MS + CLEANUP_INTERVAL_MS
      ) {
        // the process didn't exit even after SIGKILL, e.g. stuck in uninterruptible I/O
        console.error(
          `${logPrefix(instance)} still running ${Math.round((now - instance.stoppingSince) / 1000)}s after it was stopped (up ${uptime(instance)})`,
        )
      }
    } else if (now - (instance.exitedAt ?? now) > IDLE_MS) {
      instances.delete(instance.id)
    }
  }
}, CLEANUP_INTERVAL_MS).unref()

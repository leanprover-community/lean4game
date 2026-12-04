import { type ChildProcessWithoutNullStreams, spawn } from 'node:child_process'
import { existsSync, readFileSync } from 'node:fs'
import os from 'node:os'
import path from 'node:path'

import { childEnv } from '../utils/childEnv.js'
import { isDevMode } from '../utils/devMode.js'

/** Without bubblewrap, commands run directly on the host. */
export const noBwrap = process.env.NO_BWRAP === 'true' || isDevMode()

/** Stable Lean toolchains only, e.g. `leanprover/lean4:v4.34.0` */
export const TOOLCHAIN_REGEX = /^leanprover\/lean4:v4\.\d+\.\d+$/

/**
 * The folder of the game's toolchain installed by elan, e.g.
 * `~/.elan/toolchains/leanprover--lean4---v4.34.0`.
 */
function toolchainPath(gamePath: string): string {
  const toolchain = readFileSync(
    path.join(gamePath, 'lean-toolchain'),
    'utf-8',
  ).trim()
  if (!TOOLCHAIN_REGEX.test(toolchain)) {
    throw new Error(`Invalid lean-toolchain: ${toolchain}`)
  }
  const elanHome = process.env.ELAN_HOME || path.join(os.homedir(), '.elan')
  const folder = toolchain.replace('/', '--').replace(':', '---')
  const toolchainDir = path.join(elanHome, 'toolchains', folder)
  if (!existsSync(path.join(toolchainDir, 'bin', 'lake'))) {
    throw new Error(`Toolchain ${toolchain} is not installed`)
  }
  return toolchainDir
}

/**
 * Runs `command` in the game folder, inside the bubblewrap sandbox unless
 * `noBwrap`. The game folder is mounted read-only at `/game`.
 */
export function spawnGame(
  gamePath: string,
  command: string[],
  /** The GameSkeleton doesn't have its own copy of the server and needs leangame as a local dependency */
  includeServerCopy?: boolean,
): ChildProcessWithoutNullStreams {
  if (noBwrap) {
    const reason = isDevMode() ? 'NODE_ENV=development' : 'NO_BWRAP=true'
    console.warn(
      `[bwrap] WARNING: running \`${command.join(' ')}\` in ${gamePath} without bubblewrap (${reason}).`,
    )
    return spawn(command[0], command.slice(1), {
      cwd: gamePath,
      env: childEnv(),
    })
  }
  const options = [gamePath, toolchainPath(gamePath)]
  if (includeServerCopy) {
    const lean4GameFolder = path.join(import.meta.dirname, '..', '..', 'lean')
    options.push('--ro-bind', lean4GameFolder, '/server/lean')
  }
  const bindProc = process.env.BWRAP_BIND_PROC
  return spawn(
    // outside `src/`, as the build doesn't copy it to `dist/`
    path.join(import.meta.dirname, '..', '..', 'scripts', 'bubblewrap.sh'),
    [...options, '--', ...command],
    { env: childEnv(bindProc ? { BWRAP_BIND_PROC: bindProc } : {}) },
  )
}

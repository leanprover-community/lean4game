import fs from 'node:fs/promises'
import path from 'node:path'

import type { ApiClientConfig, ApiExternalGame } from './api.js'

/*
The server's configuration file, by default `server/config.json`. It is read on every use,
so changes apply without a restart.
*/

const CONFIG_PATH = path.resolve(
  import.meta.dirname,
  '..',
  process.env.CONFIG_PATH ?? 'config.json',
)

export interface ServerConfig extends Omit<
  ApiClientConfig,
  'disableLinksMemory' | 'enableLinksMemory'
> {
  /** The games listed first on the landing page, in this order: imported ones or external ones */
  featuredGames: ({ owner: string; repo: string } | ApiExternalGame)[]
  /**
   * Whether `/api/games` also lists the imported games which are not featured.
   * `/stats/imports` always lists all imported games.
   */
  listImportedGames: boolean
  /** The landing page disables game links this far below `MAX_MEMORY_USAGE` */
  memoryBuffer: number
  /** The landing page re-enables game links once memory drops this far below the disabling threshold */
  memoryCooldown: number
}

const DEFAULT_CONFIG: ServerConfig = {
  announcements: [],
  featuredGames: [],
  listImportedGames: false,
  memoryBuffer: 0.1,
  memoryCooldown: 0.02,
}

/** The configuration, with defaults for a missing file or missing fields */
export async function readConfig(): Promise<ServerConfig> {
  let content: string
  try {
    content = await fs.readFile(CONFIG_PATH, 'utf-8')
  } catch (error) {
    if ((error as NodeJS.ErrnoException).code === 'ENOENT')
      return DEFAULT_CONFIG
    throw error
  }
  return {
    ...DEFAULT_CONFIG,
    ...(JSON.parse(content) as Partial<ServerConfig>),
  }
}

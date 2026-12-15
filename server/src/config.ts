import fs from 'node:fs/promises'
import path from 'node:path'

import { z } from 'zod'

import type { ApiClientConfig, ApiExternalGame } from './api.js'
import { externalGameSchema } from './validation.js'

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
  /** The games listed first on the landing page, in this order */
  featuredGames: { owner: string; repo: string }[]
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
  externalGames: [],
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
  const config: ServerConfig = {
    ...DEFAULT_CONFIG,
    ...(JSON.parse(content) as Partial<ServerConfig>),
  }
  // TODO: should probably add validation for the other entries too, to avoid accidental mistakes
  return { ...config, externalGames: validExternalGames(config.externalGames) }
}

/** The valid entries of `externalGames`, logging the invalid ones */
function validExternalGames(externalGames: unknown): ApiExternalGame[] {
  if (!Array.isArray(externalGames)) {
    console.warn('Config: `externalGames` is not a list, ignoring it')
    return []
  }
  return externalGames.flatMap((game: unknown, i) => {
    const result = externalGameSchema.safeParse(game)
    if (result.success) return [result.data]
    console.warn(
      `Config: skipping invalid \`externalGames[${i}]\`:\n${z.prettifyError(result.error)}`,
    )
    return []
  })
}

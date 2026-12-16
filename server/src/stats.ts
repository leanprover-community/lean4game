import fs from 'node:fs/promises'
import path from 'node:path'

import type { ApiGameActivityStats, ApiGameImportStats } from './api.js'
import {
  type GameActivityQuery,
  addGameActivity,
  intervalOf,
  getGameActivity,
  getImportStats,
} from './database/db.js'
import { importedGames } from './import/imported.js'
import type { LeanInstance } from './lean/leanInstances.js'
import { logPrefix } from './lean/logging.js'

/**
 * The import statistics of all imported games, featured or not, including games which
 * are not (fully) built.
 */
export async function listImportStats(): Promise<ApiGameImportStats[]> {
  const stats = getImportStats()
  const result: ApiGameImportStats[] = []
  for (const { owner, repo, gamePath } of await importedGames()) {
    const toolchain = await readToolchain(gamePath)
    const history = stats.get(`${owner}/${repo}`)
    result.push({
      owner,
      repo,
      toolchain,
      leanVersion: toolchain?.split(':')[1] ?? null,
      firstImportedAt: history?.firstImportedAt ?? null,
      lastImportedAt: history?.lastImportedAt ?? null,
      importCount: history?.importCount ?? 0,
      importsPerDay: history?.importsPerDay ?? {},
      fullyBuilt: history?.fullyBuilt ?? null,
    })
  }
  return result
}

async function readToolchain(gamePath: string): Promise<string | null> {
  return fs
    .readFile(path.join(gamePath, 'lean-toolchain'), 'utf-8')
    .then(content => content.trim())
    .catch(() => null)
}

/** A gap between two checks longer than this counts as a break */
const IDLE_MS = (Number(process.env.STATS_IDLE_MINUTES) || 20) * 60_000
/** Default lookback window in days when `/stats/games` is queried without `from` */
const DEFAULT_ACTIVITY_DAYS = 10
const DAY_MS = 24 * 60 * 60_000

/** A language tag like `de` or `pt-br`, anything else becomes `unknown` */
function normalizeLanguage(language: unknown): string {
  if (
    typeof language === 'string' &&
    language.length <= 16 &&
    /^[a-z]{2,3}(-[a-z0-9]{2,8})*$/i.test(language)
  ) {
    return language.toLowerCase()
  }
  return 'unknown'
}

/**
 * The primary language of the first entry of an `Accept-Language` list, e.g. `fr` for
 * `fr-CH,fr;q=0.9,en;q=0.8`. Regions and further languages are dropped on purpose, as they
 * are not needed for the statistics.
 */
function preferredLanguage(acceptedLanguages: string[]): string {
  const first = acceptedLanguages.find(language => language !== '*')
  if (!first) return 'unknown'
  const primary = first.split('-')[0]
  return /^[a-z]{2,3}$/i.test(primary) ? primary.toLowerCase() : 'unknown'
}

/**
 * Adds a check to the anonymous play statistics. Only aggregated counters are stored,
 * nothing which identifies the instance or the player.
 */
export function recordCheck(
  instance: LeanInstance,
  language: unknown,
  /** the browser's languages from `Accept-Language`, by preference */
  acceptedLanguages: string[],
) {
  const now = Date.now()
  const last = instance.lastCheckAt
  const gap = last === undefined ? undefined : now - last
  instance.lastCheckAt = now
  const languages = {
    language: normalizeLanguage(language),
    preferredLanguage: preferredLanguage(acceptedLanguages),
  }
  instance.lastCheckLanguages = languages
  try {
    addGameActivity({
      ...instance.game,
      ...languages,
      time: now,
      newSessions: last === undefined ? 1 : 0,
      // the first check of this instance within the interval
      activeSessions:
        last === undefined || intervalOf(last) !== intervalOf(now) ? 1 : 0,
      closedSessions: 0,
      checks: 1,
      playSeconds: gap !== undefined && gap <= IDLE_MS ? gap / 1000 : 0,
    })
  } catch (error) {
    // statistics must never break a check
    console.error(
      `${logPrefix(instance)} could not record the play statistics:`,
      error,
    )
  }
}

/**
 * Counts the session of an instance as closed, at the time its Lean process exited.
 * Instances without any check are not counted, like for `newSessions`.
 */
export function recordClose(instance: LeanInstance) {
  if (instance.lastCheckLanguages === undefined) return
  try {
    addGameActivity({
      ...instance.game,
      ...instance.lastCheckLanguages,
      time: instance.exitedAt ?? Date.now(),
      newSessions: 0,
      activeSessions: 0,
      closedSessions: 1,
      checks: 0,
      playSeconds: 0,
    })
  } catch (error) {
    // statistics must never break the cleanup
    console.error(
      `${logPrefix(instance)} could not record the play statistics:`,
      error,
    )
  }
}

/** UTC date (`YYYY-MM-DD`) `DEFAULT_ACTIVITY_DAYS` before `to` (or before now) */
function defaultActivityFrom(to?: string): string {
  const parsed = to === undefined ? Number.NaN : Date.parse(to)
  const endMs = Number.isNaN(parsed) ? Date.now() : parsed
  return new Date(endMs - DEFAULT_ACTIVITY_DAYS * DAY_MS)
    .toISOString()
    .slice(0, 10)
}

/** The anonymous play statistics in `[from, to)`, defaulting `from` to 10 days back */
export function listGameActivity(
  query: GameActivityQuery = {},
): ApiGameActivityStats[] {
  const from = query.from ?? defaultActivityFrom(query.to)
  return getGameActivity({ ...query, from })
}

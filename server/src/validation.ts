import type { Response } from 'express'
import { z } from 'zod'

import type {
  ApiExternalGame,
  ApiPreloadInput,
  ApiProofCheckInput,
} from './api.js'

/** Parses `value` with `schema`, or responds with a 400 and returns `undefined` */
export function validate<T>(
  schema: z.ZodType<T>,
  value: unknown,
  res: Response,
): T | undefined {
  const result = schema.safeParse(value)
  if (result.success) return result.data
  res.status(400).json({ error: z.prettifyError(result.error) })
  return undefined
}

/** GitHub user and repository names */
const repoName = z
  .string()
  .max(100)
  .regex(/^[A-Za-z0-9_-][A-Za-z0-9_.-]*$/)

/** A world or declaration name. It ends up in file names and in Lean code. */
const leanName = z
  .string()
  .min(1)
  .max(200)
  .regex(/^[^/\\"\p{Cc}]+$/u)

const levelNumber = z.int().nonnegative().max(100)

/** A language code, e.g. `de` or `pt-BR` */
const language = z
  .string()
  .max(10)
  .regex(/^[A-Za-z0-9_-]+$/)

export const instanceSchema = z.object({ id: z.guid() })

export const startGameSchema = z.object({ owner: repoName, game: repoName })

export const gameInfoSchema = z.object({ owner: repoName, game: repoName })

export const imagesSchema = z.object({
  owner: repoName,
  game: repoName,
  file: z.array(z.string().min(1).max(255)).max(5),
})

export const importSchema = z.object({ owner: repoName, repo: repoName })

export const levelSchema = z.object({
  owner: repoName,
  game: repoName,
  world: leanName,
  level: z.coerce.number().pipe(levelNumber),
})

export const docSchema = z.object({
  owner: repoName,
  game: repoName,
  kind: z
    .string()
    .toLowerCase()
    .pipe(z.enum(['tactic', 'theorem', 'definition'])),
  name: leanName,
})

export const i18nSchema = z.object({
  owner: repoName,
  game: repoName,
  lang: language,
})

/** Checks that an ISO date or timestamp string is a real calendar date and time */
function isValidIsoUtcDate(value: string): boolean {
  const ms = Date.parse(value)
  return (
    !Number.isNaN(ms) &&
    new Date(ms).toISOString().startsWith(value.replace(/Z$/, ''))
  )
}

/** An ISO 8601 UTC date or timestamp, e.g. `2026-10-22` or `2026-10-22T14:30Z` */
const isoUtcDate = z
  .string()
  .regex(/^\d{4}-\d{2}-\d{2}(T\d{2}:\d{2}Z)?$/)
  .refine(isValidIsoUtcDate, 'Invalid date')

export const statsGamesQuerySchema = z
  .object({
    from: isoUtcDate.optional(),
    to: isoUtcDate.optional(),
    limit: z.coerce.number().pipe(z.int().min(1).max(10_000)).optional(),
  })
  .refine(
    query =>
      query.from === undefined ||
      query.to === undefined ||
      Date.parse(query.from) < Date.parse(query.to),
    '`from` must be earlier than `to`',
  )

export const preloadSchema: z.ZodType<ApiPreloadInput> = z.object({
  world: leanName,
  level: levelNumber,
})

export const proofCheckSchema: z.ZodType<ApiProofCheckInput> = z.object({
  world: leanName,
  level: levelNumber,
  difficulty: z.int().min(0).max(2),
  inventory: z.array(leanName).max(10_000),
  tactics: z.array(z.string()).max(10_000),
  hovers: z.boolean().optional(),
  // language is only used for stats, so we don't want to fail on an invalid value
  language: language.optional().catch(undefined),
})

/** A complete URL starting with `https://` */
const httpsUrl = z.url({ protocol: /^https$/ })

const localised = z.union([z.string(), z.record(z.string(), z.string())])

export const externalGameSchema: z.ZodType<ApiExternalGame> = z.object({
  url: httpsUrl,
  title: localised,
  short: localised,
  long: localised,
  prerequisites: localised.optional(),
  worlds: z.int().nonnegative().optional(),
  levels: z.int().nonnegative().optional(),
  languages: z.array(language),
  image: httpsUrl.optional(),
})

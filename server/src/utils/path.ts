import fs from 'node:fs/promises'
import path from 'node:path'

/**
 * Like `path.join` but ensures the resulting path is inside tha `baseDir` in order
 * to prevent path traversal
 */
export function safeJoin(
  baseDir: string,
  ...segments: string[]
): string | undefined {
  const target = path.resolve(baseDir, ...segments)
  const base = path.resolve(baseDir)
  if (target !== base && !target.startsWith(base + path.sep)) return undefined
  return target
}

/** The real path (resolving symlinks) exists and is inside `rootDir` */
export async function realPathInside(filePath: string, rootDir: string) {
  try {
    const file = await fs.realpath(filePath)
    const root = await fs.realpath(rootDir)
    return file.startsWith(root + path.sep) ? file : undefined
  } catch {
    return undefined
  }
}

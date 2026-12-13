import fs from 'node:fs/promises'

import type { Response } from 'express'

import { realPathInside } from './path.js'

export async function sendJsonFile(
  res: Response,
  filePath: string | undefined,
  rootDir: string,
) {
  // resolve symlinks and ensure they are in the `rootDir`
  const realFile = filePath && (await realPathInside(filePath, rootDir))
  if (!realFile) {
    res.status(404).json({ error: 'Not found' })
    return
  }

  try {
    const content = await fs.readFile(realFile, 'utf-8')
    res.type('application/json').send(content)
  } catch (error) {
    if ((error as NodeJS.ErrnoException).code === 'ENOENT') {
      res.status(404).json({ error: 'Not found' })
    } else {
      console.error(`[data] could not read ${filePath}:`, error)
      res.status(500).json({
        error: `Failed to read data file: ${(error as Error).message}`,
      })
    }
  }
}

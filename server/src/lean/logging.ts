import type { LeanInstance } from './leanInstances.js'

/** The prefix of log lines about this instance, naming its game */
export function logPrefix(instance: Pick<LeanInstance, 'id' | 'game'>): string {
  return `[lean:${instance.id}:${instance.game.owner}/${instance.game.repo}]`
}

/** How long the instance has been running */
export function uptime(instance: Pick<LeanInstance, 'startedAt'>): string {
  const upMs = Date.now() - instance.startedAt.getTime()
  if (upMs < 60_000) return `${(upMs / 1000).toFixed(1)} s`
  if (upMs < 3_600_000) return `${(upMs / 60_000).toFixed(1)} min`
  return `${(upMs / 3_600_000).toFixed(1)} h`
}

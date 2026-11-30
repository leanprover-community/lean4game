import type { LeanInstance } from './leanInstances.js'

/** The prefix of log lines about this instance, naming its game */
export function logPrefix(instance: Pick<LeanInstance, 'id' | 'game'>): string {
  return `[lean:${instance.id}:${instance.game.owner}/${instance.game.repo}]`
}

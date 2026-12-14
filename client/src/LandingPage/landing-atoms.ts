import { atom } from 'jotai'
import { withAtomEffect } from 'jotai-effect'
import { atomWithQuery } from 'jotai-tanstack-query'

import type { ApiListedGame, ApiServerLoad } from '../api'
import { configAtom } from '../state/config'
import { fetchJson } from '../utils/fetch'

/** The featured games, and the local games in development */
export const featuredGamesAtom = atomWithQuery(() => ({
  queryKey: ['games'],
  queryFn: () => fetchJson<ApiListedGame[]>('/api/games'),
}))

/** The server load, updated every 15 seconds */
export const serverLoadAtom = atomWithQuery(() => ({
  queryKey: ['load'],
  queryFn: () => fetchJson<ApiServerLoad>('/api/load'),
  refetchInterval: 15_000,
}))

const overloadedStateAtom = atom(false)

/**
True when RAM is too high, and stays true until it drops back down
a bit. See server config.
*/
export const serverOverloadedAtom = withAtomEffect(
  atom(get => {
    const memory = get(serverLoadAtom).data?.memory
    const config = get(configAtom).data
    if (config === undefined || memory === undefined) return false
    if (memory >= config.disableLinksMemory) return true
    if (memory <= config.enableLinksMemory) return false
    return get(overloadedStateAtom)
  }),
  (get, set) => {
    const memory = get(serverLoadAtom).data?.memory
    const config = get(configAtom).data
    if (config === undefined || memory === undefined) return
    if (memory >= config.disableLinksMemory) set(overloadedStateAtom, true)
    else if (memory <= config.enableLinksMemory) set(overloadedStateAtom, false)
  },
)

/** The number of players, i.e. running Lean instances of all games, updated every 15 seconds */
export const activePlayersAtom = atomWithQuery(() => ({
  queryKey: ['activePlayers'],
  queryFn: () => fetchJson<number>('/api/lean/instances/count'),
  refetchInterval: 15_000,
}))

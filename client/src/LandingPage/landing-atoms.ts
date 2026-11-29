import { atom } from 'jotai'
import { withAtomEffect } from 'jotai-effect'
import { atomWithQuery } from 'jotai-tanstack-query'

import type { ApiGameInfo, ApiServerLoad } from '../api'
import { fetchJson } from '../utils/fetch'

// Disable game links on the start page when RAM gets too high,
// and only turn them back on once it cools down a bit
export const OVERLOAD_DISABLE_MEMORY = 0.8
export const OVERLOAD_ENABLE_MEMORY = 0.7

/** The featured games, and the local games in development */
export const featuredGamesAtom = atomWithQuery(() => ({
  queryKey: ['games'],
  queryFn: () => fetchJson<ApiGameInfo[]>('/api/games'),
}))

/** The server load, updated every 15 seconds */
export const serverLoadAtom = atomWithQuery(() => ({
  queryKey: ['load'],
  queryFn: () => fetchJson<ApiServerLoad>('/api/load'),
  refetchInterval: 15_000,
}))

const overloadedStateAtom = atom(false)

/**
True when RAM is too high (>= 80%), and stays true until it drops back down
to <= 70% so the page doesn't keep flickering on and off.
*/
export const serverOverloadedAtom = withAtomEffect(
  atom(get => {
    const memory = get(serverLoadAtom).data?.memory
    if (memory === undefined) return false
    if (memory >= OVERLOAD_DISABLE_MEMORY) return true
    if (memory <= OVERLOAD_ENABLE_MEMORY) return false
    return get(overloadedStateAtom)
  }),
  (get, set) => {
    const memory = get(serverLoadAtom).data?.memory
    if (memory === undefined) return
    if (memory >= OVERLOAD_DISABLE_MEMORY) set(overloadedStateAtom, true)
    else if (memory <= OVERLOAD_ENABLE_MEMORY) set(overloadedStateAtom, false)
  },
)

/** The number of players, i.e. running Lean instances of all games, updated every 15 seconds */
export const activePlayersAtom = atomWithQuery(() => ({
  queryKey: ['activePlayers'],
  queryFn: () => fetchJson<number>('/api/lean/instances/count'),
  refetchInterval: 15_000,
}))

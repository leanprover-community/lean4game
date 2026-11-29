import { useAtomValue, useSetAtom } from 'jotai'
import { useEffect, useRef } from 'react'

import { leanInstanceAtom, restartLeanInstanceAtom } from '../state/proof-atoms'
import { useUserActivity } from './useUserActivity'

/** Time between keepalives of the Lean instance, the server stops it after 5 idle minutes */
const KEEPALIVE_MS = 60_000

/** Pause pings after 25 idle minutes so the server shuts down around 30 minutes total */
const INACTIVITY_MS = 25 * 60_000

/**
 * Keeps the Lean instance alive while the player is active.
 * Stops pinging when idle, then checks right away once they come back
 * and starts a fresh instance if the old one was already stopped.
 */
export function useLeanKeepalive() {
  const { data } = useAtomValue(leanInstanceAtom)
  const restartInstance = useSetAtom(restartLeanInstanceAtom)
  const active = useUserActivity(INACTIVITY_MS)
  const wasInactive = useRef(false)
  const id = data?.id

  useEffect(() => {
    if (!id) return
    if (!active) {
      wasInactive.current = true
      return
    }

    let cancelled = false
    const keepalive = () => {
      void fetch(`/api/lean/instances/${id}/keepalive`, { method: 'POST' })
        .then(res => {
          if (!cancelled && res.status === 404) restartInstance(id)
        })
        .catch(() => {})
    }

    if (wasInactive.current) {
      wasInactive.current = false
      keepalive()
    }

    const interval = setInterval(keepalive, KEEPALIVE_MS)
    return () => {
      cancelled = true
      clearInterval(interval)
    }
  }, [active, id, restartInstance])
}

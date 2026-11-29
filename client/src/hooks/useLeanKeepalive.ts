import { useAtomValue, useSetAtom } from 'jotai'
import { useEffect, useRef } from 'react'

import { leanInstanceAtom, restartLeanInstanceAtom } from '../state/proof-atoms'
import { useUserActivity } from './useUserActivity'

/** Time between keepalives of the Lean instance, the server stops it after 5 idle minutes */
const KEEPALIVE_MS = 60_000

/** Pause pings after 25 idle minutes so the server shuts down around 30 minutes total */
const INACTIVITY_MS = 25 * 60_000

/**
 * Keeps the Lean instance alive while the tab is visible and the player is active.
 * Stops pinging when the tab is hidden or the player is idle, then checks right away once
 * they come back and starts a fresh instance if the old one was already stopped.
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
    let interval: ReturnType<typeof setInterval> | undefined

    const keepalive = () => {
      void fetch(`/api/lean/instances/${id}/keepalive`, { method: 'POST' })
        .then(res => {
          if (!cancelled && res.status === 404) restartInstance(id)
        })
        .catch(() => {})
    }

    const stop = () => {
      clearInterval(interval)
      interval = undefined
    }

    const start = () => {
      stop()
      interval = setInterval(keepalive, KEEPALIVE_MS)
    }

    const onVisibilityChange = () => {
      if (document.visibilityState !== 'visible') return stop()
      // the tab may have been hidden for a while, so check right away
      keepalive()
      start()
    }

    // the instance was stopped on `pagehide`, see `proof-atoms.ts`, so a page restored
    // from the back/forward cache needs a new one
    const onPageShow = (event: PageTransitionEvent) => {
      if (event.persisted) restartInstance(id)
    }

    if (document.visibilityState === 'visible') {
      if (wasInactive.current) keepalive()
      start()
    }
    wasInactive.current = false
    document.addEventListener('visibilitychange', onVisibilityChange)
    window.addEventListener('pageshow', onPageShow)
    return () => {
      cancelled = true
      stop()
      document.removeEventListener('visibilitychange', onVisibilityChange)
      window.removeEventListener('pageshow', onPageShow)
    }
  }, [active, id, restartInstance])
}

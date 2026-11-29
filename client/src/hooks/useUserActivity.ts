import { useEffect, useRef, useState } from 'react'

const ACTIVITY_EVENTS = [
  'pointerdown',
  'touchstart',
  'keydown',
  'wheel',
] as const

const LISTENER_OPTIONS: AddEventListenerOptions = {
  capture: true,
  passive: true,
}

/**
 * Tracks whether the user has interacted with the page recently.
 * Drops to false after timeoutMs of inactivity and flips back to true on the next click, tap, or keypress.
 */
export function useUserActivity(timeoutMs: number): boolean {
  const [active, setActive] = useState(true)
  const activeRef = useRef(true)

  useEffect(() => {
    let lastActiveAt = Date.now()
    let timer: ReturnType<typeof setTimeout> | undefined

    const checkIdle = () => {
      const remaining = timeoutMs - (Date.now() - lastActiveAt)
      if (remaining > 0) {
        timer = setTimeout(checkIdle, remaining)
        return
      }
      timer = undefined
      activeRef.current = false
      setActive(false)
    }

    const onActivity = () => {
      lastActiveAt = Date.now()
      if (!activeRef.current) {
        activeRef.current = true
        setActive(true)
        timer = setTimeout(checkIdle, timeoutMs)
      }
    }

    if (activeRef.current) {
      timer = setTimeout(checkIdle, timeoutMs)
    }

    for (const event of ACTIVITY_EVENTS) {
      window.addEventListener(event, onActivity, LISTENER_OPTIONS)
    }

    return () => {
      clearTimeout(timer)
      for (const event of ACTIVITY_EVENTS) {
        window.removeEventListener(event, onActivity, LISTENER_OPTIONS)
      }
    }
  }, [timeoutMs])

  return active
}

import { useEffect, useRef } from 'react'

const handlers: { current: () => void }[] = []

function onKeyDown(event: KeyboardEvent) {
  if (event.key !== 'Escape' || event.defaultPrevented || event.isComposing)
    return
  const handler = handlers.at(-1)
  if (!handler) return
  event.preventDefault()
  handler.current()
}

export function useEscToClose(onClose: () => void, active = true) {
  const handler = useRef(onClose)
  useEffect(() => {
    handler.current = onClose
  })

  useEffect(() => {
    if (!active) return
    if (handlers.length === 0) window.addEventListener('keydown', onKeyDown)
    handlers.push(handler)
    return () => {
      handlers.splice(handlers.lastIndexOf(handler), 1)
      if (handlers.length === 0)
        window.removeEventListener('keydown', onKeyDown)
    }
  }, [active])
}

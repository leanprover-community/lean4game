import { type RefObject, useEffect, useState } from 'react'

/**
 * The 1-based line numbers. `shown` contains the line numbers which should be displayed.
 */
export function LineNumbers({
  text,
  textareaRef,
  shown,
}: {
  text: string
  textareaRef: RefObject<HTMLTextAreaElement | null>
  shown: Set<number | undefined>
}) {
  const [scrollTop, setScrollTop] = useState(0)
  const [width, setWidth] = useState<number>()

  useEffect(() => {
    const textarea = textareaRef.current
    if (!textarea) return
    function update() {
      if (!textarea) return
      setScrollTop(textarea.scrollTop)
      setWidth(textarea.clientWidth)
    }
    update()
    const observer = new ResizeObserver(update)
    observer.observe(textarea)
    textarea.addEventListener('scroll', update)
    return () => {
      observer.disconnect()
      textarea.removeEventListener('scroll', update)
    }
  }, [textareaRef])

  return (
    <div
      aria-hidden
      className="pointer-events-none absolute inset-y-0 left-[3ch] overflow-y-clip select-none"
      style={{ width }}
    >
      <div
        className="p-2 wrap-break-word whitespace-pre-wrap text-transparent"
        style={{ transform: `translateY(${-scrollTop}px)` }}
      >
        {text.split('\n').map((line, i) => (
          <div key={i} className="relative min-h-lh">
            {shown.has(i + 1) && (
              <span className="absolute right-full pr-[1.5ch] text-gray-400 dark:text-gray-500">
                {i + 1}
              </span>
            )}
            {line}
          </div>
        ))}
      </div>
    </div>
  )
}

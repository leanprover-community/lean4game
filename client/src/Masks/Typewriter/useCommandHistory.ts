import { useAtomValue } from 'jotai'
import { type KeyboardEvent, type RefObject, useState } from 'react'

import { focusAtEnd } from './CommandInput'
import { commandHistoryAtom } from './typewriter-atoms'

/**
 * Browsing the earlier commands with Shift+↑/↓, like in a shell, in the input line or in
 * an earlier step edited in place. Plain ↑/↓ are left to move between the proof steps,
 * see `useArrowKeySelection`.
 *
 * Shift+↑ replaces `text` by the previous command, Shift+↓ by the next one, and past the
 * newest by the text that was there before browsing. Editing the shown command, or
 * changing the text from outside, e.g. clearing it after submitting, stops browsing.
 *
 * Returns the `onKeyDown` handler to pass to `CommandInput`, the shown `position` in the
 * history as `[n, total]`, counted back from the newest command, which is 1, or `null`
 * while not browsing, and `reset` to stop browsing, e.g. when submitting.
 */
export function useCommandHistory(
  ref: RefObject<HTMLTextAreaElement | null>,
  text: string,
  setText: (text: string) => void,
) {
  const history = useAtomValue(commandHistoryAtom)
  const [browsing, setBrowsing] = useState<{
    index: number
    draft: string
  } | null>(null)
  // only while the shown command is unchanged
  const index =
    browsing && history[browsing.index] === text ? browsing.index : null

  const show = (newText: string) => {
    setText(newText)
    // after React has put the new text in, with the cursor at the end
    requestAnimationFrame(() => focusAtEnd(ref.current))
  }

  const onKeyDown = (ev: KeyboardEvent<HTMLTextAreaElement>) => {
    if (ev.key !== 'ArrowUp' && ev.key !== 'ArrowDown') return
    if (!ev.shiftKey || ev.altKey || ev.ctrlKey || ev.metaKey) return
    if (ev.nativeEvent.isComposing) return
    ev.preventDefault()
    if (ev.key === 'ArrowUp') {
      if (index === null) {
        if (history.length === 0) return
        setBrowsing({ index: history.length - 1, draft: text })
        show(history[history.length - 1])
      } else if (index > 0) {
        setBrowsing({ index: index - 1, draft: browsing!.draft })
        show(history[index - 1])
      }
    } else if (index !== null) {
      if (index < history.length - 1) {
        setBrowsing({ index: index + 1, draft: browsing!.draft })
        show(history[index + 1])
      } else {
        setBrowsing(null)
        show(browsing!.draft)
      }
    }
  }

  return {
    onKeyDown,
    reset: () => setBrowsing(null),
    position:
      index === null
        ? null
        : ([history.length - index, history.length] as [number, number]),
  }
}

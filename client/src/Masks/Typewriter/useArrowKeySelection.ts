import { useAtomValue } from 'jotai'
import { type RefObject, useEffect } from 'react'

import { selectedStepAtom } from '../../Chat/chat-atoms'
import { firstStepElement, isInStep } from '../../hooks/useStepSelection'
import { currentStepAtom } from '../../state/proof-atoms'

/**
 * Moves the selection to the previous/next step inside the typewriter `ref` with the
 * up/down arrow keys. Down from the current step calls `onPastLast`.
 */
export function useArrowKeySelection(
  ref: RefObject<HTMLElement | null>,
  onPastLast: () => void,
) {
  const selectedStep = useAtomValue(selectedStepAtom)
  const currentStep = useAtomValue(currentStepAtom)
  useEffect(() => {
    function onKeyDown(e: KeyboardEvent) {
      if (e.key !== 'ArrowUp' && e.key !== 'ArrowDown') return
      if (e.altKey || e.ctrlKey || e.metaKey || e.shiftKey || e.isComposing)
        return
      // only with nothing focused, inside the typewriter or on a hint in the chat; not
      // e.g. in a popup
      const target = e.target
      const inside = target instanceof Node && ref.current?.contains(target)
      if (target !== document.body && !inside && !isInStep(target)) return
      e.preventDefault()
      const step =
        (selectedStep ?? currentStep) + (e.key === 'ArrowUp' ? -1 : 1)
      if (step > currentStep) {
        onPastLast()
        return
      }
      const element = firstStepElement(ref.current, Math.max(step, 0))
      // `useScrollToSelectedStep` scrolls to it
      if (element instanceof HTMLElement) element.focus({ preventScroll: true })
    }
    window.addEventListener('keydown', onKeyDown)
    return () => window.removeEventListener('keydown', onKeyDown)
  }, [ref, onPastLast, selectedStep, currentStep])
}

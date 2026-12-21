import { useAtom, useAtomValue } from 'jotai'
import { type FocusEvent, type RefObject, useEffect } from 'react'

import { selectedStepAtom } from '../Chat/chat-atoms'
import { focusBordersAtom } from '../state/preferences-atoms'
import { currentStepAtom } from '../state/proof-atoms'

/** The attribute marking the elements of a step, i.e. a proof step and its hints */
const STEP_ATTRIBUTE = 'data-step'

/** Whether `element` is inside an element of a proof step, see `useStepSelection` */
export function isInStep(element: EventTarget | null) {
  return element instanceof Element && !!element.closest(`[${STEP_ATTRIBUTE}]`)
}

/**
 * Makes an element of the proof step `step` focusable. When clicked away, the last step
 * is focused again.
 */
export function useStepSelection(step: number) {
  const [selectedStep, setSelectedStep] = useAtom(selectedStepAtom)
  const currentStep = useAtomValue(currentStepAtom)
  const focusBorders = useAtomValue(focusBordersAtom)
  return {
    props: {
      tabIndex: 0,
      [STEP_ATTRIBUTE]: step,
      onFocus: () => setSelectedStep(step),
      onBlur: (e: FocusEvent) => {
        // moving to another step selects that one in its `onFocus`
        if (!isInStep(e.relatedTarget)) setSelectedStep(undefined)
      },
    },
    // `currentStep` might be -1
    selected: (selectedStep ?? Math.max(currentStep, 0)) === step,
    className: focusBorders ? '' : 'outline-none focus-visible:shadow-none',
  }
}

/** The closest ancestor of `element` which scrolls vertically */
function scrollParent(element: Element) {
  for (let el = element.parentElement; el; el = el.parentElement) {
    const { overflowY } = getComputedStyle(el)
    if (overflowY === 'auto' || overflowY === 'scroll') return el
  }
  return null
}

/** The first element of the proof step `step` inside `container` */
export function firstStepElement(container: Element | null, step: number) {
  return container?.querySelector(`[${STEP_ATTRIBUTE}="${step}"]`) ?? null
}

/**
 * Scrolls the closest scrolling ancestor of `element` to the top of `element`.
 */
export function scrollToTop(
  element: Element,
  behavior: ScrollBehavior = 'auto',
) {
  const scroller = scrollParent(element)
  if (!scroller) return
  const offset =
    element.getBoundingClientRect().top - scroller.getBoundingClientRect().top
  scroller.scrollTo({ top: scroller.scrollTop + offset - 8, behavior })
}

/** Scrolls to the start of the first element of the selected step inside `ref` */
export function useScrollToSelectedStep(ref: RefObject<HTMLElement | null>) {
  const selectedStep = useAtomValue(selectedStepAtom)
  useEffect(() => {
    if (selectedStep === undefined) return
    const element = firstStepElement(ref.current, selectedStep)
    if (element) scrollToTop(element, 'smooth')
  }, [ref, selectedStep])
}

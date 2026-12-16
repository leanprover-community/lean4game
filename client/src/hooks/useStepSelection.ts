import { useAtom, useAtomValue } from 'jotai'
import { type FocusEvent, type RefObject, useEffect } from 'react'
import { twMerge } from 'tailwind-merge'

import { selectedStepAtom } from '../Chat/chat-atoms'
import { currentStepAtom } from '../state/proof-atoms'

/** The attribute marking the elements of a step, i.e. a proof step and its hints */
const STEP_ATTRIBUTE = 'data-step'

/**
 * Makes an element of the proof step `step` focusable. When clicked away, the last step
 * is focused again.
 */
export function useStepSelection(step: number) {
  const [selectedStep, setSelectedStep] = useAtom(selectedStepAtom)
  const currentStep = useAtomValue(currentStepAtom)
  return {
    props: {
      tabIndex: 0,
      [STEP_ATTRIBUTE]: step,
      onFocus: () => setSelectedStep(step),
      onBlur: (e: FocusEvent) => {
        // moving to another step selects that one in its `onFocus`
        const target = e.relatedTarget
        if (
          !(target instanceof Element) ||
          !target.closest(`[${STEP_ATTRIBUTE}]`)
        )
          setSelectedStep(undefined)
      },
    },
    // fading the other steps replaces the outline
    className: twMerge(
      'outline-none',
      (selectedStep ?? currentStep) !== step && 'opacity-50',
    ),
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

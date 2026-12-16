import { faClockRotateLeft } from '@fortawesome/free-solid-svg-icons'
import { FontAwesomeIcon } from '@fortawesome/react-fontawesome'
import { useAtom, useAtomValue, useSetAtom } from 'jotai'
import { useEffect, useRef } from 'react'
import { useTranslation } from 'react-i18next'
import { twMerge } from 'tailwind-merge'

import { useFocusOnLevelOpen } from '../../hooks/useFocusOnLevelOpen'
import { proofCheckAtom } from '../../state/proof-atoms'
import { CommandInput, focusAtEnd } from './CommandInput'
import {
  submitTacticAtom,
  typewriterFocusAtom,
  typewriterInputAtom,
  typewriterInputHiddenAtom,
} from './typewriter-atoms'
import { useCommandHistory } from './useCommandHistory'
import { useInsertion } from './useInsertion'

/**
 * The input line at the bottom of the typewriter. While the proof is checked, it is
 * disabled and keeps the command, which stays there if it failed. Shift+↑/↓ browse the
 * earlier commands, see `useCommandHistory`.
 */
export function TypewriterInput() {
  const { t } = useTranslation()
  const [input, setInput] = useAtom(typewriterInputAtom)
  const submitTactic = useSetAtom(submitTacticAtom)
  const focusRequest = useAtomValue(typewriterFocusAtom)
  const { data, error, isFetching } = useAtomValue(proofCheckAtom)
  const textareaRef = useRef<HTMLTextAreaElement>(null)
  // a new command must be based on the result of the previous one
  const disabled = isFetching || (!data && !error)

  // nothing to do once there are no goals left
  const hidden = useAtomValue(typewriterInputHiddenAtom)
  // while hidden, there is no goal to insert at, see `insertInTypewriterAtom`
  const insertion = useInsertion(textareaRef, input, setInput, !hidden)
  const history = useCommandHistory(textareaRef, input, setInput)

  // focus with the cursor at the end, also when it shows up again, e.g. after a retry
  useEffect(() => {
    if (focusRequest > 0 && !hidden) focusAtEnd(textareaRef.current)
  }, [focusRequest, hidden])

  // focus input when page loaded
  useFocusOnLevelOpen(textareaRef, !disabled && !hidden)

  if (hidden) return null

  return (
    <CommandInput
      ref={textareaRef}
      value={input}
      {...insertion}
      // the command stays until its result arrives, see `proofResultEffect`. An
      // unchanged proof is not checked again, the command just stays.
      onSubmit={text => {
        history.reset()
        submitTactic(text)
      }}
      onKeyDown={history.onKeyDown}
      disabled={disabled}
      pending={isFetching}
      placeholder={t('typewriter.inputPlaceholder')}
      className="shrink-0"
    >
      {history.position && <HistoryTab position={history.position} />}
    </CommandInput>
  )
}

/**
 * A tab on top of the input line while browsing the earlier commands, showing which one
 * is shown, e.g. "History 3/12"
 */
function HistoryTab({ position: [n, total] }: { position: [number, number] }) {
  const { t } = useTranslation()
  return (
    <div
      className={twMerge(
        'absolute right-2 bottom-full z-10 flex items-center gap-1.5 rounded-t-md',
        'bg-primary px-2.5 pt-1 pb-0.5 text-xs text-white',
      )}
      title={t('typewriter.historyTitle')}
      aria-live="polite"
    >
      <FontAwesomeIcon icon={faClockRotateLeft} />
      <span>{t('typewriter.history')}</span>
      <span className="font-mono tabular-nums">
        {n}/{total}
      </span>
    </div>
  )
}

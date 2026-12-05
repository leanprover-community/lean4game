import {
  faDeleteLeft,
  faWandMagicSparkles,
} from '@fortawesome/free-solid-svg-icons'
import { FontAwesomeIcon } from '@fortawesome/react-fontawesome'
import { useAtom, useAtomValue, useSetAtom } from 'jotai'
import { useEffect, useRef } from 'react'
import { useTranslation } from 'react-i18next'
import { twMerge } from 'tailwind-merge'

import { useFocusOnLevelOpen } from '../../hooks/useFocusOnLevelOpen'
import { mobileAtom } from '../../state/preferences-atoms'
import { hasError, proofCheckAtom } from '../../state/proof-atoms'
import { CommandInput, focusAtEnd } from '../Typewriter/CommandInput'
import {
  retryFromStepAtom,
  submitTacticAtom,
  typewriterFocusAtom,
  typewriterInputAtom,
  typewriterInputHiddenAtom,
} from '../Typewriter/typewriter-atoms'
import { useInsertion } from '../Typewriter/useInsertion'

/**
 * The input line at the bottom of the PaperProof mask, a copy of `TypewriterInput` with an
 * additional "Undo Step" button above it. While the proof is checked, it is disabled and keeps the
 * command, which stays there if it failed.
 */
export function PaperProofInput() {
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

  // focus with the cursor at the end, also when it shows up again, e.g. after a retry
  useEffect(() => {
    if (focusRequest > 0 && !hidden) focusAtEnd(textareaRef.current)
  }, [focusRequest, hidden])

  // focus input when page loaded
  useFocusOnLevelOpen(textareaRef, !disabled && !hidden)

  return (
    // the undo button floats above the input line, 8px above the execute button
    <div className="relative shrink-0">
      <UndoButton disabled={disabled} />
      {!hidden && (
        <CommandInput
          ref={textareaRef}
          value={input}
          {...insertion}
          // the command stays until its result arrives, see `proofResultEffect`. An
          // unchanged proof is not checked again, the command just stays.
          onSubmit={submitTactic}
          disabled={disabled}
          pending={isFetching}
          placeholder={t('typewriter.inputPlaceholder')}
        />
      )}
    </div>
  )
}

/**
 * Puts the last successful step back into the input line, see `retryFromStepAtom`. A failed
 * last command is not a step of the proof, it is already in the input line.
 */
function UndoButton({ disabled }: { disabled: boolean }) {
  const { t } = useTranslation()
  const mobile = useAtomValue(mobileAtom)
  const retryFromStep = useSetAtom(retryFromStepAtom)
  const steps = useAtomValue(proofCheckAtom).data?.steps ?? []
  const failed = steps.length > 1 && hasError(steps.at(-1))
  // step 0 is the initial state, which cannot be undone
  const index = steps.length - (failed ? 2 : 1)
  if (index < 1) return null

  return (
    <button
      type="button"
      disabled={disabled}
      title={t('paperproof.undoTitle')}
      aria-label={t('paperproof.undo')}
      className={twMerge(
        // `right-2` like the execute button, which sits in the `p-2` of the input line
        'absolute right-2 bottom-full z-1 mb-2 h-7.5 cursor-pointer rounded-sm',
        'bg-primary whitespace-nowrap text-white',
        'disabled:cursor-default disabled:bg-gray-300 disabled:text-gray-500',
        'dark:disabled:bg-gray-700',
        mobile ? 'w-7.5' : 'min-w-24 px-3',
      )}
      onClick={() => retryFromStep(index)}
    >
      {mobile ? (
        <FontAwesomeIcon icon={faDeleteLeft} />
      ) : (
        // as wide as the execute button: its content is stacked invisibly behind
        <span className="grid justify-items-center">
          <span aria-hidden className="invisible col-start-1 row-start-1">
            <FontAwesomeIcon icon={faWandMagicSparkles} />
            &nbsp;{t('typewriter.execute')}
          </span>
          <span className="col-start-1 row-start-1">
            <FontAwesomeIcon icon={faDeleteLeft} />
            &nbsp;{t('paperproof.undo')}
          </span>
        </span>
      )}
    </button>
  )
}

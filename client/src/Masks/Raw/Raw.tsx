import { faCopy, faSpinner } from '@fortawesome/free-solid-svg-icons'
import { FontAwesomeIcon } from '@fortawesome/react-fontawesome'
import { useAtom, useAtomValue, useSetAtom } from 'jotai'
import { useEffect, useRef, useState, useSyncExternalStore } from 'react'
import { useTranslation } from 'react-i18next'
import { twMerge } from 'tailwind-merge'

import { selectedStepAtom } from '../../Chat/chat-atoms'
import { Toast } from '../../components/Toast'
import { WorldImage } from '../../components/WorldImage'
import { GoalTabs } from '../../GoalView/GoalTabs'
import { HoverProvider } from '../../GoalView/HoverCode'
import { useAbbreviations } from '../../hooks/useAbbreviations'
import { useFocusOnLevelOpen } from '../../hooks/useFocusOnLevelOpen'
import { focusBordersAtom } from '../../state/preferences-atoms'
import { proofOfCode } from '../../state/progress-schema'
import {
  currentStepAtom,
  hasError,
  leanInstanceAtom,
  proofAtom,
  proofCheckAtom,
} from '../../state/proof-atoms'
import { levelInfoAtom } from '../../state/query-atoms'
import { codeFieldProps } from '../../utils/text-field'
import { useLeanPhaseText } from '../LeanProgress'
import { AbbreviationBar } from '../Typewriter/CommandInput'
import { LineNumbers } from './LineNumbers'
import { stepAtLine } from './proof-lines'
import { copyRawCodeAtom, rawToastAtom } from './raw-insert-atoms'
import { Transcript, useTranscriptEntries } from './Transcript'

/** How long typing has to pause before the proof is checked */
const CHECK_DELAY_MS = 600

/** Whether two proofs have the same steps */
function sameProof(a: string[], b: string[]) {
  return a.length === b.length && a.every((step, i) => step === b[i])
}

/**
 * A minimalistic mask showing the source code. Mostly intended for debugging
 * to copy code to and from the game.
 */
export function Raw() {
  const { t } = useTranslation()
  const levelInfo = useAtomValue(levelInfoAtom).data
  const [proof, setProof] = useAtom(proofAtom)
  const instance = useAtomValue(leanInstanceAtom)
  const check = useAtomValue(proofCheckAtom)
  const copyCode = useSetAtom(copyRawCodeAtom)
  // the text as typed (e.g. including newlines)
  const [text, setText] = useState(() => proof.join('\n'))
  // the Lean instance is starting, or the proof is checked
  const waiting = instance.isPending || check.isFetching
  // before the first result, e.g. while the imports of the game are loaded
  const phaseText = useLeanPhaseText()
  const waitingText = check.data === undefined ? phaseText : t('masks.checking')

  // take over a proof changed elsewhere, e.g. when going to another level
  const [shownProof, setShownProof] = useState(proof)
  if (proof !== shownProof) {
    setShownProof(proof)
    if (!sameProof(proofOfCode(text), proof)) setText(proof.join('\n'))
  }

  const textareaRef = useRef<HTMLTextAreaElement>(null)
  const abbreviations = useAbbreviations(textareaRef, text, setText)
  // the abbreviation still to be completed
  const abbreviation = useSyncExternalStore(
    abbreviations.subscribe,
    abbreviations.typed,
  )

  // only check once typing stopped and abbreviations are resolved
  useEffect(() => {
    const newProof = proofOfCode(text)
    if (abbreviation !== undefined || sameProof(newProof, proof)) return
    const timeout = setTimeout(() => setProof(newProof), CHECK_DELAY_MS)
    return () => clearTimeout(timeout)
  }, [text, proof, setProof, abbreviation])

  // unknown until the cursor is placed
  const [cursorLine, setCursorLine] = useState<number>()
  const updateCursorLine = () => {
    const textarea = textareaRef.current
    if (!textarea) return
    const lines = textarea.value.slice(0, textarea.selectionStart).split('\n')
    const atLineStart = lines.at(-1)?.trim() === ''
    setCursorLine(lines.length - (atLineStart ? 2 : 1))
  }

  // while editing, the chat selects the step at the cursor; it has no hints for a failed
  // last step
  const [editing, setEditing] = useState(false)
  const setSelectedStep = useSetAtom(selectedStepAtom)
  const currentStep = useAtomValue(currentStepAtom)
  const steps = check.data?.steps
  useEffect(() => {
    if (!editing || !steps || cursorLine === undefined) return
    setSelectedStep(Math.min(stepAtLine(steps, text, cursorLine), currentStep))
  }, [editing, steps, text, cursorLine, currentStep, setSelectedStep])
  // e.g. when switching to the typewriter while editing
  useEffect(() => () => setSelectedStep(undefined), [setSelectedStep])

  const entries = useTranscriptEntries(text)
  const messageLines = new Set(entries.map(entry => entry.line))

  const focusBorders = useAtomValue(focusBordersAtom)

  // focus input when page loaded
  useFocusOnLevelOpen(textareaRef, true)

  return (
    <div className="relative h-full">
      <WorldImage className="object-center opacity-50" />
      <div
        className={twMerge(
          'relative flex-col h-full p-2 text-left font-mono text-sm',
          'leading-normal text-(--text-h)',
        )}
      >
        <pre className="m-0 shrink-0 px-2 pb-1 wrap-break-word whitespace-pre-wrap [font:inherit]">
          {levelInfo?.descrFormat ?? ''}
        </pre>
        <div className="relative flex-col min-h-0 flex-1">
          <div className="flex shrink-0 justify-end pb-1">
            <button
              type="button"
              className={twMerge(
                'h-7.5 w-7.5 shrink-0 cursor-pointer rounded-sm bg-(--bg)',
                'text-gray-500 hover:text-primary',
              )}
              title={t('masks.copyCode')}
              aria-label={t('masks.copyCode')}
              onClick={() => copyCode(text)}
            >
              <FontAwesomeIcon icon={faCopy} aria-hidden />
            </button>
          </div>
          <div className="relative flex-col max-h-1/2 min-h-0 bg-(--bg) pl-[3ch]">
            <LineNumbers
              text={text}
              textareaRef={textareaRef}
              shown={messageLines}
            />
            <textarea
              ref={textareaRef}
              className={twMerge(
                'block min-h-[calc(3lh+1rem)] w-full resize-none rounded-sm',
                'border-0 bg-(--code-bg) p-2 [font:inherit] text-inherit',
                'field-sizing-content',
                !focusBorders &&
                  'focus:ring-1 focus:ring-primary focus:outline-none',
              )}
              aria-label={t('masks.proof')}
              value={text}
              onChange={() => {
                abbreviations.input()
                updateCursorLine()
              }}
              onSelect={() => {
                abbreviations.select()
                updateCursorLine()
              }}
              onFocus={() => setEditing(true)}
              onBlur={() => {
                setEditing(false)
                setSelectedStep(undefined)
              }}
              onCompositionStart={() => abbreviations.compositionStart()}
              onCompositionEnd={() => abbreviations.compositionEnd()}
              onKeyDown={ev => {
                // otherwise Tab moves the focus as usual
                if (ev.key === 'Tab' && abbreviations.tracking) {
                  ev.preventDefault()
                  void abbreviations.replaceAll()
                }
              }}
              {...codeFieldProps}
            />
            {waiting && (
              <output
                className="pointer-events-none absolute right-2 bottom-1.5 opacity-50"
                title={waitingText}
              >
                <span className="sr-only">{waitingText}</span>
                <FontAwesomeIcon icon={faSpinner} spinPulse aria-hidden />
              </output>
            )}
            <AbbreviationBar
              abbreviations={abbreviations}
              below
              className="left-[3ch] mt-px"
            />
          </div>
          <Transcript entries={entries} />
        </div>
        <CursorGoals text={text} cursorLine={cursorLine ?? -1} />
      </div>
      <Toast messageAtom={rawToastAtom} />
    </div>
  )
}

/**
 * The goals after the step at the cursor, like in the typewriter, with a tab per goal, or
 * before it if it has an error. At the bottom of the mask, at most a third of its height.
 */
function CursorGoals({
  text,
  cursorLine,
}: {
  text: string
  cursorLine: number
}) {
  const { t } = useTranslation()
  const check = useAtomValue(proofCheckAtom)
  const result = check.data
  if (!result) return null
  let index = stepAtLine(result.steps, text, cursorLine)
  // a step with an error has no goals: the goals it failed on
  while (index > 0 && hasError(result.steps.at(index))) index--
  const step = result.steps.at(index)
  if (!step) return null
  return (
    <section
      aria-label={t('typewriter.goal')}
      className={twMerge(
        'mt-2 max-h-1/3 shrink-0 overflow-y-auto rounded-sm bg-(--section-bg) px-2',
        'font-sans text-base',
        check.isPlaceholderData && 'opacity-60',
      )}
    >
      <HoverProvider hovers={result.hovers} hoverDocs={result.hoverDocs}>
        {step.goals.length > 0 ? (
          // back to the first goal at another step
          <GoalTabs key={index} goals={step.goals} current insertable={false} />
        ) : (
          <p className="m-0 py-2 text-(--text)">
            {t('typewriter.noGoalsLeft')}
          </p>
        )}
      </HoverProvider>
    </section>
  )
}

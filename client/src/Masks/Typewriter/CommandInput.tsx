import {
  faClockRotateLeft,
  faSpinner,
  faWandMagicSparkles,
} from '@fortawesome/free-solid-svg-icons'
import { FontAwesomeIcon } from '@fortawesome/react-fontawesome'
import { useAtomValue } from 'jotai'
import {
  type KeyboardEvent,
  type ReactNode,
  type RefObject,
  type SyntheticEvent,
  useLayoutEffect,
  useSyncExternalStore,
} from 'react'
import { useTranslation } from 'react-i18next'
import { twMerge } from 'tailwind-merge'

import {
  abbreviationSuggestions,
  useAbbreviations,
} from '../../hooks/useAbbreviations'
import { focusBordersAtom, mobileAtom } from '../../state/preferences-atoms'
import { codeFieldProps } from '../../utils/text-field'

/**
 * While an abbreviation is typed, a bar with the first symbols it could become. The first
 * one is what space or Tab would insert.
 */
export function AbbreviationBar({
  abbreviations,
  below = false,
  className,
}: {
  abbreviations: ReturnType<typeof useAbbreviations>
  below?: boolean
  className?: string
}) {
  const typed = useSyncExternalStore(
    abbreviations.subscribe,
    abbreviations.typed,
  )
  // a lone abbreviation character would match everything, with no sensible order
  if (!typed) return null
  const suggestions = abbreviationSuggestions(typed, 5)
  if (suggestions.length === 0) return null
  return (
    <div
      className={twMerge(
        'absolute left-0 right-0 z-10 flex h-8 items-center gap-1 px-1',
        'border-primary bg-sky-100 text-(--text-h) dark:bg-sky-950',
        below
          ? 'top-full rounded-b-lg border-b'
          : 'bottom-full rounded-t-lg border-t',
        className,
      )}
    >
      {suggestions.map(({ symbol, abbreviation }, i) => (
        <button
          key={abbreviation}
          type="button"
          className={twMerge(
            'flex h-6 min-w-0 flex-1 basis-0 cursor-pointer items-baseline',
            'justify-center gap-1.5 overflow-hidden rounded-sm px-1.5',
            'hover:bg-primary/25',
            i === 0 && 'bg-primary/15',
          )}
          // keep the focus and the cursor in the input
          onMouseDown={ev => ev.preventDefault()}
          onClick={() => void abbreviations.accept(abbreviation)}
        >
          <span className="shrink-0 font-mono font-bold">
            {symbol.replace('$CURSOR', '')}
          </span>
          <span className="truncate text-xs opacity-70">{abbreviation}</span>
        </button>
      ))}
    </div>
  )
}

/**
 * The typewriter's input for Lean commands: a blue frame, grey while `disabled`, with an
 * execute button. Used for the input line at the bottom and for editing earlier steps.
 * Enter or the button submits it, Ctrl+Enter (or Shift+Enter) starts a new line, Escape
 * calls `onCancel`, Tab completes a unicode abbreviation like `\to`. It grows with its
 * content. `children` are further buttons after the execute button, or absolutely
 * positioned decorations of the frame; `className` places it. `onKeyDown` sees the keys
 * first and takes one by calling `preventDefault`.
 */
export function CommandInput({
  ref,
  value,
  onChange,
  onSubmit,
  onCancel,
  onSelectionChange,
  onFocus,
  onKeyDown,
  disabled,
  pending = false,
  placeholder,
  className,
  children,
}: {
  ref: RefObject<HTMLTextAreaElement | null>
  value: string
  onChange: (value: string) => void
  onSubmit: (value: string) => void
  onCancel?: () => void
  onSelectionChange?: (selection: [number, number]) => void
  onFocus?: () => void
  onKeyDown?: (ev: KeyboardEvent<HTMLTextAreaElement>) => void
  disabled: boolean
  pending?: boolean
  placeholder?: string
  className?: string
  children?: ReactNode
}) {
  const { t } = useTranslation()
  const mobile = useAtomValue(mobileAtom)
  const focusBorders = useAtomValue(focusBordersAtom)
  const abbreviations = useAbbreviations(ref, value, onChange)

  // grow with the content, up to a third of the window
  useLayoutEffect(() => {
    const textarea = ref.current
    if (!textarea) return
    textarea.style.height = 'auto'
    textarea.style.height = `${Math.min(textarea.scrollHeight, window.innerHeight / 3)}px`
    // oxlint-disable-next-line react/exhaustive-effect-dependencies -- `value` triggers the resize
  }, [ref, value])

  const submit = (ev: SyntheticEvent) => {
    ev.preventDefault()
    if (disabled) return
    void abbreviations.replaceAll().then(text => {
      if (text.trim().length > 0) onSubmit(text)
    })
  }

  return (
    <form
      className={twMerge(
        'relative flex items-end gap-2 bg-primary p-2',
        disabled && 'bg-gray-300 dark:bg-gray-700',
        className,
      )}
      onSubmit={submit}
    >
      <AbbreviationBar abbreviations={abbreviations} />
      <textarea
        ref={ref}
        rows={1}
        value={value}
        disabled={disabled}
        aria-label={placeholder}
        placeholder={placeholder}
        className={twMerge(
          'min-h-7.5 min-w-0 flex-1 resize-none bg-(--bg) px-2.5 py-0.5',
          'font-mono text-(--text-h)',
          !focusBorders && 'outline-none focus-visible:shadow-none',
          'disabled:bg-gray-100 disabled:text-gray-500',
          'dark:disabled:bg-gray-800 dark:disabled:text-gray-400',
        )}
        {...codeFieldProps}
        onChange={() => abbreviations.input()}
        onFocus={onFocus}
        onSelect={ev => {
          abbreviations.select()
          const { selectionStart, selectionEnd } = ev.currentTarget
          onSelectionChange?.([selectionStart, selectionEnd])
        }}
        onCompositionStart={() => abbreviations.compositionStart()}
        onCompositionEnd={() => abbreviations.compositionEnd()}
        onKeyDown={ev => {
          onKeyDown?.(ev)
          if (ev.defaultPrevented) return
          if (ev.key === 'Escape' && onCancel) {
            ev.preventDefault()
            onCancel()
          }
          // otherwise Tab moves the focus as usual
          if (ev.key === 'Tab' && abbreviations.tracking) {
            ev.preventDefault()
            void abbreviations.replaceAll()
          }
          // not while composing a character with an input method
          if (ev.key !== 'Enter' || ev.nativeEvent.isComposing) return
          const textarea = ev.currentTarget
          if (ev.ctrlKey || ev.metaKey) {
            // a textarea ignores Ctrl+Enter, so insert the new line ourselves
            ev.preventDefault()
            textarea.setRangeText(
              '\n',
              textarea.selectionStart,
              textarea.selectionEnd,
              'end',
            )
            abbreviations.input()
          } else if (!ev.shiftKey) {
            submit(ev)
          }
        }}
      />
      <button
        type="submit"
        disabled={disabled}
        title={t('typewriter.execute')}
        aria-label={t('typewriter.execute')}
        className={twMerge(
          'h-7.5 shrink-0 cursor-pointer rounded-sm bg-(--bg)',
          'whitespace-nowrap text-primary',
          'disabled:cursor-default disabled:text-gray-500',
          mobile ? 'w-7.5' : 'min-w-24 px-3',
        )}
      >
        {pending ? (
          <FontAwesomeIcon icon={faSpinner} spinPulse />
        ) : (
          <FontAwesomeIcon icon={faWandMagicSparkles} />
        )}
        {!mobile && <>&nbsp;{t('typewriter.execute')}</>}
      </button>
      {children}
    </form>
  )
}

/**
 * A tab on top of a `CommandInput` while browsing the earlier commands, showing which one
 * is shown, e.g. "History 3/12", see `useCommandHistory`
 */
export function HistoryTab({
  position: [n, total],
}: {
  position: [number, number]
}) {
  const { t } = useTranslation()
  return (
    <div
      className={twMerge(
        'absolute left-2 bottom-full z-10 flex items-center gap-1.5 rounded-t-md',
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

/** Focuses `textarea` with the cursor at the end */
export function focusAtEnd(textarea: HTMLTextAreaElement | null) {
  if (!textarea) return
  textarea.focus()
  textarea.setSelectionRange(textarea.value.length, textarea.value.length)
}

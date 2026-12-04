import {
  type ComponentProps,
  type ComponentType,
  type RefObject,
  useEffect,
  useMemo,
  useRef,
  useState,
} from 'react'
import { twMerge } from 'tailwind-merge'

import {
  highlightLines,
  identifiersOf,
  type Token,
  tokenClass,
} from './lean-highlight'
import {
  type LineMark,
  messagesAt,
  occurrenceColumns,
  selectedName,
  severityByColumn,
  underlines,
} from './marks'

export type { LineMark, LineRange } from './marks'

/** The type of the local name `name` at the 0-based `line`, and its value if it has one */
export type TypeOf = (
  name: string,
  line: number,
) => { name: string; type: string; value?: string } | undefined

/** What a hover is shown for: a tactic, or another name, e.g. of a theorem */
export type HoverComponent = ComponentType<{
  name: string
  kind: 'tactic' | 'name'
}>

/**
 * The layout both layers share, so that the highlighted copy wraps exactly like the text
 * of the text field. Everything that changes the width of a character must be here.
 */
const layer = twMerge(
  'm-0 box-border border-0 px-2 py-1.5 font-mono text-sm leading-normal',
  'tracking-normal [font-variant-ligatures:none] [tab-size:2]',
  'whitespace-pre-wrap wrap-break-word',
)

const markClass: Record<LineMark['severity'], { line: string; text: string }> =
  {
    error: {
      line: 'bg-red-500/10',
      text: 'underline decoration-wavy decoration-red-600 dark:decoration-red-400 underline-offset-[3px]',
    },
    warning: {
      line: 'bg-amber-500/10',
      text: 'underline decoration-wavy decoration-amber-600 dark:decoration-amber-400 underline-offset-[3px]',
    },
    information: { line: '', text: '' },
    solved: { line: '', text: '' },
  }

const gutterClass: Record<LineMark['severity'], string> = {
  error: 'text-red-700 dark:text-red-400 font-bold',
  warning: 'text-amber-700 dark:text-amber-400',
  information: 'text-sky-700 dark:text-sky-400',
  solved: 'text-green-700 dark:text-green-400',
}

const gutterIcon: Record<LineMark['severity'], string> = {
  error: '✕',
  warning: '!',
  information: 'i',
  solved: '✓',
}

/**
 * A text field for Lean code with syntax highlighting: the text field's own text is
 * transparent, and a highlighted copy lies below it in the same grid cell, so both have
 * the same size and wrap the same way. The field grows with its content; `className`
 * limits its height, then it scrolls.
 *
 * With `gutter`, each line gets its number, coloured by its `marks`, which also tint and
 * underline the line, e.g. an error. `currentLine` is highlighted while focused. `stale`
 * dims the marks, e.g. while the text is changed and not checked again yet.
 */
export function CodeArea({
  ref,
  value,
  gutter = false,
  marks,
  currentLine,
  stale = false,
  NameHover,
  typeOf,
  className,
  textareaClassName,
  disabled,
  ...props
}: Omit<ComponentProps<'textarea'>, 'value' | 'ref'> & {
  ref: RefObject<HTMLTextAreaElement | null>
  value: string
  gutter?: boolean
  marks?: ReadonlyMap<number, LineMark>
  currentLine?: number
  stale?: boolean
  /** shown when hovering a name in the code, e.g. its documentation */
  NameHover?: HoverComponent
  /** the type of the local name at a line, e.g. of a hypothesis, shown when hovering it */
  typeOf?: TypeOf
  textareaClassName?: string
}) {
  const lines = useMemo(() => highlightLines(value), [value])
  const container = useRef<HTMLDivElement>(null)
  // the name that is selected, whose other occurrences are highlighted
  const [occurrence, setOccurrence] = useState<string>()
  useEffect(() => {
    const textarea = ref.current
    if (!textarea) return
    const update = () => {
      const name =
        document.activeElement === textarea
          ? selectedName(
              textarea.value,
              textarea.selectionStart,
              textarea.selectionEnd,
            )
          : undefined
      setOccurrence(name)
    }
    const events = ['select', 'keyup', 'mouseup', 'input', 'focus', 'blur']
    for (const event of events) textarea.addEventListener(event, update)
    return () => {
      for (const event of events) textarea.removeEventListener(event, update)
    }
  }, [ref])
  // room for the widest number and a mark
  const gutterWidth = gutter
    ? `${String(lines.length).length + 3}ch`
    : undefined

  return (
    <div
      ref={container}
      className={twMerge(
        'group/code relative grid min-h-0 overflow-y-auto',
        'focus-within:ring-1 focus-within:ring-primary',
        'bg-(--code-bg) text-(--text-h)',
        className,
      )}
    >
      {gutter && (
        // the gutter's background, the numbers are part of the lines below
        <div
          aria-hidden
          className="pointer-events-none absolute inset-y-0 left-0 border-r border-(--border) bg-(--section-bg)"
          style={{ width: gutterWidth }}
        />
      )}
      <div
        aria-hidden
        className={twMerge(
          layer,
          'pointer-events-none relative [grid-area:1/1] select-none',
          disabled && 'opacity-60',
        )}
        style={{ paddingLeft: gutterWidth && `calc(${gutterWidth} + 0.5rem)` }}
      >
        {lines.map((tokens, i) => {
          const mark = marks?.get(i)
          const current = i === currentLine
          return (
            <div
              key={i}
              className={twMerge(
                'relative -mx-2 px-2',
                // an error's tint wins over the line of the caret
                mark && !stale && markClass[mark.severity].line
                  ? markClass[mark.severity].line
                  : current && 'group-focus-within/code:bg-primary/8',
              )}
              style={
                gutterWidth
                  ? {
                      marginLeft: `calc(-${gutterWidth} - 0.5rem)`,
                      paddingLeft: `calc(${gutterWidth} + 0.5rem)`,
                    }
                  : undefined
              }
            >
              {gutterWidth && (
                <span
                  data-line-number={i + 1}
                  data-mark={mark?.severity}
                  className={twMerge(
                    'absolute top-0 left-0 flex justify-end gap-1 pr-1.5 text-(--text) tabular-nums',
                    'transition-opacity',
                    current && 'text-(--text-h)',
                    mark && gutterClass[mark.severity],
                    stale && 'opacity-50',
                  )}
                  style={{ width: gutterWidth }}
                >
                  {mark && <span>{gutterIcon[mark.severity]}</span>}
                  <span>{i + 1}</span>
                </span>
              )}
              <Line
                tokens={tokens}
                mark={stale ? undefined : mark}
                lineIndex={i}
                occurrence={occurrence}
                hoverNames={NameHover !== undefined}
              />
            </div>
          )
        })}
      </div>
      <textarea
        ref={ref}
        value={value}
        disabled={disabled}
        spellCheck={false}
        autoCapitalize="off"
        autoCorrect="off"
        autoComplete="off"
        className={twMerge(
          layer,
          // stretched to the grid row, i.e. the height of the highlighted copy
          'relative block w-full resize-none overflow-hidden [grid-area:1/1]',
          'bg-transparent text-transparent caret-(--text-h) outline-none',
          'selection:bg-primary/25 selection:text-transparent',
          'placeholder:text-(--text) placeholder:opacity-80',
          'disabled:cursor-not-allowed',
          textareaClassName,
        )}
        style={{ paddingLeft: gutterWidth && `calc(${gutterWidth} + 0.5rem)` }}
        {...props}
      />
      <CodeHover
        container={container}
        value={value}
        marks={stale ? undefined : marks}
        NameHover={NameHover}
        typeOf={typeOf}
      />
    </div>
  )
}

/**
 * A line's tokens, with the parts that the mark's messages apply to underlined. These
 * parts take the mouse, which the text field above them does not, so that `DiagnosticHover`
 * finds them with `elementsFromPoint`: `data-diag-line` and `data-diag-col` say where.
 */
function Line({
  tokens,
  mark,
  lineIndex,
  occurrence,
  hoverNames,
}: {
  tokens: Token[]
  mark?: LineMark
  lineIndex: number
  occurrence?: string
  /** the names in the line take the mouse, to show something when hovering them */
  hoverNames: boolean
}) {
  // an empty line still needs its height
  if (tokens.length === 0) return '​'
  const text = tokens.map(t => t.text).join('')
  const severities = severityByColumn(text, underlines(text, mark?.ranges))
  // the other occurrences of the selected name, but not in comments or strings
  const named = occurrence ? occurrenceColumns(text, occurrence) : undefined
  if (named) {
    let at = 0
    for (const token of tokens) {
      if (token.kind === 'comment' || token.kind === 'string')
        named.fill(false, at, at + token.text.length)
      at += token.text.length
    }
  }
  // the names which are not tactics, which have a token of their own
  const words = Array.from<{ name: string; from: number } | undefined>({
    length: text.length,
  })
  if (hoverNames) {
    let at = 0
    for (const token of tokens) {
      if (token.kind === 'text')
        for (const id of identifiersOf(token.text)) {
          const word = { name: id.name, from: at + id.from }
          for (let c = word.from; c < at + id.to; c++) words[c] = word
        }
      at += token.text.length
    }
  }
  if (
    severities.every(s => s === undefined) &&
    !named?.includes(true) &&
    words.every(w => w === undefined)
  )
    return tokens.map((t, i) => (
      <TokenSpan
        key={i}
        token={t}
        tactic={t.kind === 'tactic' ? t.text : undefined}
      />
    ))

  // the way each column is shown
  const key = (column: number) =>
    `${severities[column] ?? ''}${named?.[column] ? '*' : ''}${words[column]?.from ?? ''}`
  const out = []
  let offset = 0
  for (const [i, token] of tokens.entries()) {
    // cut the token where the way it is shown changes
    let start = 0
    for (let c = 1; c <= token.text.length; c++) {
      if (c < token.text.length && key(offset + c) === key(offset + start))
        continue
      const severity = severities[offset + start]
      const isOccurrence = named?.[offset + start] === true
      out.push(
        <TokenSpan
          key={`${i}-${start}`}
          token={{ ...token, text: token.text.slice(start, c) }}
          className={twMerge(
            severity && markClass[severity].text,
            isOccurrence && 'rounded-xs bg-primary/20',
          )}
          diag={severity ? { line: lineIndex, col: offset + start } : undefined}
          occurrence={isOccurrence}
          tactic={token.kind === 'tactic' ? token.text : undefined}
          name={words[offset + start]?.name}
          nameLine={lineIndex}
        />,
      )
      start = c
    }
    offset += token.text.length
  }
  return out
}

function TokenSpan({
  token,
  className,
  diag,
  occurrence,
  tactic,
  name,
  nameLine,
}: {
  token: Token
  className?: string
  diag?: { line: number; col: number }
  occurrence?: boolean
  /** the name of the tactic this is a part of, to show its documentation on hover */
  tactic?: string
  /** the name this is a part of, which is not a tactic */
  name?: string
  /** the line of `name`, to look up its type */
  nameLine?: number
}) {
  const kind = tokenClass[token.kind]
  if (!kind && !className && !name) return token.text
  return (
    <span
      className={twMerge(
        kind,
        className,
        (diag || tactic || name) && 'pointer-events-auto',
      )}
      data-diag-line={diag?.line}
      data-diag-col={diag?.col}
      data-tactic={tactic}
      data-name={name}
      data-name-line={name === undefined ? undefined : nameLine}
      data-occurrence={occurrence || undefined}
    >
      {token.text}
    </span>
  )
}

const hoverColor = {
  error: 'text-red-700 dark:text-red-400',
  warning: 'text-amber-700 dark:text-amber-400',
  information: 'text-sky-700 dark:text-sky-400',
}

/**
 * Shows what there is to know about the text under the pointer, like the hover of an
 * editor: the messages of the check on the text they are underlined in, and the
 * documentation of a tactic. The text field is above the highlighted text, so what is
 * under the pointer is found by `elementsFromPoint`.
 */
function CodeHover({
  container,
  value,
  marks,
  NameHover,
  typeOf,
}: {
  container: RefObject<HTMLDivElement | null>
  value: string
  marks?: ReadonlyMap<number, LineMark>
  NameHover?: HoverComponent
  typeOf?: TypeOf
}) {
  const [hover, setHover] = useState<{
    x: number
    y: number
    messages: ReturnType<typeof messagesAt>
    target?: { name: string; kind: 'tactic' | 'name' }
    typed?: ReturnType<TypeOf>
    // what is shown belongs to a text and its check
    value: string
    marks?: ReadonlyMap<number, LineMark>
  } | null>(null)

  const active =
    marks !== undefined || NameHover !== undefined || typeOf !== undefined
  useEffect(() => {
    const element = container.current
    if (!element || !active) return
    const lines = value.split('\n')
    const move = (e: MouseEvent) => {
      const found = document
        .elementsFromPoint(e.clientX, e.clientY)
        .find(
          (el): el is HTMLElement =>
            el instanceof HTMLElement &&
            (el.dataset.diagLine !== undefined ||
              el.dataset.tactic !== undefined ||
              el.dataset.name !== undefined),
        )
      if (!found) return setHover(null)
      const line = Number(found.dataset.diagLine)
      const col = Number(found.dataset.diagCol)
      const messages =
        found.dataset.diagLine === undefined
          ? []
          : messagesAt(lines[line] ?? '', marks?.get(line)?.ranges, col)
      const target = !NameHover
        ? undefined
        : found.dataset.tactic !== undefined
          ? { name: found.dataset.tactic, kind: 'tactic' as const }
          : found.dataset.name !== undefined
            ? { name: found.dataset.name, kind: 'name' as const }
            : undefined
      // a local name, like a hypothesis, shows its type instead of the documentation
      const typed =
        found.dataset.name !== undefined && found.dataset.nameLine !== undefined
          ? typeOf?.(found.dataset.name, Number(found.dataset.nameLine))
          : undefined
      if (messages.length === 0 && target === undefined && !typed)
        return setHover(null)
      setHover({
        x: e.clientX,
        y: e.clientY,
        messages,
        target,
        typed,
        value,
        marks,
      })
    }
    const hide = () => setHover(null)
    element.addEventListener('mousemove', move)
    element.addEventListener('mouseleave', hide)
    element.addEventListener('scroll', hide)
    element.addEventListener('keydown', hide)
    return () => {
      element.removeEventListener('mousemove', move)
      element.removeEventListener('mouseleave', hide)
      element.removeEventListener('scroll', hide)
      element.removeEventListener('keydown', hide)
    }
  }, [container, value, marks, NameHover, typeOf, active])

  if (!hover || hover.value !== value || hover.marks !== marks) return null
  const below = hover.y < window.innerHeight * 0.6
  return (
    <div
      role="tooltip"
      data-diag-tooltip
      className={twMerge(
        'pointer-events-none fixed z-50 max-h-64 w-max max-w-md overflow-hidden',
        'rounded-sm border border-(--border) bg-(--bg) px-2 py-1.5 shadow-lg',
        'font-mono text-xs whitespace-pre-wrap wrap-break-word text-(--text-h)',
        // hidden unless it has something to show, e.g. for a name without documentation
        'hidden has-[div:not(:empty)]:block',
      )}
      style={{
        left: Math.max(8, Math.min(hover.x + 12, window.innerWidth - 448 - 16)),
        ...(below
          ? { top: hover.y + 18 }
          : { bottom: window.innerHeight - hover.y + 12 }),
      }}
    >
      {hover.messages.map((m, i) => (
        <div
          key={i}
          className={twMerge(
            i > 0 && 'mt-1.5 border-t border-(--border) pt-1.5',
          )}
        >
          <span className={twMerge('font-bold', hoverColor[m.severity])}>
            {m.severity}:{' '}
          </span>
          {m.message}
        </div>
      ))}
      {hover.typed && (
        <div
          className={twMerge(
            hover.messages.length > 0 &&
              'mt-1.5 border-t border-(--border) pt-1.5',
          )}
          data-hover-type
        >
          <span className="font-bold">{hover.typed.name}</span> :{' '}
          {hover.typed.type}
          {hover.typed.value !== undefined && ` := ${hover.typed.value}`}
        </div>
      )}
      {!hover.typed && hover.target !== undefined && (
        <div
          className={twMerge(
            hover.messages.length > 0 &&
              'mt-1.5 border-t border-(--border) pt-1.5',
          )}
        >
          {NameHover && (
            <NameHover name={hover.target.name} kind={hover.target.kind} />
          )}
        </div>
      )}
    </div>
  )
}

/** Highlighted Lean code that is not edited, e.g. an entered command */
export function HighlightedCode({
  code,
  className,
}: {
  code: string
  className?: string
}) {
  const lines = useMemo(() => highlightLines(code), [code])
  return (
    <code
      className={twMerge(
        'block bg-transparent p-0 font-mono text-sm whitespace-pre-wrap wrap-break-word',
        className,
      )}
    >
      {lines.map((tokens, i) => (
        <span key={i}>
          {i > 0 && '\n'}
          {tokens.map((t, j) => (
            <TokenSpan key={j} token={t} />
          ))}
        </span>
      ))}
    </code>
  )
}

/**
 * Inserts `text` in place of the selection of `textarea` as if it was typed: it fires an
 * `input` event and can be undone with Ctrl+Z, which setting the value can't. Callers
 * should still handle the change afterwards, in case the browser lacks `insertText`.
 */
export function insertText(textarea: HTMLTextAreaElement, text: string) {
  textarea.focus()
  // deprecated, but still the only way to keep the browser's undo history
  // oxlint-disable-next-line typescript/no-deprecated
  if (document.execCommand('insertText', false, text)) return
  textarea.setRangeText(
    text,
    textarea.selectionStart,
    textarea.selectionEnd,
    'end',
  )
}

/**
 * The text for a new line at the cursor: the indentation of the current line, two spaces
 * more after a line ending in `by`, as in `have h : P := by`
 */
export function newLineAt(value: string, cursor: number) {
  const line = value.slice(value.lastIndexOf('\n', cursor - 1) + 1, cursor)
  const indent = /^[ \t]*/.exec(line)?.[0] ?? ''
  const deeper = /(^|\s)by\s*$/.test(line) ? '  ' : ''
  return `\n${indent}${deeper}`
}

/** The 0-based line of `cursor` in `value` */
export function lineAt(value: string, cursor: number) {
  let line = 0
  for (
    let i = value.indexOf('\n');
    i !== -1 && i < cursor;
    i = value.indexOf('\n', i + 1)
  )
    line++
  return line
}

/**
 * The lines a selection touches, with their comments toggled like an editor does: if each
 * line with code is a `--` comment, the markers are removed, else they are added to all
 * of them, at the smallest indentation. Empty lines stay. A selection which ends at the
 * start of a line does not touch it. `undefined` if there is no code.
 */
export function toggleLineComments(value: string, start: number, end: number) {
  const from = value.lastIndexOf('\n', start - 1) + 1
  const last = end > start && value[end - 1] === '\n' ? end - 1 : end
  const lineEnd = value.indexOf('\n', last)
  const to = lineEnd === -1 ? value.length : lineEnd
  const lines = value.slice(from, to).split('\n')
  const code = lines.filter(line => line.trim().length > 0)
  if (code.length === 0) return undefined
  const uncomment = code.every(line => /^\s*--/.test(line))
  const indent = Math.min(
    ...code.map(line => line.length - line.trimStart().length),
  )
  const toggled = lines.map(line => {
    if (line.trim().length === 0) return line
    return uncomment
      ? line.replace(/^(\s*)-- ?/, '$1')
      : `${line.slice(0, indent)}-- ${line.slice(indent)}`
  })
  return { from, to, lines, toggled }
}

/**
 * Toggles the comments of the lines of the selection of `textarea`, see
 * `toggleLineComments`, and can be undone with Ctrl+Z. The selection stays on the lines,
 * and a caret keeps its place in the text. Returns whether anything changed.
 */
export function toggleComment(textarea: HTMLTextAreaElement) {
  const { value, selectionStart: start, selectionEnd: end } = textarea
  const edit = toggleLineComments(value, start, end)
  if (!edit) return false
  const { from, to, lines, toggled } = edit
  textarea.setSelectionRange(from, to)
  insertText(textarea, toggled.join('\n'))
  if (start !== end) {
    textarea.setSelectionRange(from, from + toggled.join('\n').length)
    return true
  }
  // a caret is in one line: it moves with the text after the marker
  const [before, after] = [lines[0], toggled[0]]
  let marker = 0
  while (marker < before.length && before[marker] === after[marker]) marker++
  const column = start - from
  const moved =
    column <= marker
      ? column
      : Math.max(marker, column + after.length - before.length)
  textarea.setSelectionRange(from + moved, from + moved)
  return true
}

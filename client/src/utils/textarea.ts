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

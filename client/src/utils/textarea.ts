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

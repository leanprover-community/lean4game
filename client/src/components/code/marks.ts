export type MarkSeverity = 'error' | 'warning' | 'information' | 'solved'

/** A message of the check about a part of a line of the text */
export interface LineRange {
  severity: 'error' | 'warning' | 'information'
  /** the column where the message starts */
  from: number
  /** the column where it ends, missing for the end of the line */
  to?: number
  message: string
}

/** What the check says about a line of the text, shown in the gutter and the text */
export interface LineMark {
  /** the most severe of the line's messages, or that its step solves a goal */
  severity: MarkSeverity
  /** the parts of the line which the messages apply to, underlined and shown on hover */
  ranges?: LineRange[]
}

const rank = { information: 0, warning: 1, error: 2 } as const

/** A message and the columns of its line which are underlined, from `from` up to `to` */
export interface Underline {
  severity: LineRange['severity']
  from: number
  to: number
  message: string
}

/**
 * The part of the line `text` that each range underlines: not its indentation or trailing
 * spaces, and at least one character, even if the range is empty or at the line's end.
 */
export function underlines(text: string, ranges: LineRange[] = []) {
  const end = text.trimEnd().length
  const indent = text.length - text.trimStart().length
  if (end <= indent) return []
  return ranges.map<Underline>(r => {
    const from = Math.max(indent, Math.min(r.from, end - 1))
    const to = Math.min(end, Math.max(r.to ?? end, from + 1))
    return { severity: r.severity, from, to, message: r.message }
  })
}

/** The severity of each character of the line `text`: the most severe underline over it */
export function severityByColumn(text: string, underlined: Underline[]) {
  const out = Array.from<LineRange['severity'] | undefined>({
    length: text.length,
  })
  for (const u of underlined)
    for (let c = u.from; c < u.to; c++) {
      const old = out[c]
      if (!old || rank[u.severity] > rank[old]) out[c] = u.severity
    }
  return out
}

/** The messages underlined at the column `column` of the line `text`, most severe first */
export function messagesAt(
  text: string,
  ranges: LineRange[] | undefined,
  column: number,
) {
  return underlines(text, ranges)
    .filter(u => u.from <= column && column < u.to)
    .toSorted((a, b) => rank[b.severity] - rank[a.severity])
    .map(u => ({ severity: u.severity, message: u.message }))
    .filter((m, i, all) => all.findIndex(o => o.message === m.message) === i)
}

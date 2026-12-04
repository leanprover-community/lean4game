import type { ApiProofStep } from '../../api'
import type { LineMark, LineRange } from '../../components/code/CodeArea'
import { solvesGoal } from '../../state/proof-atoms'

/**
 * The lines of the proof which Lean numbers, as indices of the lines of `text`: Lean gets
 * the proof without empty lines, see `proofOfCode`
 */
export function proofLines(text: string) {
  return text
    .split('\n')
    .flatMap((line, i) => (line.trim().length > 0 ? [i] : []))
}

/** The first proof line of each step's tactic, the initial state has none */
export function stepStarts(steps: ApiProofStep[]) {
  const starts: (number | undefined)[] = []
  let next = 0
  for (const step of steps) {
    if (step.tactic.length === 0) {
      starts.push(undefined)
      continue
    }
    starts.push(next)
    next += step.tactic.split('\n').length
  }
  return starts
}

/**
 * The index of the step at the 0-based line `textLine` of `text`: the step whose tactic
 * is on the line, or on the last line with a tactic above, else the initial state, e.g.
 * for `-1`
 */
export function stepAtLine(
  steps: ApiProofStep[],
  text: string,
  textLine: number,
) {
  // the proof line at or above the text line
  const proofLine = proofLines(text).filter(i => i <= textLine).length - 1
  let index = 0
  stepStarts(steps).forEach((start, i) => {
    if (start !== undefined && start <= proofLine) index = i
  })
  return index
}

/**
 * The hypothesis `name` as it is for the tactic on the 0-based line `textLine` of `text`:
 * in the goals before its step, or else after it, where a tactic like `intro` has put it.
 * For a name like `h.1` it is the one of `h`. `undefined` if there is no such hypothesis.
 */
export function hypothesisAt(
  steps: ApiProofStep[],
  text: string,
  textLine: number,
  name: string,
) {
  const hypothesis = name.split('.')[0]
  const index = stepAtLine(steps, text, textLine)
  // there is no step before the initial state
  const candidates: (ApiProofStep | undefined)[] = [
    steps[index - 1],
    steps[index],
  ]
  for (const step of candidates) {
    for (const goal of step?.goals ?? []) {
      const found = goal.hyps.find(h => h.names.includes(hypothesis))
      if (found)
        return { name: hypothesis, type: found.type, value: found.value }
    }
  }
  return undefined
}

/** The number of spaces at the start of `line` */
function indentOf(line: string) {
  return line.length - line.trimStart().length
}

/** The indentation the server gives each tactic in the document it checks, see `proofCheck.ts` */
const TACTIC_INDENT = 2

const markRank: Record<LineMark['severity'], number> = {
  information: 0,
  solved: 1,
  warning: 2,
  error: 3,
}

const severityOf: Record<number, LineRange['severity']> = {
  1: 'error',
  2: 'warning',
}

/**
 * What the check of `steps` says about each line of `text`, by 0-based line: the most
 * severe of its messages, with the parts of the line they apply to, or that its step
 * solves a goal
 */
export function lineMarks(steps: ApiProofStep[], text: string) {
  const textLines = text.split('\n')
  const lines = proofLines(text)
  // `proofOfCode` removes the indentation of the first line from all lines
  const base = lines.length > 0 ? indentOf(textLines[lines[0]]) : 0
  const marks = new Map<number, LineMark>()
  const put = (textLine: number | undefined, mark: LineMark) => {
    if (textLine === undefined) return
    const old = marks.get(textLine)
    marks.set(textLine, {
      severity:
        !old || markRank[mark.severity] > markRank[old.severity]
          ? mark.severity
          : old.severity,
      ranges: [...(old?.ranges ?? []), ...(mark.ranges ?? [])],
    })
  }
  /**
   * The column in the text of a column in the check: the server indents the tactics, and
   * `proofOfCode` removed the indentation of the first line from them.
   */
  const column = (textLine: number, character: number) =>
    Math.max(
      0,
      character - TACTIC_INDENT + Math.min(indentOf(textLines[textLine]), base),
    )
  const starts = stepStarts(steps)
  steps.forEach((step, i) => {
    for (const d of step.diagnostics) {
      if (d.message.trim().length === 0) continue
      const first = d.line
      const textLine = lines[first] as number | undefined
      if (textLine === undefined) continue
      const severity = severityOf[d.severity] ?? 'information'
      // messages of games with an older GameServer have no end: they go to the line's end
      const last = Math.min(
        Math.max(d.endLine ?? first, first),
        lines.length - 1,
      )
      for (let k = first; k <= last; k++) {
        const lineAt = lines[k]
        const from = k === first ? column(lineAt, d.character) : 0
        const to =
          d.endLine === undefined
            ? undefined
            : k === last && k === d.endLine
              ? column(lineAt, d.endCharacter ?? 0)
              : textLines[lineAt].length
        put(lineAt, {
          severity,
          ranges: [{ severity, from, to, message: d.message }],
        })
      }
    }
    const start = starts[i]
    if (start !== undefined && solvesGoal(steps, i))
      put(lines[start], { severity: 'solved' })
  })
  return marks
}

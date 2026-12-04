import type { ApiProofStep } from '../../api'
import type { LineMark } from '../../components/code/CodeArea'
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

const severityOf: Record<number, LineMark['severity']> = {
  1: 'error',
  2: 'warning',
}

/**
 * What the check of `steps` says about each line of `text`, by 0-based line: the most
 * severe of its messages, from their column, or that its step solves a goal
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
    if (!old || markRank[mark.severity] > markRank[old.severity])
      marks.set(textLine, mark)
  }
  const starts = stepStarts(steps)
  steps.forEach((step, i) => {
    for (const d of step.diagnostics) {
      if (d.message.trim().length === 0) continue
      const textLine = lines[d.line] as number | undefined
      if (textLine === undefined) continue
      put(textLine, {
        severity: severityOf[d.severity] ?? 'information',
        // the server indents the tactics, and `proofOfCode` removed the indentation of
        // the first line from them
        from: Math.max(
          0,
          d.character -
            TACTIC_INDENT +
            Math.min(indentOf(textLines[textLine]), base),
        ),
      })
    }
    const start = starts[i]
    if (start !== undefined && solvesGoal(steps, i))
      put(lines[start], { severity: 'solved' })
  })
  return marks
}

import { atom } from 'jotai'

import type { ApiGoal, ApiProofCheckResult, ApiProofStep } from '../../api'
import { hasError, proofResultAtom } from '../../state/proof-atoms'
import type { GoalInfo, PaperProofStep, PaperProofSteps } from './types'

export const paperProofAtom = atom(get => {
  const proof = get(proofResultAtom)
  return toPaperProof(proof)
})

function toPaperProof(proof?: ApiProofCheckResult): PaperProofSteps {
  if (!proof) return []
  // return proof.paperproof!
  return { steps: toPaperProofSteps(proof.steps) }
}

function toPaperProofSteps(steps: ApiProofStep[]): PaperProofStep[] {
  const last = steps.at(-1)
  const lastHasError = steps.length > 1 && hasError(last)

  const result: PaperProofStep[] = steps.slice(1).flatMap((step, i) => {
    const prev = steps[i]
    const activeGoal = prev.goals[0]
    const prevGoals = new Set(prev.goals.map(it => it.mvarId))

    // an erroring last step without goals would be displayed as a success
    if (lastHasError && step === last && step.goals.length === 0) return []

    if (step.goals.some(g => g.mvarId === activeGoal.mvarId)) return []

    return [
      {
        tacticString: step.tactic,
        goalBefore: toGoalInfo(activeGoal), // tactic always only acts on first goal
        goalsAfter: step.goals
          .filter(goal => !prevGoals.has(goal.mvarId))
          .map(goal => toGoalInfo(goal)), // drop untouched goals
        tacticDependsOn: findTacticDependsOn(step.tactic, activeGoal),
        spawnedGoals: [], // a spawned goal would be e.g. the goal inside `have : _ := by rfl`. We don't really support this, so we don't have to collect them
        position: {
          start: { line: i, character: 0 },
          stop: { line: i + step.tactic.split('\n').length, character: 0 },
        },
        theorems: [],
      } satisfies PaperProofStep,
    ]
  })

  // close every goal which is still open at the end with a `sorry`.
  // If the erroring last step has no goals, its step was dropped, so we use the goals before it.
  const openGoals =
    lastHasError && last!.goals.length === 0
      ? steps.at(-2)!.goals
      : (last?.goals ?? [])
  openGoals.forEach((goal, k) =>
    result.push(sorryStep(goal, steps.length - 1 + k)),
  )
  return result
}

/** An artificial `sorry` step */
function sorryStep(goal: ApiGoal, line: number): PaperProofStep {
  return {
    tacticString: 'sorry',
    goalBefore: toGoalInfo(goal),
    goalsAfter: [],
    tacticDependsOn: [],
    spawnedGoals: [],
    position: {
      start: { line, character: 0 },
      stop: { line: line + 1, character: 0 },
    },
    theorems: [],
  }
}

/**
 * Find all hypothesis the tactic is using.
 *
 * This is an innaccurate, text-based approximation, since we don't do this on the Lean side.
 */
function findTacticDependsOn(tactic: string, goal?: ApiGoal): string[] {
  const tokens = new Set<string>()
  for (const tok of tactic.match(/[\p{L}\p{N}_'!?.]+/gu) ?? []) {
    tokens.add(tok)
    tokens.add(tok.split('.')[0])
  }

  if (!goal) return [] // previous step had no goals
  const ids = goal.hyps.flatMap(hyp =>
    hyp.names.flatMap((name, i) => (tokens.has(name) ? [hyp.fvarIds[i]] : [])),
  )
  return [...new Set(ids)]
}

function toGoalInfo(goal: ApiGoal): GoalInfo {
  return {
    username: goal.userName ?? '[anonymous]',
    type: goal.type,
    hyps: goal.hyps.flatMap(it =>
      it.names.map((name, i) => ({
        username: name,
        type: it.type,
        value: it.value,
        id: it.fvarIds[i],
        isProof: it.isAssumption ? 'proof' : 'data', // we omit `type` for simplicity
      })),
    ),
    id: goal.mvarId,
  }
}

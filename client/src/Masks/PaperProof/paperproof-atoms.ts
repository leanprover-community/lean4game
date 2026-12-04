import { atom } from 'jotai'

import type { ApiGoal, ApiProofCheckResult, ApiProofStep } from '../../api'
import { proofResultAtom } from '../../state/proof-atoms'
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
  return steps.slice(1).map((step, i) => {
    const prev = steps[i]
    return {
      tacticString: step.tactic,
      goalBefore: toGoalInfo(prev.goals[0]), // TODO
      goalsAfter: step.goals.map(goal => toGoalInfo(goal)), // TODO
      tacticDependsOn: [step.tactic], // TODO
      spawnedGoals: [], // TODO
      position: {
        start: { line: i, character: 0 }, // TODO
        stop: { line: i + step.tactic.split('\n').length, character: 0 }, // TODO
      },
      theorems: [],
    } satisfies PaperProofStep
  })
}

function toGoalInfo(goal: ApiGoal): GoalInfo {
  return {
    username: goal.userName ?? '???', // TODO
    type: goal.type,
    hyps: goal.hyps.flatMap(it => (it.names.map((name, i) => ({
      username: name,
      type: it.type,
      value: it.value,
      id: it.fvarIds[i],
      isProof: it.isAssumption ? 'proof' : 'data', // TODO
    })))),
    id: goal.mvarId,
  }
}

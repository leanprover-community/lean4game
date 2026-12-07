export type PaperProofSteps =
  | Array<PaperProofStep>
  | { steps: Array<PaperProofStep> }

export type PaperProofStep = {
  tacticString: string
  goalBefore: GoalInfo
  goalsAfter: Array<GoalInfo>
  tacticDependsOn: Array<string>
  spawnedGoals: Array<GoalInfo>
  position: ProofStepPosition
  theorems: Array<TheoremSignature>
}

export type GoalInfo = {
  username: string
  type: string
  hyps: Array<Hypothesis>
  id: string
}

type ProofStepPosition = {
  start: Position
  stop: Position
}

type Position = {
  line: number
  character: number
}

type TheoremSignature = {
  name: string
  instanceArgs: Array<ArgumentInfo>
  implicitArgs: Array<ArgumentInfo>
  explicitArgs: Array<ArgumentInfo>
  type: string
  declarationType: string
  body: string | undefined
}

type ArgumentInfo = {
  name: string
  type: string
}

type Hypothesis = {
  username: string
  type: string
  value: string | undefined
  id: string
  isProof: 'universe' | 'proof' | 'data'
}

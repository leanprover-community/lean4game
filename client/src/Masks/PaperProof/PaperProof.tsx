import { useAtomValue } from 'jotai'
import { Paperproof } from 'paperproof/react'

import { InlineNextButton } from '../../Chat/Chat'
import { Toast } from '../../components/Toast'
import { mobileAtom } from '../../state/preferences-atoms'
import { proofResultEffect } from '../Typewriter/typewriter-atoms'
import { typewriterToastAtom } from '../Typewriter/typewriter-insert-atoms'
import { paperProofAtom } from './paperproof-atoms'
import { PaperProofInput } from './PaperProofInput'

/**
 * A mask featuring https://paperproof.xyz
 */
export function PaperProof() {
  const proof = useAtomValue(paperProofAtom)
  const mobile = useAtomValue(mobileAtom)
  console.debug(proof)
  const steps = Array.isArray(proof) ? proof : proof.steps
  const position = steps.at(-1)?.position.start

  // clears the input line after a successful command, see `Typewriter`
  useAtomValue(proofResultEffect)

  return (
    <div className="relative flex-col h-full">
      <Toast messageAtom={typewriterToastAtom} />
      <div className="relative min-h-0 flex-1">
        {/* <WorldImage className="object-center opacity-50" /> */}
        <Paperproof
          proof={proof}
          theme="cyan"
          darkBars={true}
          fit="scale"
          position={position}
          className="relative h-full overflow-y-auto"
        />
      </div>
      <PaperProofInput />
      {mobile && <InlineNextButton />}
    </div>
  )
}

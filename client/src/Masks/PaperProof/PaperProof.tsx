import { useAtomValue } from 'jotai'
import { Paperproof } from 'paperproof/react'

import { WorldImage } from '../../components/WorldImage'
import { paperProofAtom } from './paperproof-atoms'

/**
 * A mask featuring https://paperproof.xyz
 */
export function PaperProof() {
  const proof = useAtomValue(paperProofAtom)
  console.debug(proof)
  return (
    <div className="relative h-full">
      <WorldImage className="object-center opacity-50" />
      <Paperproof proof={proof} />
    </div>
  )
}

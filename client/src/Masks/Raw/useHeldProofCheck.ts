import { useStore } from 'jotai'
import { useCallback, useEffect, useRef } from 'react'

import {
  gameIdAtom,
  levelIdAtom,
  worldIdAtom,
} from '../../state/location-atoms'
import { heldProofAtom, proofAtom } from '../../state/proof-atoms'

/** How long typing has to pause before the proof is checked */
export const CHECK_DELAY_MS = 400

/**
 * Lets the raw mask save the proof on every keystroke, but have it checked only once the
 * player pauses typing for `CHECK_DELAY_MS`, see `heldProofAtom`. `hold` is called before
 * changing the proof, `release` checks it right away, e.g. when leaving the text field.
 */
export function useHeldProofCheck() {
  const store = useStore()
  const timer = useRef<ReturnType<typeof setTimeout>>(undefined)

  const release = useCallback(() => {
    clearTimeout(timer.current)
    timer.current = undefined
    if (store.get(heldProofAtom)) store.set(heldProofAtom, null)
  }, [store])

  // never leave the check held, e.g. when switching to the typewriter
  useEffect(() => release, [release])

  const hold = useCallback(() => {
    const here = {
      gameId: store.get(gameIdAtom),
      world: store.get(worldIdAtom),
      level: store.get(levelIdAtom),
    }
    const held = store.get(heldProofAtom)
    // keep the proof from before typing started, which was already checked
    if (
      !held ||
      held.gameId !== here.gameId ||
      held.world !== here.world ||
      held.level !== here.level
    ) {
      store.set(heldProofAtom, { ...here, proof: store.get(proofAtom) })
    }
    clearTimeout(timer.current)
    timer.current = setTimeout(release, CHECK_DELAY_MS)
  }, [store, release])

  return { hold, release }
}

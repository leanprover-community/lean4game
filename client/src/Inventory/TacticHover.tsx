import { useAtomValue } from 'jotai'

import { Markdown } from '../components/Markdown'
import { gameIdAtom } from '../state/location-atoms'
import { gameInfoAtom } from '../state/query-atoms'
import { useGameTranslation } from '../utils/translation'
import { docAtomFamily, InventoryTab } from './inventory-atoms'

/**
 * The documentation of a tactic, shown when hovering it in the proof. Shows nothing for
 * names which are not a tactic of the game, e.g. identifiers which only look like one.
 */
export function TacticHover({ name }: { name: string }) {
  const gameId = useAtomValue(gameIdAtom)
  const { data: gameInfo } = useAtomValue(gameInfoAtom)
  const { t: gameT } = useGameTranslation(
    gameId ?? '',
    gameInfo?.settings?.allowEmptyTranslations,
  )
  const { data: doc } = useAtomValue(docAtomFamily([InventoryTab.tactic, name]))
  if (!doc) return null
  return (
    <div className="font-sans text-sm whitespace-normal">
      <div className="mb-1 font-bold text-(--text-h)">
        <code>{doc.displayName}</code>
      </div>
      <Markdown game={gameId?.replace(/^g\//, '')}>
        {gameT(doc.content)}
      </Markdown>
    </div>
  )
}

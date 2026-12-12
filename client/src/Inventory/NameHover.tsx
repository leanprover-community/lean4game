import { useAtomValue } from 'jotai'

import { Markdown } from '../components/Markdown'
import { gameIdAtom } from '../state/location-atoms'
import { gameInfoAtom, levelInfoAtom } from '../state/query-atoms'
import { useGameTranslation } from '../utils/translation'
import { docAtomFamily, InventoryTab } from './inventory-atoms'

/**
 * The documentation of a name in the proof, shown when hovering it: of a tactic, or of a
 * theorem or definition of the level's inventory. Shows nothing for other names, e.g.
 * hypotheses, or identifiers which only look like a tactic.
 */
export function NameHover({
  name,
  kind,
}: {
  name: string
  kind: 'tactic' | 'name'
}) {
  const level = useAtomValue(levelInfoAtom).data
  if (kind === 'tactic') return <Doc tab={InventoryTab.tactic} name={name} />
  const tab = level?.theorems.some(t => t.name === name)
    ? InventoryTab.theorem
    : level?.definitions.some(t => t.name === name)
      ? InventoryTab.definition
      : undefined
  return tab && <Doc tab={tab} name={name} />
}

function Doc({ tab, name }: { tab: InventoryTab; name: string }) {
  const gameId = useAtomValue(gameIdAtom)
  const { data: gameInfo } = useAtomValue(gameInfoAtom)
  const { t: gameT } = useGameTranslation(
    gameId ?? '',
    gameInfo?.settings?.allowEmptyTranslations,
  )
  const { data: doc } = useAtomValue(docAtomFamily([tab, name]))
  if (!doc) return null
  return (
    <div className="font-sans text-sm whitespace-normal">
      <div className="mb-1 font-bold text-(--text-h)">
        <code>{doc.displayName}</code>
      </div>
      {doc.statement && (
        <p className="mb-1">
          <code className="text-xs">{doc.statement}</code>
        </p>
      )}
      <Markdown game={gameId?.replace(/^g\//, '')}>
        {gameT(doc.content)}
      </Markdown>
    </div>
  )
}

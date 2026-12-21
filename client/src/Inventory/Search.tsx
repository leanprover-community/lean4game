import { faMagnifyingGlass, faXmark } from '@fortawesome/free-solid-svg-icons'
import { FontAwesomeIcon } from '@fortawesome/react-fontawesome'
import { useAtom, useAtomValue } from 'jotai'
import { useTranslation } from 'react-i18next'
import { twMerge } from 'tailwind-merge'

import { focusBordersAtom } from '../state/preferences-atoms'
import { difficultyAtom } from '../state/progress-atoms'
import {
  InventoryTab,
  inventorySearchAtom,
  inventorySearchResultsAtom,
  inventoryTabRecentTilesAtom,
} from './inventory-atoms'
import { InventoryItem, sortTiles, TileGrid, tabTitles } from './InventoryItem'

/** A search field for the inventory, Escape clears it */
export function SearchBox() {
  const { t } = useTranslation()
  const [search, setSearch] = useAtom(inventorySearchAtom)
  const focusBorders = useAtomValue(focusBordersAtom)
  return (
    <div className="relative flex shrink-0 items-center border-b border-(--border)">
      <FontAwesomeIcon
        icon={faMagnifyingGlass}
        className="pointer-events-none absolute left-3 text-sm text-(--text)"
      />
      <input
        type="text"
        value={search}
        aria-label={t('inventory.search')}
        autoComplete="off"
        spellCheck={false}
        className={twMerge(
          'min-w-0 flex-1 bg-primary/8 py-1.5 pr-8 pl-8 text-(--text-h)',
          focusBorders
            ? // the focus ring inside, the panel would cut it off around the input
              'focus-visible:-outline-offset-3 focus-visible:shadow-[inset_0_0_0_4px_white]'
            : 'outline-none focus-visible:shadow-none',
        )}
        onChange={e => setSearch(e.target.value)}
        onKeyDown={e => {
          if (e.key === 'Escape') setSearch('')
        }}
      />
      {search && (
        <button
          type="button"
          className="absolute right-1 flex size-6 cursor-pointer items-center justify-center rounded hover:bg-primary/15"
          title={t('inventory.clearSearch')}
          aria-label={t('inventory.clearSearch')}
          onClick={() => setSearch('')}
        >
          <FontAwesomeIcon icon={faXmark} />
        </button>
      )}
    </div>
  )
}

/** A list of all search results, sorted by type */
export function SearchResults() {
  const { t } = useTranslation()
  const results = useAtomValue(inventorySearchResultsAtom)
  const recentTiles = useAtomValue(inventoryTabRecentTilesAtom)
  const difficulty = useAtomValue(difficultyAtom)
  if (!results) return null
  const tabs = Object.values(InventoryTab).filter(
    tab => results[tab].length > 0,
  )
  return (
    <div className="min-h-0 flex-1 overflow-y-auto" data-search-results>
      {tabs.length === 0 && (
        <p className="p-3 text-(--text)">{t('inventory.noResults')}</p>
      )}
      {tabs.map(tab => (
        <section key={tab}>
          <h2 className="border-b border-(--border) bg-(--section-bg) px-3 py-0.5 text-sm font-bold text-(--text)">
            {t(tabTitles[tab])} ({results[tab].length})
          </h2>
          <TileGrid tab={tab}>
            {sortTiles(results[tab], tab).map(tile => (
              <InventoryItem
                key={`${tile.category}-${tile.name}`}
                tab={tab}
                tile={tile}
                recent={recentTiles[tab].some(it => it.name === tile.name)}
                enableAll={difficulty === 0}
              />
            ))}
          </TileGrid>
        </section>
      ))}
    </div>
  )
}

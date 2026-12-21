import { useAtom, useAtomValue } from 'jotai'
import { useTranslation } from 'react-i18next'
import { twMerge } from 'tailwind-merge'

import { difficultyAtom } from '../state/progress-atoms'
import { Documentation } from './Documentation'
import {
  currentInventoryTilesAtom,
  inventoryCurrentTabNewTilesAtom,
  inventoryCurrentTabRecentTilesAtom,
  inventorySearchResultsAtom,
  inventorySubtabAtom,
  inventorySubtabOptionsAtom,
  InventoryTab,
  inventoryTabAtom,
  inventoryTabNewTilesAtom,
  inventoryTabRecentTilesAtom,
  insertableSymbolsAtom,
  selectedDocTileAtom,
  symbolsTabOpenAtom,
} from './inventory-atoms'
import { InventoryItem, sortTiles, TileGrid, tabTitles } from './InventoryItem'
import { SearchBox, SearchResults } from './Search'
import { SymbolList } from './SymbolList'

/**
 * The inventory with the tactics, theorems and definitions: of the current level, or of
 * the whole game outside of levels. Clicking an item opens its documentation on top.
 */
export function Inventory() {
  const doc = useAtomValue(selectedDocTileAtom)
  const symbols = useAtomValue(insertableSymbolsAtom)
  const symbolsOpen = useAtomValue(symbolsTabOpenAtom) && symbols.length > 0
  const searching = useAtomValue(inventorySearchResultsAtom) !== undefined
  return (
    <div className="relative flex-col h-full text-left">
      <SearchBox />
      {searching ? (
        <SearchResults />
      ) : (
        <>
          <TabBar />
          {symbolsOpen ? (
            <SymbolList symbols={symbols} />
          ) : (
            <>
              <SubtabBar />
              <InventoryList />
            </>
          )}
        </>
      )}
      {doc && <Documentation tile={doc} />}
    </div>
  )
}

/**
 * A tab, marked yellow if it contains new items, and violet if it contains the theorem
 * of the previous level
 */
function Tab({
  active,
  hasNew,
  hasRecent,
  onClick,
  className,
  children,
}: {
  active: boolean
  hasNew: boolean
  hasRecent: boolean
  onClick: () => void
  className?: string
  children: string
}) {
  return (
    <button
      type="button"
      className={twMerge(
        'cursor-pointer border-b-4 border-transparent px-4 py-0.5 text-(--text)',
        'hover:text-(--text-h)',
        hasNew &&
          'border-amber-100 bg-linear-to-b from-transparent to-amber-100 dark:border-amber-950 dark:to-amber-950',
        hasRecent &&
          'border-fuchsia-200 bg-linear-to-b from-transparent to-fuchsia-200 dark:border-fuchsia-950 dark:to-fuchsia-950',
        active && 'border-primary text-(--text-h)',
        className,
      )}
      onClick={onClick}
    >
      {children}
    </button>
  )
}

/**
 * Choose between theorems, tactics and definitions, and the symbols if the game has
 * any
 */
function TabBar() {
  const { t } = useTranslation()
  const [tab, setTab] = useAtom(inventoryTabAtom)
  const [symbolsOpen, setSymbolsOpen] = useAtom(symbolsTabOpenAtom)
  const hasSymbols = useAtomValue(insertableSymbolsAtom).length > 0
  const newTiles = useAtomValue(inventoryTabNewTilesAtom)
  const recentTiles = useAtomValue(inventoryTabRecentTilesAtom)
  const showSymbols = hasSymbols && symbolsOpen
  return (
    <div
      className={twMerge(
        // `px-1` leaves room for the focus ring, see `SubtabBar`
        'flex shrink-0 flex-wrap border-b border-(--border) px-1 font-bold',
        hasSymbols && 'text-sm',
      )}
    >
      {Object.values(InventoryTab).map(type => (
        <Tab
          key={type}
          active={!showSymbols && tab === type}
          hasNew={newTiles[type].length > 0}
          hasRecent={recentTiles[type].length > 0}
          onClick={() => {
            setTab(type)
            setSymbolsOpen(false)
          }}
          className="flex-1 px-1 text-center"
        >
          {t(tabTitles[type])}
        </Tab>
      ))}
      {hasSymbols && (
        <Tab
          active={showSymbols}
          hasNew={false}
          hasRecent={false}
          onClick={() => setSymbolsOpen(true)}
          className="flex-1 px-1 text-center"
        >
          {t('inventory.symbols')}
        </Tab>
      )}
    </div>
  )
}

/** The categories of the current tab, if there are several */
function SubtabBar() {
  const [subtab, setSubtab] = useAtom(inventorySubtabAtom)
  const options = useAtomValue(inventorySubtabOptionsAtom)
  const newTiles = useAtomValue(inventoryCurrentTabNewTilesAtom)
  const recentTiles = useAtomValue(inventoryCurrentTabRecentTilesAtom)
  if (options.length < 2) return null
  return (
    // `px-1` leaves room for the focus ring, the panel would cut it off
    <div className="flex shrink-0 flex-wrap border-b border-(--border) px-1">
      {options.map(category => (
        <Tab
          key={category}
          active={category === subtab}
          hasNew={newTiles.some(it => it.category === category)}
          hasRecent={recentTiles.some(it => it.category === category)}
          onClick={() => setSubtab(category)}
        >
          {category}
        </Tab>
      ))}
    </div>
  )
}

/** The items of the current (sub)tab, in as many columns as fit the panel */
function InventoryList() {
  const tab = useAtomValue(inventoryTabAtom)
  const tiles = useAtomValue(currentInventoryTilesAtom)
  const recentTiles = useAtomValue(inventoryCurrentTabRecentTilesAtom)
  const difficulty = useAtomValue(difficultyAtom)
  return (
    <TileGrid tab={tab} className="min-h-0 flex-1 overflow-y-auto">
      {sortTiles(tiles, tab).map(tile => (
        <InventoryItem
          key={`${tile.category}-${tile.name}`}
          tab={tab}
          tile={tile}
          recent={recentTiles.some(it => it.name === tile.name)}
          // on the easiest difficulty, everything can be used
          enableAll={difficulty === 0}
        />
      ))}
    </TileGrid>
  )
}

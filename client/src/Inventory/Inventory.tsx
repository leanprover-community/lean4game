import {
  faBan,
  faLock,
  faMagnifyingGlass,
  faReply,
  faXmark,
} from '@fortawesome/free-solid-svg-icons'
import { FontAwesomeIcon } from '@fortawesome/react-fontawesome'
import { useAtom, useAtomValue, useSetAtom } from 'jotai'
import { useTranslation } from 'react-i18next'
import { twMerge } from 'tailwind-merge'

import type { ApiInventoryTile } from '../api'
import { insertAtom } from '../Masks/mask-atoms'
import { levelIdAtom } from '../state/location-atoms'
import { difficultyAtom } from '../state/progress-atoms'
import { Documentation } from './Documentation'
import {
  currentInventoryTilesAtom,
  inventoryCurrentTabNewTilesAtom,
  inventoryCurrentTabRecentTilesAtom,
  inventorySearchAtom,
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
import { SymbolList } from './SymbolList'

const tabTitles = {
  [InventoryTab.theorem]: 'inventory.theorems',
  [InventoryTab.tactic]: 'inventory.tactics',
  [InventoryTab.definition]: 'inventory.definitions',
} as const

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

/** Filters the items of all tabs by keywords, Escape clears it */
function SearchBox() {
  const { t } = useTranslation()
  const [query, setQuery] = useAtom(inventorySearchAtom)
  return (
    <div className="relative flex shrink-0 items-center border-b border-(--border)">
      <FontAwesomeIcon
        icon={faMagnifyingGlass}
        className="pointer-events-none absolute left-3 text-sm text-(--text)"
      />
      <input
        type="text"
        value={query}
        placeholder={t('inventory.search')}
        aria-label={t('inventory.search')}
        autoComplete="off"
        spellCheck={false}
        className={twMerge(
          'min-w-0 flex-1 bg-transparent py-1.5 pr-8 pl-8 text-(--text-h) outline-none',
          'placeholder:text-(--text) focus:bg-primary/8',
        )}
        onChange={e => setQuery(e.target.value)}
        onKeyDown={e => {
          if (e.key === 'Escape') setQuery('')
        }}
      />
      {query && (
        <button
          type="button"
          className="absolute right-1 flex size-6 cursor-pointer items-center justify-center rounded hover:bg-primary/15"
          title={t('inventory.clearSearch')}
          aria-label={t('inventory.clearSearch')}
          onClick={() => setQuery('')}
        >
          <FontAwesomeIcon icon={faXmark} />
        </button>
      )}
    </div>
  )
}

/** The items of all tabs which match the search, under the name of their tab */
function SearchResults() {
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

/** The items in as many columns as fit the panel */
function TileGrid({
  tab,
  className,
  children,
}: {
  tab: InventoryTab
  className?: string
  children: React.ReactNode
}) {
  return (
    <div
      className={twMerge(
        'grid content-start',
        tab === InventoryTab.theorem
          ? 'grid-cols-[repeat(auto-fill,minmax(14rem,1fr))]'
          : 'grid-cols-[repeat(auto-fill,minmax(9rem,1fr))]',
        className,
      )}
    >
      {children}
    </div>
  )
}

/** The items by availability, then alphabetically: theorems are `available > disabled > locked` */
function sortTiles(tiles: ApiInventoryTile[], tab: InventoryTab) {
  const isTheorem = tab === InventoryTab.theorem
  return tiles.toSorted(
    (x, y) =>
      (isTheorem && (+x.locked - +y.locked || +x.disabled - +y.disabled)) ||
      x.displayName.localeCompare(y.displayName),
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
        'flex shrink-0 flex-wrap border-b border-(--border) font-bold',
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
    <div className="flex shrink-0 flex-wrap border-b border-(--border)">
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

/**
 * An item: grey if locked, red if not available in this level, yellow if new in this
 * level, and violet if it is the theorem of the previous level
 */
function InventoryItem({
  tab,
  tile,
  recent,
  enableAll,
}: {
  /** the tab of the item, which is not the current one in the results of a search */
  tab: InventoryTab
  tile: ApiInventoryTile
  recent: boolean
  enableAll: boolean
}) {
  const { t } = useTranslation()
  const setDoc = useSetAtom(selectedDocTileAtom)
  const setTab = useSetAtom(inventoryTabAtom)
  const insert = useSetAtom(insertAtom)
  const isTactic = tab === InventoryTab.tactic
  const levelId = useAtomValue(levelIdAtom)
  const locked = !enableAll && tile.locked
  const insertable =
    (levelId ?? 0) > 0 && (enableAll || !(tile.locked || tile.disabled))
  // the `altTitle` of theorems has the form `Namespace.name (x y : Nat) : some type`
  const title = locked
    ? t('inventory.notUnlocked')
    : tile.disabled
      ? t('inventory.notAvailable')
      : tile.altTitle.substring(tile.altTitle.indexOf(' ') + 1)
  return (
    <div
      className={twMerge(
        'flex items-center border-b border-(--border) text-(--text-h)',
        tile.new && 'bg-amber-100 dark:bg-amber-950',
        recent && 'bg-fuchsia-200 dark:bg-fuchsia-950',
        tile.disabled && 'text-red-600 dark:text-red-400',
        locked && 'text-gray-300 dark:text-gray-600',
      )}
    >
      <button
        type="button"
        className={twMerge(
          'min-w-0 flex-1 cursor-pointer py-0.5 pl-6 text-left wrap-break-word',
          'hover:underline',
        )}
        title={title}
        onClick={() => {
          // the documentation is that of the item of the current tab
          setTab(tab)
          setDoc(tile)
        }}
      >
        {locked && <FontAwesomeIcon icon={faLock} className="mr-1" />}
        {!locked && tile.disabled && (
          <FontAwesomeIcon icon={faBan} className="mr-1" />
        )}
        {tile.displayName}
      </button>
      {insertable && (
        <button
          type="button"
          // like the names of the hypotheses in the goal
          className={twMerge(
            'mr-1 flex h-6 min-w-6 shrink-0 cursor-pointer items-center justify-center',
            'rounded border border-(--text) text-xs text-gray-400 hover:text-primary',
          )}
          title={t('inventory.insert', { name: tile.displayName })}
          aria-label={t('inventory.insert', { name: tile.displayName })}
          onClick={() =>
            insert(
              isTactic
                ? // games built before templates existed have none
                  { kind: 'tactic', template: tile.insert ?? `${tile.name} $+` }
                : // by default the full name, e.g. `Nat.add_comm`, the display name
                  // might not be Lean
                  { kind: 'name', name: tile.insert ?? tile.name },
            )
          }
        >
          <FontAwesomeIcon icon={faReply} />
        </button>
      )}
    </div>
  )
}

import { faBan, faLock, faQuestion } from '@fortawesome/free-solid-svg-icons'
import { FontAwesomeIcon } from '@fortawesome/react-fontawesome'
import { useAtomValue, useSetAtom } from 'jotai'
import type { ReactNode } from 'react'
import { useTranslation } from 'react-i18next'
import { twMerge } from 'tailwind-merge'

import type { ApiInventoryTile } from '../api'
import { insertAtom } from '../Masks/mask-atoms'
import { levelIdAtom } from '../state/location-atoms'
import { showInventoryTypesAtom } from '../state/preferences-atoms'
import {
  InventoryTab,
  inventoryTabAtom,
  selectedDocTileAtom,
} from './inventory-atoms'

/** The translation key of the name of each tab */
export const tabTitles = {
  [InventoryTab.theorem]: 'inventory.theorems',
  [InventoryTab.tactic]: 'inventory.tactics',
  [InventoryTab.definition]: 'inventory.definitions',
} as const

/** The items in as many columns as fit the panel */
export function TileGrid({
  tab,
  className,
  children,
}: {
  tab: InventoryTab
  className?: string
  children: ReactNode
}) {
  return (
    <div
      className={twMerge(
        'grid content-start p-1',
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

/**
 * Theorems are first sorted by availability (`available > disabled > locked`).
 * All items are then sorted alphabetically
 */
export function sortTiles(tiles: ApiInventoryTile[], tab: InventoryTab) {
  const isTheorem = tab === InventoryTab.theorem
  return tiles.toSorted(
    (x, y) =>
      (isTheorem && (+x.locked - +y.locked || +x.disabled - +y.disabled)) ||
      x.displayName.localeCompare(y.displayName),
  )
}

/**
 * An item: grey if locked, red if not available in this level, yellow if new in this
 * level, and violet if it is the theorem of the previous level
 */
export function InventoryItem({
  tab,
  tile,
  recent,
  enableAll,
}: {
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
  const showTypes = useAtomValue(showInventoryTypesAtom)

  const altTitle = tile.altTitle.trim()
  const type = showTypes && altTitle
  const insertable =
    (levelId ?? 0) > 0 && (enableAll || !(tile.locked || tile.disabled))
  const insertTitle = locked
    ? t('inventory.notUnlocked')
    : tile.disabled
      ? t('inventory.notAvailable')
      : insertable
        ? t('inventory.insert', { name: tile.displayName })
        : t('inventory.cannotInsert')
  const openTitle = altTitle.length > 0 ? altTitle : t('inventory.openDoc')

  function handleInsert() {
    insert(
      isTactic
        ? { kind: 'tactic', template: tile.insert ?? `${tile.name} $+` } // backwards compat: older games might have none
        : { kind: 'name', name: tile.insert ?? tile.name },
    )
  }

  function handleOpen() {
    setTab(tab)
    setDoc(tile)
  }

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
          'min-w-0 flex-1 py-0.5 pl-6 text-left wrap-break-word',
          insertable
            ? 'group focus-visible:relative cursor-pointer'
            : 'cursor-not-allowed',
        )}
        title={insertTitle}
        onClick={insertable ? handleInsert : undefined}
        tabIndex={insertable ? 0 : -1}
      >
        {locked && <FontAwesomeIcon icon={faLock} className="mr-1" />}
        {!locked && tile.disabled && (
          <FontAwesomeIcon icon={faBan} className="mr-1" />
        )}
        <span className="group-hover:underline">{tile.displayName}</span>
        {type && <span className="block text-xs opacity-60">{type}</span>}
      </button>
      {
        <button
          type="button"
          className={twMerge(
            'mr-1 flex h-6 min-w-6 shrink-0 cursor-pointer items-center justify-center',
            'rounded border border-(--text) text-xs text-gray-400 hover:text-primary',
            'cursor-help',
          )}
          title={openTitle}
          aria-label={t('inventory.openDoc')}
          onClick={handleOpen}
        >
          <FontAwesomeIcon icon={faQuestion} />
        </button>
      }
    </div>
  )
}

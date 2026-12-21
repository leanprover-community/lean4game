import { faLock, faXmark } from '@fortawesome/free-solid-svg-icons'
import { FontAwesomeIcon } from '@fortawesome/react-fontawesome'
import { useAtomValue, useSetAtom } from 'jotai'
import {
  Fragment,
  type RefObject,
  useLayoutEffect,
  useRef,
  useState,
} from 'react'
import { useTranslation } from 'react-i18next'
import { twMerge } from 'tailwind-merge'

import type { ApiInventoryTile } from '../api'
import { Link } from '../components/Link'
import { Markdown } from '../components/Markdown'
import { gameIdAtom, gamePath } from '../state/location-atoms'
import { difficultyAtom } from '../state/progress-atoms'
import { gameInfoAtom } from '../state/query-atoms'
import { useGameTranslation } from '../utils/translation'
import {
  closeDocAtom,
  docAtomFamily,
  inventoryAtom,
  inventoryTabAtom,
} from './inventory-atoms'

const iconButtonClass = twMerge(
  'flex size-8 shrink-0 cursor-pointer items-center justify-center rounded',
  'hover:bg-primary/15',
)

/** The lock before the name of a locked item, like a superscript */
const lockClass = 'float-left mt-1 mr-1 text-xs leading-none text-gray-400'

/** Wraps the title of inventory items after `.` and `_` */
function wrappableName(name: string) {
  return name.split(/(?<=[._])/).map((part, i) => (
    <Fragment key={i}>
      {i > 0 && <wbr />}
      {part}
    </Fragment>
  ))
}

/** Whether the header takes more than half of the panel's height */
function useTallHeader(
  panel: RefObject<HTMLElement | null>,
  header: RefObject<HTMLElement | null>,
) {
  const [tall, setTall] = useState(false)
  useLayoutEffect(() => {
    const panelEl = panel.current
    const headerEl = header.current
    if (!panelEl || !headerEl) return
    const observer = new ResizeObserver(() =>
      setTall(headerEl.offsetHeight > panelEl.clientHeight / 2),
    )
    observer.observe(panelEl)
    observer.observe(headerEl)
    return () => observer.disconnect()
  }, [panel, header])
  return tall
}

/** The documentation of an inventory item, covering the inventory */
export function Documentation({ tile }: { tile: ApiInventoryTile }) {
  const { t } = useTranslation()
  const gameId = useAtomValue(gameIdAtom)
  const { data: gameInfo } = useAtomValue(gameInfoAtom)
  const { t: gameT } = useGameTranslation(
    gameId ?? '',
    gameInfo?.settings?.allowEmptyTranslations,
  )
  const tab = useAtomValue(inventoryTabAtom)
  const { data: doc } = useAtomValue(docAtomFamily([tab, tile.name]))
  const difficulty = useAtomValue(difficultyAtom)
  const addToInventory = useSetAtom(inventoryAtom)
  const closeDoc = useSetAtom(closeDocAtom)
  // on the easiest difficulty, everything can be used
  const locked = difficulty > 0 && tile.locked
  const worldTitle = (world: string) =>
    gameT(gameInfo?.worlds?.nodes[world]?.title ?? world)
  /** a link to the level, closing the documentation */
  function levelLink(world: string, level: number) {
    if (!gameId) return null
    const text = t('inventory.worldLevel', { world: worldTitle(world), level })
    if (difficulty >= 2 && tile.locked) {
      return (
        <span
          className="cursor-not-allowed underline decoration-gray-700 dark:decoration-gray-600"
          title={t('inventory.notUnlocked')}
        >
          {text}
        </span>
      )
    }
    return (
      <Link href={gamePath(gameId, world, level)} onClick={closeDoc}>
        {text}
      </Link>
    )
  }
  const world = tile.world ?? undefined
  const proven = tile.proven && world !== undefined && tile.level !== null
  const introducedIn = doc?.introducedIn ?? []
  const mathlibDoc = doc?.mathlibDoc

  const panelRef = useRef<HTMLDivElement>(null)
  const headerRef = useRef<HTMLDivElement>(null)
  const tall = useTallHeader(panelRef, headerRef)

  return (
    <div
      ref={panelRef}
      className={twMerge(
        'absolute inset-0 z-10 flex-col bg-(--bg)',
        tall && 'overflow-y-auto scrollbar-gutter-stable',
      )}
    >
      <div className="sticky top-0 z-10 h-0 shrink-0 self-end">
        <div
          className={twMerge(
            // `pr-1` leaves room for the focus ring
            'pt-4 pr-1 pb-1 pl-1',
            !tall && 'overflow-hidden scrollbar-gutter-stable',
          )}
        >
          <button
            type="button"
            className={twMerge(iconButtonClass, 'mt-2 text-xl')}
            title={t('inventory.close')}
            aria-label={t('inventory.close')}
            onClick={closeDoc}
          >
            <FontAwesomeIcon icon={faXmark} />
          </button>
        </div>
      </div>
      <div
        ref={headerRef}
        className={twMerge(
          'shrink-0 border-b border-(--border) pt-4 pr-8 pl-4',
          !tall && 'overflow-hidden scrollbar-gutter-stable',
        )}
      >
        <h1 className="mt-2 mb-1 text-2xl font-black wrap-anywhere text-(--text-h)">
          {/* with the medium rules, locked items can be unlocked by hand */}
          {locked &&
            (difficulty === 1 ? (
              <button
                type="button"
                className={twMerge(
                  lockClass,
                  'cursor-pointer hover:text-primary',
                )}
                title={t('inventory.unlock')}
                aria-label={t('inventory.unlock')}
                onClick={() => {
                  addToInventory([tile.name])
                  closeDoc()
                }}
              >
                <FontAwesomeIcon icon={faLock} />
              </button>
            ) : (
              <span className={lockClass} title={t('inventory.notUnlocked')}>
                <FontAwesomeIcon icon={faLock} />
                <span className="sr-only">{t('inventory.notUnlocked')}</span>
              </span>
            ))}
          {wrappableName(tile.displayName)}
        </h1>
      </div>
      <div
        className={twMerge(
          'min-h-0 grow overflow-auto pt-1 pr-8 pb-4 pl-4 scrollbar-gutter-stable',
          // inside, the panel would cut it off
          'focus-visible:focus-ring-inset',
          tall && 'shrink-0 overflow-visible',
        )}
        // on firefox focus already works correctly without, but it does not on chromium or safari
        // oxlint-disable-next-line jsx-a11y/no-noninteractive-tabindex
        tabIndex={0}
      >
        {doc?.statement && (
          <p className="mb-2">
            <code className="text-sm">{doc.statement}</code>
          </p>
        )}
        <Markdown game={gameId?.replace(/^g\//, '')}>
          {gameT(doc?.content ?? '')}
        </Markdown>
        {(proven || introducedIn.length > 0 || mathlibDoc) && (
          <>
            <h2 className="mt-4 mb-1 text-xl font-bold text-(--text-h)">
              {t('inventory.furtherDetails')}
            </h2>
            <ul className="mx-6 list-disc">
              {introducedIn.length > 0 && (
                <li>
                  {t('inventory.introducedIn')}{' '}
                  {introducedIn.map((it, i) => (
                    <Fragment key={`${it.world}-${it.level}`}>
                      {i > 0 && ', '}
                      {levelLink(it.world, it.level)}
                    </Fragment>
                  ))}
                </li>
              )}
              {proven && (
                <li>
                  {t('inventory.provenIn')} {levelLink(world, tile.level!)}
                </li>
              )}
              {mathlibDoc && (
                <li>
                  <a
                    href={mathlibDoc}
                    target="_blank"
                    rel="noopener noreferrer"
                  >
                    {t('inventory.mathlibDoc')}
                  </a>
                </li>
              )}
            </ul>
          </>
        )}
      </div>
    </div>
  )
}

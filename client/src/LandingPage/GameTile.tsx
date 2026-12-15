import { faArrowUpRightFromSquare } from '@fortawesome/free-solid-svg-icons'
import { FontAwesomeIcon } from '@fortawesome/react-fontawesome'
import { type MouseEvent, type ReactNode, useRef } from 'react'
import { useTranslation } from 'react-i18next'
import { twMerge } from 'tailwind-merge'

import type { ApiExternalGame, ApiGameInfo } from '../api'
import { LanguageIcon } from '../components/LanguageIcon'
import { Link } from '../components/Link'
import { Markdown } from '../components/Markdown'
import config from '../config.json'
import { localise } from '../state/config'
import { gamePath } from '../state/location-atoms'
import { useGameTranslation } from '../utils/translation'

/** Sort languages for uniformity */
function sortLanguages(languages: string[]) {
  const order = config.languages.map(language => language.iso)
  const rank = (iso: string) => {
    const i = order.indexOf(iso)
    return i === -1 ? order.length : i
  }
  return languages.toSorted((a, b) => rank(a) - rank(b) || a.localeCompare(b))
}

/** A game imported on this server, linking to its page in the client */
export function GameTile({
  owner,
  repo,
  tile,
  settings,
  disabled = false,
}: ApiGameInfo & {
  tile: NonNullable<ApiGameInfo['tile']>
  disabled?: boolean
}) {
  const game = `${owner}/${repo}`
  const { t: gameT } = useGameTranslation(
    `g/${game}`,
    settings?.allowEmptyTranslations,
  )
  // a list of games in games built with an older version
  const prerequisites =
    typeof tile.prerequisites === 'string'
      ? tile.prerequisites
      : tile.prerequisites.join(', ')
  return (
    <Tile
      href={gamePath(`g/${game}`)}
      external={false}
      game={game}
      title={gameT(tile.title)}
      short={gameT(tile.short)}
      long={gameT(tile.long)}
      // without a text, or translated as empty, the row is left out
      prerequisites={prerequisites.trim() ? gameT(prerequisites) : ''}
      worlds={tile.worlds}
      levels={tile.levels}
      languages={tile.languages}
      image={tile.image && `/api/data/${game}/${tile.image}`}
      disabled={disabled}
    />
  )
}

/**
 * A game hosted on another site (see `featuredGames` in the server config), linking there
 * in a new tab. Its tile is marked as external and names the site. It does not use this
 * server, so it stays enabled when the server is overloaded.
 */
export function ExternalGameTile({ url, tile }: ApiExternalGame) {
  const { i18n } = useTranslation()
  const lng = i18n.resolvedLanguage ?? i18n.language
  return (
    <Tile
      href={url}
      external
      title={localise(tile.title, lng)}
      short={localise(tile.short, lng)}
      long={localise(tile.long, lng)}
      prerequisites={
        tile.prerequisites ? localise(tile.prerequisites, lng) : ''
      }
      worlds={tile.worlds}
      levels={tile.levels}
      languages={tile.languages}
      image={tile.image}
      disabled={false}
    />
  )
}

/**
 * A tile on the landing page. The styling is the one of the old client, in pixels as
 * there `1rem` was `16px`. The whole tile links to the game: clicks anywhere on it are
 * forwarded to the link in the title, except clicks on other links and clicks that end
 * a text selection.
 */
function Tile({
  href,
  external,
  game,
  title,
  short,
  long,
  prerequisites,
  worlds,
  levels,
  languages,
  image,
  disabled,
}: {
  href: string
  /** `href` is on another site: the tile is marked, names the site and opens it in a new tab */
  external: boolean
  /** `owner/repo` of an imported game, for the images in its texts */
  game?: string
  title: string
  short: string
  long: string
  prerequisites: string
  /** without a number the row is left out */
  worlds?: number
  levels?: number
  languages: string[]
  image?: string
  disabled: boolean
}) {
  const { t } = useTranslation()
  const titleLink = useRef<HTMLAnchorElement>(null)

  function handleClick(event: MouseEvent<HTMLElement>) {
    const target = event.target as HTMLElement
    if (target.closest('a') || window.getSelection()?.toString()) return
    if (event.ctrlKey || event.metaKey || event.shiftKey) {
      window.open(href, '_blank', 'noopener')
    } else {
      titleLink.current?.click()
    }
  }

  let titleNode: ReactNode = <span>{title}</span>
  if (!disabled)
    titleNode = external ? (
      <a
        ref={titleLink}
        className="text-inherit"
        href={href}
        target="_blank"
        rel="noreferrer"
      >
        {title}
        <span
          className="ml-2.5 text-base"
          title={t('landing.tile.externalSite')}
        >
          <FontAwesomeIcon icon={faArrowUpRightFromSquare} />
        </span>
      </a>
    ) : (
      <Link ref={titleLink} className="text-inherit" href={href}>
        {title}
      </Link>
    )

  return (
    // The title receives focus and has the same action as the onClick here
    // oxlint-disable-next-line jsx-a11y/click-events-have-key-events, jsx-a11y/no-noninteractive-element-interactions
    <article
      onClick={disabled ? undefined : handleClick}
      className={twMerge(
        'flex-col w-full max-w-125.5 justify-between',
        disabled ? 'cursor-not-allowed opacity-60 grayscale' : 'cursor-pointer',
        'justify-self-center rounded-2xl border border-neutral-400 text-left',
        'text-base leading-normal tracking-normal text-(--text-h) shadow-tile',
        '[&_a]:no-underline',
      )}
    >
      <div>
        <div className="mx-2.5 pt-3.75 pb-1.25 text-2xl/normal font-bold">
          {titleNode}
        </div>
        <div className="mx-2.5 mt-1.25 mb-4 line-clamp-2 h-[2lh]">{short}</div>
        <div
          className={'h-50 w-full bg-linear-137 from-purple-900 to-cyan-400'}
        >
          {image && (
            <img
              className="h-full w-full object-cover"
              src={image}
              alt=""
              onError={e => {
                e.currentTarget.style.display = 'none'
              }}
            />
          )}
        </div>

        <div
          className={twMerge(
            'mx-2.5 py-4 [&_p]:my-4',
            '[&>div>:first-child]:mt-0 [&>div>:last-child]:mb-0',
          )}
        >
          <Markdown game={game}>{long}</Markdown>
        </div>
      </div>
      <table
        className={twMerge(
          'mx-2.5 mt-1.25 mb-3.75 border-collapse',
          '[&_td]:py-1.25 [&_td:nth-child(even)]:text-right',
          '[&_tr]:border-y [&_tr]:border-neutral-300',
          'dark:[&_tr]:border-neutral-600',
        )}
      >
        <tbody>
          {prerequisites.trim() && (
            <tr>
              <td title={t('landing.tile.prerequisitesTitle')}>
                {t('landing.tile.prerequisites')}
              </td>
              <td>
                <Markdown game={game}>{prerequisites}</Markdown>
              </td>
            </tr>
          )}
          {worlds !== undefined && (
            <tr>
              <td>{t('landing.tile.worlds')}</td>
              <td>{worlds}</td>
            </tr>
          )}
          {levels !== undefined && (
            <tr>
              <td>{t('landing.tile.levels')}</td>
              <td>{levels}</td>
            </tr>
          )}
          <tr>
            <td>{t('landing.tile.languages')}</td>
            <td>
              {sortLanguages(languages).map((iso, i) => (
                <LanguageIcon
                  key={iso}
                  iso={iso}
                  className={twMerge(
                    'inline w-auto text-left leading-[inherit]',
                    i > 0 && 'ml-2',
                  )}
                />
              ))}
            </td>
          </tr>
          {external && (
            <tr>
              <td>{t('landing.tile.externalSite')}</td>
              <td>{URL.canParse(href) ? new URL(href).host : href}</td>
            </tr>
          )}
        </tbody>
      </table>
    </article>
  )
}

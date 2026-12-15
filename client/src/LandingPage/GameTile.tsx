import { faArrowUpRightFromSquare } from '@fortawesome/free-solid-svg-icons'
import { FontAwesomeIcon } from '@fortawesome/react-fontawesome'
import { type MouseEvent, useRef } from 'react'
import { useTranslation } from 'react-i18next'
import { twMerge } from 'tailwind-merge'

import { LanguageIcon } from '../components/LanguageIcon'
import { Link } from '../components/Link'
import { Markdown } from '../components/Markdown'
import config from '../config.json'

/** Sort languages for uniformity */
function sortLanguages(languages: string[]) {
  const order = config.languages.map(language => language.iso)
  const rank = (iso: string) => {
    const i = order.indexOf(iso)
    return i === -1 ? order.length : i
  }
  return languages.toSorted((a, b) => rank(a) - rank(b) || a.localeCompare(b))
}

/**
 * A game on the landing page.
 *
 * The whole tile links to the game: clicks anywhere on it are
 * forwarded to the link in the title, except clicks on other links and clicks that end
 * a text selection.
 */
export function GameTile({
  href,
  imageSrc,
  title,
  short,
  long,
  worlds,
  levels,
  languages,
  prerequisites,
  game,
  externalLink = false,
  disabled = false,
}: {
  href: string
  imageSrc?: string
  title: string
  short: string
  long: string
  worlds?: number
  levels?: number
  prerequisites?: string
  languages: string[]
  game?: string
  /** must be set for game links to leave the page */
  externalLink?: boolean
  disabled?: boolean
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
          {disabled ? (
            <span>{title}</span>
          ) : externalLink ? (
            <a
              ref={titleLink}
              className="text-inherit"
              href={href}
              target="_blank"
              rel="noopener noreferrer"
            >
              {title}
              <FontAwesomeIcon
                icon={faArrowUpRightFromSquare}
                className="ml-2 align-[-0.05em]! text-[0.75em]"
              />
            </a>
          ) : (
            <Link ref={titleLink} className="text-inherit" href={href}>
              {title}
            </Link>
          )}
        </div>
        <div className="mx-2.5 mt-1.25 mb-4 line-clamp-2 h-[2lh]">{short}</div>
        <div
          className={'h-50 w-full bg-linear-137 from-purple-900 to-cyan-400'}
        >
          {imageSrc && (
            <img
              className="h-full w-full object-cover"
              src={imageSrc}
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
          {prerequisites?.trim() && (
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
          {externalLink && (
            <tr>
              <td>{t('landing.tile.url')}</td>
              <td className="break-all">
                <a href={href} target="_blank" rel="noopener noreferrer">
                  {href}
                </a>
              </td>
            </tr>
          )}
        </tbody>
      </table>
    </article>
  )
}

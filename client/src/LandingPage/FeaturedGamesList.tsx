import { useAtomValue } from 'jotai'
import { useTranslation } from 'react-i18next'
import { twMerge } from 'tailwind-merge'

import type { ApiGameInfo, ApiGameTile } from '../api'
import { gamePath } from '../state/location-atoms'
import { mobileAtom } from '../state/preferences-atoms'
import { useGameTranslation } from '../utils/translation'
import { GameTile } from './GameTile'
import { featuredGamesAtom, serverOverloadedAtom } from './landing-atoms'
import { Section } from './Section'

/** The tiles of all games, in two columns on desktop */
export function FeatureGamesList() {
  const { t } = useTranslation()
  const mobile = useAtomValue(mobileAtom)
  const { data: games, isPending, isError } = useAtomValue(featuredGamesAtom)

  if (isPending)
    return (
      <Section as="div">
        <p className="text-center">{t('landing.games.loading')}</p>
      </Section>
    )
  if (isError)
    return (
      <Section as="div">
        <p className="text-center">{t('landing.games.error')}</p>
      </Section>
    )

  // hackier way of `games.filter(game => game.tile !== undefined)` which
  // allows TS to realise that `tile` is not undefined henceforth.
  const tiles = games.flatMap(game =>
    game.tile ? [{ ...game, tile: game.tile }] : [],
  )

  if (tiles.length === 0) {
    return (
      <Section as="div">
        <p className="text-center">
          {t('landing.games.none')}
          {import.meta.env.DEV && (
            <>
              <br />
              {t('landing.games.noneDev')}
            </>
          )}
        </p>
      </Section>
    )
  }
  return (
    <Section
      as="div"
      className={twMerge(
        'grid max-w-6xl gap-6',
        mobile ? 'grid-cols-1' : 'grid-cols-2',
      )}
    >
      {tiles.map(game => (
        <FeaturedGame key={`${game.owner}/${game.repo}`} game={game} />
      ))}
    </Section>
  )
}

/** This wrapper around a `GameTile` is needed as the number of rendered hooks might change otherwise */
function FeaturedGame({
  game,
}: {
  // ensure `tile` is not `undefined`
  game: Omit<ApiGameInfo, 'tile'> & { tile: ApiGameTile }
}) {
  const overloaded = useAtomValue(serverOverloadedAtom)
  const gameKey = `${game.owner}/${game.repo}`
  const { t: gameT } = useGameTranslation(
    `g/${gameKey}`,
    game.settings?.allowEmptyTranslations,
  )
  // a list of games in games built with an older version
  const prerequisites =
    typeof game.tile.prerequisites === 'string'
      ? game.tile.prerequisites
      : game.tile.prerequisites.join(', ')
  // without a text, or translated as empty, the row is left out
  const prerequisitesText = prerequisites.trim() ? gameT(prerequisites) : ''

  return (
    <GameTile
      href={gamePath(`g/${gameKey}`)}
      imageSrc={
        game.tile.image ? `/api/data/${gameKey}/${game.tile.image}` : undefined
      }
      title={gameT(game.tile.title)}
      short={gameT(game.tile.short)}
      long={gameT(game.tile.long)}
      worlds={game.tile.worlds}
      levels={game.tile.levels}
      game={gameKey}
      prerequisites={prerequisitesText}
      disabled={overloaded}
      languages={game.tile.languages}
    />
  )
}

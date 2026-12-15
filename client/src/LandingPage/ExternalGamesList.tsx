import { useAtomValue } from 'jotai'
import { useTranslation } from 'react-i18next'
import { twMerge } from 'tailwind-merge'

import { configAtom, localise } from '../state/config'
import { mobileAtom } from '../state/preferences-atoms'
import { GameTile } from './GameTile'
import { Section } from './Section'

export function ExternalGamesList() {
  const { t, i18n } = useTranslation()
  const lng = i18n.resolvedLanguage ?? 'en'
  const mobile = useAtomValue(mobileAtom)
  const { data: config } = useAtomValue(configAtom)

  if (!config || config.externalGames.length === 0) return

  return (
    <Section title={t('landing.externalGames.title')} className="max-w-6xl">
      <p>{t('landing.externalGames.description')}</p>
      <div
        className={twMerge(
          'grid gap-6',
          mobile ? 'grid-cols-1' : 'grid-cols-2',
        )}
      >
        {config.externalGames.map(game => (
          <GameTile
            key={game.url}
            href={game.url}
            externalLink
            imageSrc={game.image}
            title={localise(game.title, lng)}
            short={localise(game.short, lng)}
            long={localise(game.long, lng)}
            worlds={game.worlds}
            levels={game.levels}
            prerequisites={
              game.prerequisites ? localise(game.prerequisites, lng) : undefined
            }
            languages={game.languages}
          />
        ))}
      </div>
    </Section>
  )
}

import { useAtomValue } from 'jotai'
import { useTranslation } from 'react-i18next'
import Markdown from 'react-markdown'
import { twMerge } from 'tailwind-merge'

import type { ApiAnnouncement } from '../api'
import { configAtom, localise } from '../state/config'
import { serverOverloadedAtom } from './landing-atoms'
import { Section } from './Section'

/** The announcements from the server config, plus an overload notice when RAM is high */
export function Announcements() {
  const { t, i18n } = useTranslation()
  const lng = i18n.resolvedLanguage ?? 'en'
  const configAnnouncements = useAtomValue(configAtom).data?.announcements ?? []
  const overloaded = useAtomValue(serverOverloadedAtom)
  const announcements: ApiAnnouncement[] = overloaded
    ? [
        {
          title: t('landing.overload.title'),
          message: t('landing.overload.message'),
        },
        ...configAnnouncements,
      ]
    : configAnnouncements
  if (!announcements.length) return null
  return (
    <Section>
      {announcements.map(({ title, message }, i) => (
        <article
          key={i}
          className={twMerge(
            'wrap-anywhere [&_a]:no-underline [&_p+p]:mt-3',
            // a line between the announcements
            i > 0 && 'mt-6 border-t border-neutral-300 pt-6',
            i > 0 && 'dark:border-neutral-600',
          )}
        >
          <h2>{localise(title, lng)}</h2>
          <Markdown>{localise(message, lng)}</Markdown>
        </article>
      ))}
    </Section>
  )
}

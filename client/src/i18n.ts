import i18n, { type ReadCallback, type ResourceKey } from 'i18next'
import HttpBackend from 'i18next-http-backend'
import { initReactI18next } from 'react-i18next'

import config from './config.json'
import { en } from './translations/en'

/** The language of new visitors, can be set at build time */
export const DEFAULT_LANGUAGE: string =
  import.meta.env.VITE_CLIENT_DEFAULT_LANGUAGE || 'en'

/** The URL parameter for the language, e.g. `?lang=de` */
export const LANGUAGE_PARAM = 'lang'

/** The language given in the URL, if it is one of the languages of the interface */
function urlLanguage(): string | undefined {
  const lng = new URLSearchParams(window.location.search).get(LANGUAGE_PARAM)
  return config.languages.some(l => l.iso === lng)
    ? (lng ?? undefined)
    : undefined
}

/** Same key as `i18next-browser-languagedetector` uses */
const LANGUAGE_KEY = 'i18nextLng'

/** The language saved in the browser, if any */
function savedLanguage(): string | undefined {
  try {
    return localStorage.getItem(LANGUAGE_KEY) ?? undefined
  } catch {
    // storage can be blocked by the browser
    return undefined
  }
}

/**
 * Switches to the language `lng` and remembers it in the browser, unless it is the
 * default language
 */
export function setLanguage(lng: string) {
  void i18n.changeLanguage(lng)
  try {
    if (lng === DEFAULT_LANGUAGE) localStorage.removeItem(LANGUAGE_KEY)
    else localStorage.setItem(LANGUAGE_KEY, lng)
  } catch {
    // the language is just not remembered
  }
}

/** Switches back to the default language and forgets the saved one */
export function resetLanguage() {
  void i18n.changeLanguage(DEFAULT_LANGUAGE)
  try {
    localStorage.removeItem(LANGUAGE_KEY)
  } catch {
    // storage can be blocked by the browser
  }
}

/**
 * The translations of the interface. Only English is bundled, as it is the fallback, the
 * other languages are lazy loaded
 */
const uiTranslations: Partial<Record<string, () => Promise<ResourceKey>>> = {
  en: () => Promise.resolve(en),
  de: () => import('./translations/de').then(m => m.de),
  es: () => import('./translations/es').then(m => m.es),
  fr: () => import('./translations/fr').then(m => m.fr),
  it: () => import('./translations/it').then(m => m.it),
  ko: () => import('./translations/ko').then(m => m.ko),
  nl: () => import('./translations/nl').then(m => m.nl),
  'pt-BR': () => import('./translations/pt-BR').then(m => m.ptBR),
  ru: () => import('./translations/ru').then(m => m.ru),
  uk: () => import('./translations/uk').then(m => m.uk),
  zh: () => import('./translations/zh').then(m => m.zh),
  ja: () => import('./translations/ja').then(m => m.ja),
}

/**
 * Loads the interface's translations from `uiTranslations`, and the translations of games
 * (namespaces `g/owner/repo`) from the server.
 */
class Backend extends HttpBackend {
  read(language: string, namespace: string, callback: ReadCallback) {
    if (namespace !== 'translation') {
      super.read(language, namespace, callback)
      return
    }
    const load = uiTranslations[language]
    if (!load) {
      callback(null, {})
      return
    }
    load().then(
      data => callback(null, data),
      (error: unknown) => callback(error as Error, false),
    )
  }
}

void i18n
  .use(initReactI18next)
  .use(Backend)
  .init({
    ns: ['translation'],
    backend: {
      // > see https://github.com/i18next/i18next-http-backend
      loadPath: function (lngs: string[], namespaces: string[]) {
        const lng = lngs[0]
        const ns = namespaces[0]

        // the translations of a game, see `useGameTranslation`
        return `/api/i18n/${ns.slice(2)}/${lng}`
      },
    },
    // English is bundled, the other languages and the games' translations are loaded
    partialBundledLanguages: true,
    // > language to use, more information here:
    // > https://www.i18next.com/overview/configuration-options#languages-namespaces-resources
    // a link with `?lang=` wins over the saved language, but is not saved itself
    lng: urlLanguage() ?? savedLanguage() ?? DEFAULT_LANGUAGE,
    // Fallback to English if other translations are missing
    fallbackLng: 'en',
    // > you can use the i18n.changeLanguage function to change the language manually:
    // > https://www.i18next.com/overview/api#changelanguage
    // > if you're using a language detector, do not define the lng option
    returnEmptyString: false,
    nsSeparator: false, // to allow `:` in the key
    interpolation: {
      // > react already safes from xss
      escapeValue: false,
    },
    resources: { en: { translation: en } },
  })

let emptyStringI18n: typeof i18n | undefined

/**
 * Return an i18next instance for game strings.
 *
 * The clone shares loaded resources with the main instance, but treats an
 * explicit empty string as a valid translation. Keeping this option on a
 * separate instance prevents intentionally empty game strings from changing
 * fallback behaviour for the interface or for games which have not opted in.
 */
export function getGameI18n(allowEmptyTranslations: boolean): typeof i18n {
  if (!allowEmptyTranslations) return i18n
  emptyStringI18n ??= i18n.cloneInstance({ returnEmptyString: true })
  return emptyStringI18n
}

export default i18n

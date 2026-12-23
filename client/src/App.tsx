import './i18n'
import { useAtomValue, useSetAtom } from 'jotai'

import { NotFound } from './ErrorPage/NotFound'
import { GamePage } from './GamePage/GamePage'
import { useDocumentTitle } from './hooks/useDocumentTitle'
import { useEscToClose } from './hooks/useEscToClose'
import { useKeyboardViewport } from './hooks/useKeyboardViewport'
import { useLanguageInUrl } from './hooks/useLanguageInUrl'
import { useTheme } from './hooks/useTheme'
import { ImportPage } from './import/ImportPage'
import { closeDocOnLevelChangeEffect } from './Inventory/inventory-atoms'
import { LandingPage } from './LandingPage/LandingPage'
import { AppBar } from './Navigation/AppBar'
import { GameRoute } from './pages/GameRoute'
import { ImpressumPage } from './pages/ImpressumPage'
import { LevelPage } from './pages/LevelPage'
import { PreferencesPage } from './pages/PreferencesPage'
import { PrivacyPage } from './pages/PrivacyPage'
import { WorldPage } from './pages/WorldPage'
import {
  canonicalGamePathEffect,
  isMenuPage,
  routeAtom,
} from './state/location-atoms'
import { lastPageEffect, leaveMenuPageAtom } from './state/navigation-atoms'
import { stopLeanOnLandingEffect } from './state/proof-atoms'

export function App() {
  useLanguageInUrl()
  useAtomValue(canonicalGamePathEffect)
  useAtomValue(lastPageEffect)
  useAtomValue(stopLeanOnLandingEffect)
  useAtomValue(closeDocOnLevelChangeEffect)
  useTheme()
  useDocumentTitle()
  useKeyboardViewport()
  const route = useAtomValue(routeAtom)
  const leaveMenuPage = useSetAtom(leaveMenuPageAtom)
  useEscToClose(leaveMenuPage, isMenuPage(route))
  return (
    <>
      <AppBar />
      <main className="min-h-0 flex-1 overflow-y-auto">
        <Page />
      </main>
    </>
  )
}

/** The page for the current path */
function Page() {
  const route = useAtomValue(routeAtom)
  switch (route.page) {
    case 'landing':
      return <LandingPage />
    case 'impressum':
      return <ImpressumPage />
    case 'privacy':
      return <PrivacyPage />
    case 'preferences':
      return <PreferencesPage />
    case 'import':
      return <ImportPage />
    case 'game':
      return (
        <GameRoute>
          <GamePage />
        </GameRoute>
      )
    case 'world':
      return (
        <GameRoute>
          <WorldPage />
        </GameRoute>
      )
    case 'worldConclusion':
      return (
        <GameRoute>
          <WorldPage conclusion />
        </GameRoute>
      )
    case 'level':
      return (
        <GameRoute>
          <LevelPage />
        </GameRoute>
      )
    case 'notFound':
    default:
      return <NotFound />
  }
}

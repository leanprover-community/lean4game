import { useAtomValue, useSetAtom } from 'jotai'
import { lazy, Suspense } from 'react'
import { useTranslation } from 'react-i18next'

import { GameChat } from '../Chat/Chat'
import { Button } from '../components/Button'
import { PanelLayout } from '../components/PanelLayout'
import { Spinner } from '../components/Spinner'
import { Inventory } from '../Inventory/Inventory'
import { navigateAcrossWorldsAtom } from '../state/location-atoms'
import { mobileAtom } from '../state/preferences-atoms'
import { nextLevelAtomFamily } from './world-tree-atoms'

// lazy loaded so that cytoscape and klay are not part of the index bundle
const WorldTree = lazy(() =>
  import('./WorldTree').then(m => ({ default: m.WorldTree })),
)

/** The overview of a game at `/g/owner/repo`, with its world tree. */
export function GamePage() {
  const { t } = useTranslation()
  const nextLevel = useAtomValue(nextLevelAtomFamily)
  const navigate = useSetAtom(navigateAcrossWorldsAtom)
  const mobile = useAtomValue(mobileAtom)

  return (
    <PanelLayout
      leftTitle={t('game.introduction')}
      centerTitle={t('game.worldOverview')}
      rightTitle={t('game.inventory')}
      left={<GameChat />}
      center={
        <Suspense fallback={<Spinner />}>
          <WorldTree />
          {mobile && (
            <div className="sticky bottom-0 flex w-full justify-center p-2">
              <Button
                className=""
                onClick={() => {
                  if (nextLevel) {
                    navigate(nextLevel.worldId, nextLevel.level)
                  }
                }}
                disabled={nextLevel == null}
              >
                {t('game.start')}
              </Button>
            </div>
          )}
        </Suspense>
      }
      right={<Inventory />}
    />
  )
}

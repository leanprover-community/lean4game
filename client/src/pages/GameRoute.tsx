import { useAtomValue } from 'jotai'
import type { ReactNode } from 'react'
import { useTranslation } from 'react-i18next'

import { Button } from '../components/Button'
import { ErrorMessage } from '../ErrorPage/ErrorMessage'
import { NotFound } from '../ErrorPage/NotFound'
import { useLeanKeepalive } from '../hooks/useLeanKeepalive'
import { levelIdAtom, routeAtom, worldIdAtom } from '../state/location-atoms'
import { leanInstanceAtom, retryLeanOnEnterEffect } from '../state/proof-atoms'
import { gameInfoAtom } from '../state/query-atoms'
import { HttpError } from '../utils/fetch'

/**
 * Shows `children`, a page of a game, its world or its level, once the game is loaded,
 * and the 404 page if the game, the world or the level does not exist.
 */
export function GameRoute({ children }: { children: ReactNode }) {
  const { t } = useTranslation()
  const route = useAtomValue(routeAtom)
  const { data: gameInfo, error } = useAtomValue(gameInfoAtom)
  const instance = useAtomValue(leanInstanceAtom)
  const worldId = useAtomValue(worldIdAtom)
  const levelId = useAtomValue(levelIdAtom)

  // keep the Lean instance while the player is in the game
  useLeanKeepalive()
  useAtomValue(retryLeanOnEnterEffect)

  if (error) {
    if (error instanceof HttpError && error.status === 404) return <NotFound />
    // e.g. the server is down, shown by the `ErrorBoundary`
    throw error
  }
  if (!gameInfo) return null
  // the URL has a world, but the game does not
  if ('world' in route && worldId === undefined) return <NotFound />
  if (
    levelId !== undefined &&
    levelId > (worldId ? (gameInfo.worldSize?.[worldId] ?? 0) : 0)
  )
    return <NotFound />
  if (
    route.page !== 'game' &&
    instance.error instanceof HttpError &&
    instance.error.status === 503
  ) {
    return (
      <ErrorMessage>
        <h2 className="text-inherit">{t('landing.overload.title')}</h2>
        <p>{t('landing.overload.message')}</p>
        <p className="mt-3">
          <Button
            disabled={instance.isFetching}
            onClick={() => void instance.refetch()}
          >
            {t('landing.overload.retry')}
          </Button>
        </p>
      </ErrorMessage>
    )
  }
  return children
}

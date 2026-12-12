import { faArrowUpRightFromSquare } from '@fortawesome/free-solid-svg-icons'
import { FontAwesomeIcon } from '@fortawesome/react-fontawesome'
import { useAtomValue } from 'jotai'
import { useEffect, useState } from 'react'
import { useTranslation } from 'react-i18next'
import { twMerge } from 'tailwind-merge'

import { Button, buttonClass } from '../components/Button'
import { Popup } from '../components/Popup'
import config from '../config.json'
import { gameIdAtom, routeAtom } from '../state/location-atoms'
import { proofAtom } from '../state/proof-atoms'
import { gameInfoAtom } from '../state/query-atoms'
import { downloadFile } from '../utils/download'
import {
  canTakeScreenshot,
  copyImage,
  takeScreenshot,
} from '../utils/screenshot'

/** Longer code is cut, as GitHub rejects too long URLs */
const MAX_CODE_LENGTH = 1000

const SCREENSHOT_FILE = 'leangame-screenshot.png'

/** The GitHub repo `owner/repo` of the game `g/owner/repo`, unless it is a local game */
function gameRepo(gameId: string | undefined) {
  const [, owner, repo] = gameId?.split('/') ?? []
  if (!owner || !repo || owner === 'local' || owner === 'test') return undefined
  return `${owner}/${repo}`
}

/** The URL of a new issue at `repo`, prefilled with the current page, versions and `code` */
function issueUrl(
  repo: string,
  code: string | undefined,
  leanVersion: string | undefined,
  screenshot: boolean,
) {
  const lines = ['<!-- What happened? -->', '']
  if (screenshot) {
    lines.push('**Screenshot**', '', '<!-- paste the screenshot here -->', '')
  }
  lines.push(
    '---',
    `**Page:** ${window.location.href}`,
    `**leangame:** ${LEANGAME_VERSION}`,
  )
  if (leanVersion != null) lines.push(`**Lean:** ${leanVersion}`)
  lines.push(`**Browser:** ${navigator.userAgent}`)
  if (code !== undefined) {
    const cut = code.length > MAX_CODE_LENGTH
    const shown = cut ? `${code.slice(0, MAX_CODE_LENGTH)}\n…` : code
    lines.push('', '**Code:**', '```lean', shown, '```')
  }
  const params = new URLSearchParams({ title: '', body: lines.join('\n') })
  return `https://github.com/${repo}/issues/new?${params.toString()}`
}

/** What happened to the screenshot, so that the user can add it to the issue */
type ScreenshotState = {
  url: string
  copied: boolean
}

/**
 * The popup to report a bug or give feedback through a GitHub issue, either at the game's
 * repo or at the server's. Optionally with a screenshot of the page, which the user pastes
 * into the issue, as it cannot be passed in the URL.
 */
export function FeedbackPopup({
  open,
  onClose,
}: {
  open: boolean
  onClose: () => void
}) {
  const { t } = useTranslation()
  const route = useAtomValue(routeAtom)
  const gameId = useAtomValue(gameIdAtom)
  const game = gameRepo(gameId)
  const proof = useAtomValue(proofAtom)
  const { data: gameInfo } = useAtomValue(gameInfoAtom)
  const [target, setTarget] = useState<'game' | 'server'>('game')
  const [withScreenshot, setWithScreenshot] = useState(false)
  const [screenshot, setScreenshot] = useState<ScreenshotState | null>(null)
  const [failed, setFailed] = useState(false)
  // hidden while taking the screenshot
  const [hidden, setHidden] = useState(false)

  useEffect(() => {
    if (!screenshot) return
    return () => URL.revokeObjectURL(screenshot.url)
  }, [screenshot])

  const repo = game && target === 'game' ? game : config.repository
  const code = route.page === 'level' ? proof.join('\n') : undefined
  const leanVersion = gameId ? (gameInfo?.toolchain ?? '< v4.37.0') : undefined
  const needsScreenshot = withScreenshot && !screenshot

  // reset when opened, not when closed: clicking the link must not change its `href`
  const [wasOpen, setWasOpen] = useState(open)
  if (open !== wasOpen) {
    setWasOpen(open)
    if (open) {
      setWithScreenshot(false)
      setScreenshot(null)
      setFailed(false)
    }
  }

  async function attachScreenshot() {
    setHidden(true)
    setFailed(false)
    try {
      const image = await takeScreenshot()
      const copied = await copyImage(image)
      if (!copied) downloadFile(image, SCREENSHOT_FILE)
      setScreenshot({ url: URL.createObjectURL(image), copied })
    } catch {
      // e.g. the user denied the permission
      setFailed(true)
      setWithScreenshot(false)
    } finally {
      setHidden(false)
    }
  }

  return (
    <Popup open={open && !hidden} onClose={onClose} title={t('feedback.title')}>
      <p className="mb-3">{t('feedback.intro')}</p>
      {game && (
        <fieldset className="mb-3 flex-col flex gap-1">
          <legend className="mb-1 font-bold">{t('feedback.where')}</legend>
          <label className="flex cursor-pointer items-baseline gap-2">
            <input
              type="radio"
              name="feedback-target"
              className="accent-primary"
              checked={target === 'game'}
              onChange={() => setTarget('game')}
            />
            <span>
              <code className="text-sm">{game}</code>: {t('feedback.game')}
            </span>
          </label>
          <label className="flex cursor-pointer items-baseline gap-2">
            <input
              type="radio"
              name="feedback-target"
              className="accent-primary"
              checked={target === 'server'}
              onChange={() => setTarget('server')}
            />
            <span>
              <code className="text-sm">
                {config.repository.split('/').at(-1)}
              </code>
              : {t('feedback.server')}
            </span>
          </label>
        </fieldset>
      )}
      {canTakeScreenshot() && (
        <label className="mb-2 flex cursor-pointer items-center gap-2">
          <input
            type="checkbox"
            className="accent-primary"
            checked={withScreenshot}
            onChange={e => {
              setWithScreenshot(e.target.checked)
              setScreenshot(null)
            }}
          />
          {t('feedback.screenshot')}
        </label>
      )}
      {failed && (
        <p className="text-red-600">{t('feedback.screenshotFailed')}</p>
      )}
      {withScreenshot && screenshot && (
        <div className="mb-2 flex items-start gap-3">
          <img
            src={screenshot.url}
            alt={t('feedback.screenshotPreview')}
            className="w-32 shrink-0 rounded border border-gray-300"
          />
          <p className="m-0">
            {screenshot.copied
              ? t('feedback.screenshotCopied')
              : t('feedback.screenshotDownloaded', { file: SCREENSHOT_FILE })}
          </p>
        </div>
      )}
      <p className="text-sm opacity-75">
        {code === undefined ? t('feedback.notePage') : t('feedback.noteCode')}
      </p>
      <div className="mt-4 flex flex-wrap gap-2">
        {needsScreenshot ? (
          <Button onClick={() => void attachScreenshot()}>
            {t('feedback.takeScreenshot')}
          </Button>
        ) : (
          <a
            href={issueUrl(repo, code, leanVersion, withScreenshot)}
            target="_blank"
            rel="noreferrer"
            className={twMerge(
              buttonClass,
              'inline-flex items-center gap-2 no-underline',
            )}
            onClick={onClose}
          >
            {t('feedback.openIssue')}
            <FontAwesomeIcon icon={faArrowUpRightFromSquare} />
          </a>
        )}
      </div>
    </Popup>
  )
}

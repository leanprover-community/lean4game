/** Whether the browser can take a screenshot of the page, i.e. not on mobile */
export function canTakeScreenshot() {
  // `mediaDevices` is missing on insecure origins
  return (
    'mediaDevices' in navigator && 'getDisplayMedia' in navigator.mediaDevices
  )
}

/** Resolves after the browser has painted the next frame */
function nextFrame() {
  return new Promise(resolve =>
    requestAnimationFrame(() => requestAnimationFrame(resolve)),
  )
}

/**
 * A screenshot of the current tab as PNG. The browser asks the user for permission
 * to share the screen, preferring the current tab.
 */
export async function takeScreenshot(): Promise<Blob> {
  const stream = await navigator.mediaDevices.getDisplayMedia({
    video: true,
    audio: false,
    preferCurrentTab: true,
    selfBrowserSurface: 'include',
  } as DisplayMediaStreamOptions)
  try {
    const video = document.createElement('video')
    video.muted = true
    video.srcObject = stream
    await video.play()
    // the first frame can be black or show the browser's permission prompt
    await nextFrame()
    const canvas = document.createElement('canvas')
    canvas.width = video.videoWidth
    canvas.height = video.videoHeight
    canvas.getContext('2d')?.drawImage(video, 0, 0)
    return await new Promise((resolve, reject) =>
      canvas.toBlob(
        blob => (blob ? resolve(blob) : reject(new Error('empty screenshot'))),
        'image/png',
      ),
    )
  } finally {
    for (const track of stream.getTracks()) track.stop()
  }
}

/** Copies the PNG `image` to the clipboard, returns whether it worked */
export async function copyImage(image: Blob) {
  try {
    await navigator.clipboard.write([new ClipboardItem({ 'image/png': image })])
    return true
  } catch {
    return false
  }
}

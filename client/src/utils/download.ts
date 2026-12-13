/** Lets the browser save `data` as the file `fileName` */
export function downloadFile(
  data: string | Blob,
  fileName: string,
  type?: string,
) {
  const blob = data instanceof Blob ? data : new Blob([data], { type })
  const url = URL.createObjectURL(blob)
  const a = document.createElement('a')
  a.href = url
  a.download = fileName
  a.click()
  URL.revokeObjectURL(url)
}

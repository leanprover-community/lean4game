/**
 * Variables of the server's environment which child processes may see. Everything else,
 * e.g. `LEANGAME_GITHUB_TOKEN`, stays in the server process.
 */
const ALLOWED = [
  'PATH',
  'HOME',
  'ELAN_HOME',
  'TMPDIR',
  'LANG',
  'LC_ALL',
  // Lean's OpenSSL crashes on Apple Silicon VMs without it, see `.devcontainer/devcontainer.json`
  'OPENSSL_armcap',
  // for `elan toolchain install` behind a proxy
  'HTTP_PROXY',
  'HTTPS_PROXY',
  'NO_PROXY',
  'http_proxy',
  'https_proxy',
  'no_proxy',
]

/** A minimal environment for child processes, plus `extra` */
export function childEnv(
  extra: Record<string, string> = {},
): NodeJS.ProcessEnv {
  const env: NodeJS.ProcessEnv = {}
  for (const name of ALLOWED) {
    const value = process.env[name]
    if (value !== undefined) env[name] = value
  }
  return { ...env, ...extra }
}

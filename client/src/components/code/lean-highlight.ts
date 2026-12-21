/**
 * A small highlighter for the Lean code players type: tactics, keywords, comments,
 * numbers, symbols, holes and `sorry`. It only colours the text and never changes it, so
 * that the highlighted copy lines up with the text field above it, see `CodeArea`.
 */

export type TokenKind =
  | 'text'
  | 'keyword'
  | 'tactic'
  | 'comment'
  | 'number'
  | 'string'
  | 'symbol'
  | 'bracket'
  | 'hole'
  | 'sorry'

export interface Token {
  text: string
  kind: TokenKind
}

const keywords = new Set([
  'by',
  'at',
  'with',
  'fun',
  'λ',
  'have',
  'show',
  'from',
  'using',
  'calc',
  'let',
  'if',
  'then',
  'else',
  'match',
  'do',
  'in',
  'only',
  'generalizing',
  'this',
  // in the statement of a level
  'theorem',
  'lemma',
  'example',
  'def',
  'instance',
  'where',
])

/** Tokens after which an identifier is a tactic, besides the start of a line */
const tacticAfter = new Set(['by', ';', '<;>', '·', '.', '|', 'then', 'else'])

/** An identifier, possibly qualified like `Nat.add_comm`, but `λ` is a keyword */
const identifier = String.raw`(?![λΠΣ])[\p{L}_][\p{L}\p{N}_'!?₀-₉ₐ-ₜᵢ-ᵪ]*(?:\.[\p{L}_][\p{L}\p{N}_'!?₀-₉ₐ-ₜᵢ-ᵪ]*)*`

/** The identifiers of a line of code, with their columns */
export function identifiersOf(line: string) {
  return [...line.matchAll(new RegExp(identifier, 'gu'))].map(m => ({
    name: m[0],
    from: m.index,
    to: m.index + m[0].length,
  }))
}

const tokenPattern = new RegExp(
  [
    // a string, possibly not closed yet
    String.raw`"(?:[^"\\]|\\.)*"?`,
    // a hole like `?_` or `?h`, or `_` on its own
    String.raw`\?[\p{L}_][\p{L}\p{N}_'!?]*|\?_|_(?![\p{L}\p{N}_])`,
    String.raw`\d+(?:\.\d+)?`,
    // an identifier, possibly qualified like `Nat.add_comm`, but `λ` is a keyword
    identifier,
    String.raw`<;>|:=|[λΠΣ]`,
    String.raw`[()[\]{}⟨⟩]`,
    String.raw`\s+`,
    // anything else, by code point
    String.raw`.`,
  ].join('|'),
  'gu',
)

const symbolPattern = /^[^\p{L}\p{N}\s]$|^(<;>|:=)$/u

/**
 * The tokens of each line of `text`. Joining the texts of a line's tokens gives the line,
 * so the result lines up with the text exactly.
 */
export function highlightLines(text: string): Token[][] {
  let inBlockComment = false
  return text.split('\n').map(line => {
    const tokens: Token[] = []
    let rest = line
    if (inBlockComment) {
      const end = rest.indexOf('-/')
      if (end === -1) return [{ text: rest, kind: 'comment' }]
      tokens.push({ text: rest.slice(0, end + 2), kind: 'comment' })
      rest = rest.slice(end + 2)
      inBlockComment = false
    }
    // the last significant token, to tell tactics from other identifiers
    let previous: string | undefined
    while (rest.length > 0) {
      if (rest.startsWith('--')) {
        tokens.push({ text: rest, kind: 'comment' })
        break
      }
      if (rest.startsWith('/-')) {
        const end = rest.indexOf('-/', 2)
        if (end === -1) {
          tokens.push({ text: rest, kind: 'comment' })
          inBlockComment = true
          break
        }
        tokens.push({ text: rest.slice(0, end + 2), kind: 'comment' })
        rest = rest.slice(end + 2)
        continue
      }
      tokenPattern.lastIndex = 0
      const piece = tokenPattern.exec(rest)?.[0] ?? rest[0]
      rest = rest.slice(piece.length)
      tokens.push({ text: piece, kind: kindOf(piece, previous) })
      if (piece.trim().length > 0) previous = piece
    }
    return mergeText(tokens)
  })
}

function kindOf(piece: string, previous: string | undefined): TokenKind {
  if (piece.trim().length === 0) return 'text'
  if (piece.startsWith('"')) return 'string'
  if (piece === 'sorry') return 'sorry'
  if (piece.startsWith('?') || piece === '_') return 'hole'
  if (/^\d/.test(piece)) return 'number'
  if (keywords.has(piece)) return 'keyword'
  if (/^[()[\]{}⟨⟩]$/.test(piece)) return 'bracket'
  if (/^[\p{L}_]/u.test(piece)) {
    return previous === undefined || tacticAfter.has(previous)
      ? 'tactic'
      : 'text'
  }
  if (symbolPattern.test(piece)) return 'symbol'
  return 'text'
}

/** Joins neighbouring tokens of the same kind, for fewer elements */
function mergeText(tokens: Token[]) {
  const merged: Token[] = []
  for (const token of tokens) {
    const last = merged.at(-1)
    if (last && last.kind === token.kind && token.kind !== 'tactic')
      last.text += token.text
    else merged.push({ ...token })
  }
  return merged
}

/** The classes of each kind, see the `--code-…` colours in `index.css` */
export const tokenClass: Record<TokenKind, string> = {
  text: '',
  keyword: 'text-(--code-keyword)',
  tactic: 'text-(--code-tactic)',
  comment: 'text-(--code-comment) italic',
  number: 'text-(--code-number)',
  string: 'text-(--code-string)',
  symbol: 'text-(--code-symbol)',
  bracket: 'text-(--text)',
  hole: 'text-(--code-number) underline decoration-dotted underline-offset-4',
  sorry:
    'text-amber-700 dark:text-amber-400 underline decoration-dotted underline-offset-4',
}

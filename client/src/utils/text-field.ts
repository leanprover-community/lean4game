/**
 * The standard HTML attributes for a text field with code or names instead of prose: no
 * spell checking, correction, capitalization, completion, translation or writing suggestions
 */
export const codeFieldProps = {
  spellCheck: false,
  autoCapitalize: 'off',
  autoCorrect: 'off',
  autoComplete: 'off',
  translate: 'no',
  writingsuggestions: 'false',
} as const

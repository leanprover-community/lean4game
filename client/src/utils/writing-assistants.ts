/**
 * Attributes which ask writing assistants like Grammarly and LanguageTool to leave a text
 * field alone: it holds code, not prose, and their underlines and buttons get in the way of
 * the text. They are a request, which the extensions may ignore, so spread them like
 * `<textarea {...noWritingAssistants} />`.
 */
export const noWritingAssistants = {
  'data-gramm': 'false',
  'data-gramm_editor': 'false',
  'data-enable-grammarly': 'false',
  'data-lt-active': 'false',
} as const

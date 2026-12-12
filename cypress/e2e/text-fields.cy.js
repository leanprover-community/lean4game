/*
The text fields for proofs have the standard attributes of fields for code.
*/

/** The standard attributes of a text field with code, as set by `codeFieldProps` */
const attributes = {
  spellcheck: 'false',
  autocapitalize: 'off',
  autocorrect: 'off',
  autocomplete: 'off',
  translate: 'no',
  writingsuggestions: 'false',
}

function haveAttributes($textarea) {
  for (const [name, value] of Object.entries(attributes))
    expect($textarea).to.have.attr(name, value)
}

describe('Text fields', () => {
  it('of the typewriter and the raw mask have the standard attributes', () => {
    cy.visit('/g/test/testgame/helloworld/1')
    cy.get('textarea').should(haveAttributes)
    cy.get('button[aria-label="Choose the interface"]').click()
    cy.contains('Raw code').click()
    cy.get('textarea').should(haveAttributes)
  })
})

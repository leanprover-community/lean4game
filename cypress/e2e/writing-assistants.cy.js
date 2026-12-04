/*
The text fields for proofs ask writing assistants like Grammarly to leave them alone.
*/

const level = '/g/test/testgame/helloworld/1'

describe('Writing assistants', () => {
  for (const mask of ['raw', 'typewriter']) {
    it(`are asked to leave the text field of the ${mask} mask alone`, () => {
      cy.visit(level, {
        onBeforeLoad(win) {
          win.localStorage.setItem('mask', JSON.stringify(mask))
        },
      })
      cy.get('textarea')
        .should('have.attr', 'data-gramm', 'false')
        .and('have.attr', 'data-gramm_editor', 'false')
        .and('have.attr', 'data-enable-grammarly', 'false')
        .and('have.attr', 'data-lt-active', 'false')
    })
  }
})

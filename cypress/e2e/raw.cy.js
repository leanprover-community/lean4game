/*
Tests of the raw mask in the frontend with the test game.
*/

/** Opens level 1 of the test game in the raw mask, once Lean is ready */
function openRaw() {
  cy.intercept('POST', '/api/lean/instances/*/check').as('check')
  cy.visit('/g/test/testgame/helloworld/1')
  cy.wait('@check', { requestTimeout: 60_000, responseTimeout: 60_000 })
  cy.get('button[aria-label="Choose the interface"]').click()
  cy.contains('Raw code').click()
}

describe('Raw mask', () => {
  it('comments and uncomments the selected lines with Ctrl+/', () => {
    openRaw()
    // an indented line, and an empty one
    cy.get('textarea').type('rw [h]{enter}  rw [g]{enter}{enter}rfl')
    const original = 'rw [h]\n  rw [g]\n\nrfl'
    cy.get('textarea').should('have.value', original)
    // the line of the caret
    cy.get('textarea').type('{ctrl}/')
    cy.get('textarea').should('have.value', 'rw [h]\n  rw [g]\n\n-- rfl')
    cy.get('textarea').type('{ctrl}/')
    cy.get('textarea').should('have.value', original)
    // all lines at the smallest indentation, empty lines stay empty
    cy.get('textarea').type('{selectall}{ctrl}/')
    cy.get('textarea').should('have.value', '-- rw [h]\n--   rw [g]\n\n-- rfl')
    // the selection stays, so that the same keys undo it
    cy.get('textarea').type('{ctrl}/')
    cy.get('textarea').should('have.value', original)
    // a caret at the end of a line stays there
    cy.get('textarea').type('{movetoend}{ctrl}/X')
    cy.get('textarea').should('have.value', 'rw [h]\n  rw [g]\n\n-- rflX')
  })
})

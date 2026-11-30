/*
Tests of the text fields to enter proofs, in the frontend with the test game.
*/

const level = '/g/test/testgame/helloworld/1'

/** Opens level 1 with `mask`, recording the proofs sent to be checked in `checks` */
function openLevel(mask, checks) {
  cy.intercept('POST', '/api/lean/instances/*/check', req => {
    checks.push(req.body.tactics)
  }).as('check')
  cy.visit(level, {
    onBeforeLoad(win) {
      win.localStorage.setItem('mask', JSON.stringify(mask))
    },
  })
  // the empty proof, once Lean is ready
  cy.wait('@check', { requestTimeout: 60_000, responseTimeout: 60_000 })
}

describe('Raw mask', () => {
  it('checks the proof once typing pauses, not on every keystroke', () => {
    const checks = []
    openLevel('raw', checks)
    cy.get('textarea')
      .should('not.be.disabled')
      .then(() => checks.splice(0))
    cy.get('textarea').type('rw [h]', { delay: 30 })
    cy.wait('@check')
    // only the complete command, none of the partial ones like `rw [`
    cy.wrap(checks).should('deep.equal', [['rw [h]']])
  })

  it('checks right away when leaving the text field', () => {
    const checks = []
    openLevel('raw', checks)
    cy.get('textarea').then(() => checks.splice(0))
    cy.get('textarea').type('rw [g]', { delay: 0 }).blur()
    cy.wait('@check', { requestTimeout: 300 })
    cy.wrap(checks).should('deep.equal', [['rw [g]']])
  })
})

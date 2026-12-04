/*
Tests of the text fields to enter proofs: the raw mask and the input line of the
typewriter, in the frontend with the test game.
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

  it('keeps the indentation on a new line, deeper after `by`', () => {
    const checks = []
    openLevel('raw', checks)
    cy.get('textarea').type('have : 1 = 1 := by{enter}rfl{enter}')
    cy.get('textarea').should('have.value', 'have : 1 = 1 := by\n  rfl\n  ')
  })
})

describe('Raw mask gutter', () => {
  it('numbers the lines and marks the line of an error', () => {
    const checks = []
    openLevel('raw', checks)
    cy.get('textarea').type('rw [h]{enter}{enter}rw [nope]').blur()
    cy.get('[data-line-number]').should('have.length', 3)
    cy.get('[data-line-number="3"]').should('have.attr', 'data-mark', 'error')
    cy.get('[data-line-number="1"]').should('not.have.attr', 'data-mark')
  })

  it('underlines an error from the column Lean reported', () => {
    const checks = []
    openLevel('raw', checks)
    cy.get('textarea').type('rw [nope]').blur()
    cy.get('[data-line-number="1"]').should('have.attr', 'data-mark', 'error')
    // from `nope` on, not from 2 columns later: the server indents the tactics
    cy.get('[class*="decoration-wavy"]').then($spans => {
      expect($spans.text()).to.equal('nope]')
    })
  })

  it('comments and uncomments the selected lines with Ctrl+/', () => {
    const checks = []
    openLevel('raw', checks)
    // an indented line, and an empty one: Enter keeps the indentation, which is removed
    cy.get('textarea').type(
      'rw [h]{enter}  rw [g]{enter}{backspace}{backspace}{enter}rfl',
    )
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

  it('wraps the highlighted copy exactly like the text field', () => {
    const checks = []
    openLevel('raw', checks)
    const long = 'rw [h] '.repeat(40)
    cy.get('textarea').type(`${long}{enter}rfl`, { delay: 0 })
    cy.get('textarea').then($textarea => {
      const textarea = $textarea[0]
      const copy = textarea.previousElementSibling
      // the long line wraps, and both layers have the same height
      expect(textarea.scrollHeight).to.be.greaterThan(80)
      expect(copy.getBoundingClientRect().height).to.be.closeTo(
        textarea.getBoundingClientRect().height,
        1,
      )
    })
  })
})

describe('Typewriter input', () => {
  it('starts an indented new line with Shift+Enter and Ctrl+Enter', () => {
    const checks = []
    openLevel('typewriter', checks)
    cy.get('form textarea').should('not.be.disabled')
    cy.get('form textarea').type('have : 1 = 1 := by{shift+enter}')
    cy.get('form textarea').should('have.value', 'have : 1 = 1 := by\n  ')
    cy.get('form textarea').type('rfl{ctrl+enter}')
    cy.get('form textarea').should(
      'have.value',
      'have : 1 = 1 := by\n  rfl\n  ',
    )
    // nothing was submitted
    cy.wrap(checks).should('have.length', 1)
  })
})

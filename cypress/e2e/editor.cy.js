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

/** Moves the pointer over the first text with the `data-name` `name`, under the text field */
function hoverName(name) {
  return cy
    .get(`[data-name="${name}"]`)
    .first()
    .then($span => {
      const rect = $span[0].getBoundingClientRect()
      cy.get('textarea').trigger('mousemove', {
        force: true,
        clientX: rect.left + rect.width / 2,
        clientY: rect.top + rect.height / 2,
      })
    })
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

  it('underlines exactly the part of the error and shows it on hover', () => {
    const checks = []
    openLevel('raw', checks)
    cy.get('textarea').type('rw [h]{enter}{enter}rw [nope]').blur()
    cy.get('[data-line-number="3"]').should('have.attr', 'data-mark', 'error')
    // the range of the message, not the rest of the line
    cy.get('[data-diag-line="2"]').then($spans => {
      expect($spans.text()).to.equal('nope')
    })
    cy.get('[data-diag-tooltip]').should('not.exist')
    // the text field covers the underlined text, so move the pointer over it by position
    cy.get('[data-diag-line="2"]')
      .first()
      .then($span => {
        const rect = $span[0].getBoundingClientRect()
        cy.get('textarea').trigger('mousemove', {
          force: true,
          clientX: rect.left + rect.width / 2,
          clientY: rect.top + rect.height / 2,
        })
      })
    cy.get('[data-diag-tooltip]').should('contain.text', 'error')
    cy.get('[data-diag-tooltip]').should('contain.text', 'nope')
    // gone when the pointer leaves
    cy.get('textarea').parent().trigger('mouseleave')
    cy.get('[data-diag-tooltip]').should('not.exist')
  })

  it('highlights the other occurrences of the selected name', () => {
    const checks = []
    openLevel('raw', checks)
    cy.get('textarea').type('rw [h]{enter}rw [g, h]')
    cy.get('[data-occurrence]').should('not.exist')
    // select the first `h`
    cy.get('textarea').then($textarea => {
      $textarea[0].setSelectionRange(4, 5)
      $textarea[0].dispatchEvent(new Event('select'))
    })
    cy.get('[data-occurrence]').should('have.length', 2)
    cy.get('[data-occurrence]').each($span => {
      expect($span.text()).to.equal('h')
    })
    // `rw` is not selected, and a selection of several words is not a name
    cy.get('textarea').then($textarea => {
      $textarea[0].setSelectionRange(0, 6)
      $textarea[0].dispatchEvent(new Event('select'))
    })
    cy.get('[data-occurrence]').should('not.exist')
  })

  it('shows the documentation of a tactic on hover', () => {
    const checks = []
    openLevel('raw', checks)
    cy.get('textarea').type('rw [h]{enter}notatactic [h]')
    // the check replaces the marks, which resets the hover, so let it finish
    cy.get('textarea').blur()
    cy.wait('@check')
    cy.get('[data-line-number="2"]').should('exist')
    cy.get('[data-tactic="rw"]')
      .first()
      .then($span => {
        const rect = $span[0].getBoundingClientRect()
        cy.get('textarea').trigger('mousemove', {
          force: true,
          clientX: rect.left + rect.width / 2,
          clientY: rect.top + rect.height / 2,
        })
      })
    cy.get('[data-diag-tooltip]').should(
      'contain.text',
      'To change the goal using equalities.',
    )
    // an identifier which is not a tactic of the game has no tooltip
    cy.get('[data-tactic="notatactic"]').then($span => {
      const rect = $span[0].getBoundingClientRect()
      cy.get('textarea').trigger('mousemove', {
        force: true,
        clientX: rect.left + rect.width / 2,
        clientY: rect.top + rect.height / 2,
      })
    })
    cy.get('[data-diag-tooltip]').should('not.be.visible')
  })

  it('shows the documentation of a theorem on hover, not of a hypothesis', () => {
    const checks = []
    openLevel('raw', checks)
    cy.get('textarea').type('rw [Nat.add_comm, h]')
    cy.get('textarea').blur()
    cy.wait('@check')
    cy.get('[data-line-number="1"]').should('exist')
    hoverName('Nat.add_comm')
    cy.get('[data-diag-tooltip]').should('contain.text', 'Commutativity on')
    // `h` is a hypothesis, which has no documentation
    hoverName('h')
    cy.get('[data-diag-tooltip]').should('not.be.visible')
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

describe('Inventory search', () => {
  it('filters the items of all tabs by keywords and opens their documentation', () => {
    const checks = []
    openLevel('raw', checks)
    cy.get('input[aria-label="Search theorems, tactics, definitions"]').as(
      'search',
    )
    // a theorem and a definition match `add`, the `rw` tactic does not
    cy.get('@search').type('add')
    cy.get('[data-search-results]').within(() => {
      cy.contains('add_comm').should('exist')
      // the definition `Add`, which is shown as `+`, matches by its name
      cy.contains('Definitions (1)').should('exist')
      cy.contains('rw').should('not.exist')
    })
    // every word has to match
    cy.get('@search').type(' comm')
    cy.get('[data-search-results]').within(() => {
      cy.contains('add_comm').should('exist')
      cy.contains('Definitions (').should('not.exist')
    })
    // the documentation is that of the item, although it is not in the current tab
    cy.get('[data-search-results]').contains('add_comm').click()
    cy.contains('Commutativity on')
    cy.get('button[aria-label="Close"]:visible').first().click()
    cy.get('@search').type('{esc}').should('have.value', '')
    cy.get('[data-search-results]').should('not.exist')
    cy.get('@search').type('zzzz')
    cy.contains('Nothing found')
  })
})

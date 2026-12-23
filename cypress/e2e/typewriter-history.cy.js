/*
Shift+↑/↓ in the typewriter's input line browse the earlier commands, like in a shell.
*/

const LEAN_TIMEOUT = 120_000

const input = options =>
  cy.get('textarea[aria-label="Enter a tactic"]', options)

/** Enters `command` and waits until it worked, i.e. the input line is cleared */
function run(command) {
  input({ timeout: LEAN_TIMEOUT })
    .should('not.be.disabled')
    .type(`${command}{enter}`)
  input({ timeout: LEAN_TIMEOUT })
    .should('not.be.disabled')
    .and('have.value', '')
}

describe('Typewriter history', () => {
  it('browses the earlier commands with Shift+↑/↓', () => {
    cy.visit('/g/test/testgame/helloworld/1')
    run('skip')
    run('rw [h]')

    input().type('draft')
    cy.contains('History').should('not.exist')

    input().type('{shift}{uparrow}')
    input().should('have.value', 'rw [h]')
    cy.contains('History').parent().should('contain.text', '1/2')

    input().type('{shift}{uparrow}')
    input().should('have.value', 'skip')
    cy.contains('History').parent().should('contain.text', '2/2')

    // stays at the oldest command
    input().type('{shift}{uparrow}')
    input().should('have.value', 'skip')

    input().type('{shift}{downarrow}')
    input().should('have.value', 'rw [h]')

    // past the newest command, the text from before browsing is back
    input().type('{shift}{downarrow}')
    input().should('have.value', 'draft')
    cy.contains('History').should('not.exist')
  })

  it('stops browsing when the shown command is edited', () => {
    cy.visit('/g/test/testgame/helloworld/1')
    run('skip')

    input().type('{shift}{uparrow}')
    input().should('have.value', 'skip')
    cy.contains('History').should('exist')

    input().type(' ')
    cy.contains('History').should('not.exist')
  })

  it('browses the earlier commands when editing an earlier step', () => {
    cy.visit('/g/test/testgame/helloworld/1')
    run('skip')
    run('rw [h]')

    // the first step is not the current one, so it is edited in place
    cy.get('button[aria-label="Retry"]').first().click()
    // oxlint-disable-next-line unicorn/consistent-function-scoping
    const editor = () =>
      cy
        .get('textarea')
        .not('[aria-label="Enter a tactic"]')
        .should('be.focused')
    editor().should('have.value', 'skip')

    editor().type('{shift}{uparrow}')
    editor().should('have.value', 'rw [h]')
    cy.contains('History').parent().should('contain.text', '1/2')

    editor().type('{shift}{uparrow}')
    editor().should('have.value', 'skip')
    cy.contains('History').parent().should('contain.text', '2/2')

    editor().type('{shift}{downarrow}{shift}{downarrow}')
    editor().should('have.value', 'skip')
    cy.contains('History').should('not.exist')
  })

  it('keeps the history when reloading the page', () => {
    cy.visit('/g/test/testgame/helloworld/1')
    run('skip')
    cy.reload()

    input({ timeout: LEAN_TIMEOUT })
      .should('not.be.disabled')
      .type('{shift}{uparrow}')
    input().should('have.value', 'skip')
  })

  it('leaves plain ↑ to the step navigation', () => {
    cy.visit('/g/test/testgame/helloworld/1')
    run('skip')

    input().type('draft{uparrow}')
    input().should('have.value', 'draft').and('not.be.focused')
  })
})

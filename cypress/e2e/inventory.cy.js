/*
Tests of the inventory in the frontend with the test game: searching it.
*/

const level = '/g/test/testgame/helloworld/1'

describe('Inventory search', () => {
  it('filters the items of all tabs by keywords and opens their documentation', () => {
    cy.visit(level)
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
    cy.get('[data-search-results]')
      .contains('add_comm')
      .parents('div')
      .first()
      .find('button[aria-label="Click to open documentation"]')
      .click()
    cy.contains('Commutativity on')
    cy.get('button[aria-label="Close"]:visible').first().click()
    cy.get('@search').type('{esc}').should('have.value', '')
    cy.get('[data-search-results]').should('not.exist')
    cy.get('@search').type('zzzz')
    cy.contains('Nothing found')
  })
})

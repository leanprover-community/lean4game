# Contributing

Translations, bug fixes and smaller contributions are very welcome!

For larger changes or new features, please discuss them first in an issue.

This ensures that a feature aligns with the
overall vision we have for the future of the project and helps us coordinate.

For example, it might be necessary to weigh an
increased maintenance burden against the gains from a new feature.

## Setup

- The documentation is all linked from `README.md` and is located under `doc/`. See in particular [Development](./doc/development.md).

## Coding Process

- Backend changes, in particular to the server API endpoints, should have tests in `cypress/e2e/headless.cy.js`.
- Frontend changes, do not need cypress tests. Integration tests (frontend + backend) can be useful,
  and are best done as an isolated PR focussing only on tests. Then, the tests should focus on the entirety
  of a feature.
  Frontend tests alongside a bug fix or smaller change
  (especially when the tests are AI-generated) usually add little to no value.

## Code Quality

- Code quality and maintainability is very important.
  Prefer code understandability where possible, even if this means making slightly simplified assumptions.
- New dependencies should be considered carefully before adding them. Are they actively maintained?
  Are they easy to use?
- check `npm run lint` and `npm run fmt`.

### Comments & documentation

- Functions and fields should have short docstrings, since they appear on hover in VSCode Docstrings
  should give a short overview of the item, not explain every special case.
- Only use comments where something unexpected happens or something needs special attention
- Use `// TODO:` or `-- TODO:` to mark places which need to be addressed later.

### Typescript

Patterns to avoid:

- `export default`, unless necessary, e.g. in config files or for lazy-loading.
- `const f = () => {}`; use `function f() {}` instead and prefer functional React-components.

## Commits

- Ensure that files, in particular the deployment configurations `server/config.json` and `ecosystem.config.cjs`,
  do not contain any personal information.

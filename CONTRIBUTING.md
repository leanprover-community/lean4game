# Contributing

Bug fixes and smaller contributions are very welcome!

For larger features, please discuss them first in an issue. This insures that a feature aligns with the
overall vision we have for the future of the project. In particular, this allows for weighing
increased maintainability burden against the usefullness of a new feature.

## Setup

- The documentation is all linked from `README.md` and is located under `doc/`. See in particular [Development](./doc/development.md).

## Coding Process

- Backend changes, in particular to the server API endpoints, should have tests in `cypress/e2e/headless.cy.js`.
- Frontend changes, do not need cypress tests.

## Code Quality

- Code quality and maintainability is very important. Prefer code understandability where possible.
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

- in particular, ensure `server/config.json` and `ecosystem.config.cjs` do not contain any personal information.
  (These are config files which a deployment then overrides)

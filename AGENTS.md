# AGENTS.md

All documentation is linked from `README.md`. Make sure to read it. In particular:

- [CONTRIBUTING.md](./CONTRIBUTING.md)
- [./doc/development.md](./doc/development.md)

## What agents should **not** do:

- do not add frontend tests alongside implementing new feature of bug fix. Only write frontend integration tests
  as a separate task which focusses on testing.
- do not add comments. Comments are expected to be written manually
- do not add any agent as `Co-authored-by` to any commit or PR description. You can mention the agent involvement
  in free-text form in the commit description.

## What agents should do:

- Follow the instructions from [CONTRIBUTING.md](./CONTRIBUTING.md)
- For non-trivial changes, suggest to create an issue with a detailed analysis over a PR first: It's more useful
  to get a short and clear description of a problem rather than an AI-generated PR. It's cheap for
  anybody to recreate such a PR with agentic tools, but the careful, deep analysis of a problem is what's adding
  value.

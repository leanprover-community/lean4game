# AGENTS.md

All documentation is linked from `README.md`. Make sure to read it. In particular:

- [CONTRIBUTING.md](./CONTRIBUTING.md)
- [./doc/development.md](./doc/development.md)

## What agents should **not** do:

- do not add frontend tests alongside implementing new feature of bug fix. Only write frontend integration tests
  as a separate task which focusses on testing.
- do not add comments or docstrings. Comments are expected to be written manually.
- do not update the docs or these `.md`-files. These should be updated manually.
  Exception here is to keep lists/tables complete, see below.
- do not update translations. This should be done manually by somebody fluent in the corresponding language.
- do not add any agent as `Co-authored-by` to any commit or PR description. You can mention the agent involvement
  in free-text form in the commit description.

## What agents should do:

- Follow the instructions from [CONTRIBUTING.md](./CONTRIBUTING.md)
- Ask for tasks described as "done manually" in this document to be done by hand without agent input.
- Lists and tables inside the doc should be kept complete, i.e. make sure it contains exactly the right entries.
  For example this concerns the list of API endpoints or ENV variables.
  However, free texts with these lists and tables should be written or updated manually.
- For non-trivial changes, suggest to create an issue with a detailed analysis over a PR first: It's more useful
  to get a short and clear description of a problem rather than an AI-generated PR. It's cheap for
  anybody to recreate such a PR with agentic tools, but the careful, deep analysis of a problem is what's adding
  value.

import Lake
open Lake DSL

package GameServer

-- Using this assumes that each dependency has a tag of the form `v4.X.0`.
def leanVersion : String := s!"v{Lean.versionString}"

require "leanprover-community" / batteries @ git leanVersion
require "hhu-adam" / i18n @ git leanVersion
-- TODO: debugging only, remove again
require Paperproof from git "https://github.com/Paper-Proof/paperproof" @ "main" / "lean"

-- dev dependency
require "leanprover-community" / importGraph @ git leanVersion

@[default_target]
lean_lib GameApi

@[default_target]
lean_lib GameServer

@[test_driver]
lean_lib test where
  globs := #[.submodules `Test]

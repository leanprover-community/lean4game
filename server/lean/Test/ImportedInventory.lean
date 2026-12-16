import GameApi
import GameServer.Runner

open Lean GameServer

/-! Which inventory items count as imported by a module, see `isImported` -/

/-- Whether the inventory items `items` are imported by the module `GameApi.Tactic.Hint` -/
def importedByHint (items : List (Name × InventoryType)) : CoreM (List Bool) := do
  let env ← getEnv
  let some modules := importClosure? env `GameApi.Tactic.Hint
    | throwError "`GameApi.Tactic.Hint` is not imported"
  return items.map fun (name, type) => isImported env modules name type

/-- info: [true, true, false, true, true, false, true, false] -/
#guard_msgs in
#eval importedByHint [
  (`Nat.add_comm, .Theorem), -- from `Init`
  (`GameServer.Tactic.Hint, .Definition), -- from the module itself
  (`GameServer.findForbiddenTactics, .Definition), -- from `GameServer.Runner`
  (`rfl, .Tactic), -- from `Init`
  (`Hint, .Tactic), -- from the module itself
  (`Branch, .Tactic), -- from `GameApi.Tactic.Branch`
  (`unknown_tactic, .Tactic), -- no syntax: counts as imported
  (`GameServer.Tactic.Branch, .Definition)] -- from `GameApi.Tactic.Branch`

/-- info: true -/
#guard_msgs in
#eval return (importClosure? (← getEnv) (← getEnv).mainModule).isNone

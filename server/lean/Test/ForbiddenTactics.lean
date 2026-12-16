import GameApi
import GameServer.Runner

/-!
Test which tactics `Runner` reports as forbidden. The samples are taken from the proofs
in NNG4 and Robo, restricted to tactics available in core Lean.

Most tests use difficulty 1 and only look at the warnings, so that errors from
elaborating the (often incorrect) proofs are ignored.
-/

set_option linter.all false

Game "TestForbidden"
World "W"

/-- doc -/ TacticDoc rw
/-- doc -/ TacticDoc rfl
/-- doc -/ TacticDoc exact
/-- doc -/ TacticDoc «have»
/-- doc -/ TacticDoc intro
/-- doc -/ TacticDoc apply

Level 1
Statement (x y : Nat) (h : x = 2) (g : y = 4) : x + x = y := by
  rw [h, g]
NewTactic rw rfl
NewHiddenTactic simp

Level 2
Statement (x : Nat) (h : x = 2) : x = 2 := by
  exact h
NewTactic exact «have»
NewHiddenTactic grind

Level 3
Statement (x : Nat) (h : x = 2) : x = 2 := by
  apply h
NewTactic intro apply
NewHiddenTactic «exact?»
DisabledTactic rw

/-- doc -/ TheoremDoc my_thm as "my_thm" in "Nat"
/-- doc -/ DefinitionDoc my_def as "my_def"

Level 4
Statement my_thm (n : Nat) : n + 0 = n := by
  exact Nat.add_zero n

Level 5
Statement my_def : Nat → Nat := by
  exact fun n => n

MakeGame

/-! ## Availability -/

/--
warning: The tactic 'omega' is not available in this game!
---
warning: You have not unlocked the tactic 'exact' yet!
---
warning: You have not unlocked the tactic 'grind' yet!
-/
#guard_msgs (warning, drop all) in
Runner "TestForbidden" "W" 1 (difficulty := 1) (inventory := []) := by
  omega
  exact h
  grind

-- unlocked by the inventory
#guard_msgs (warning, drop all) in
Runner "TestForbidden" "W" 1 (difficulty := 1) (inventory := ["exact", "grind"]) := by
  exact h
  grind

-- unlocked in a previous level, also if hidden
#guard_msgs (warning, drop all) in
Runner "TestForbidden" "W" 2 (difficulty := 1) (inventory := []) := by
  rw [h]
  exact h
  grind

/-- warning: The tactic 'rw' is disabled in this level! -/
#guard_msgs (warning) in
Runner "TestForbidden" "W" 3 (difficulty := 1) (inventory := ["rw"]) := by
  rw [h]

/-! ## Difficulty -/

#guard_msgs in
Runner "TestForbidden" "W" 1 (difficulty := 0) (inventory := []) := by
  rw [g] <;> omega

/-- warning: The tactic 'omega' is not available in this game! -/
#guard_msgs in
Runner "TestForbidden" "W" 1 (difficulty := 1) (inventory := []) := by
  rw [g] <;> omega

/-- error: The tactic 'omega' is not available in this game! -/
#guard_msgs in
Runner "TestForbidden" "W" 1 (difficulty := 2) (inventory := []) := by
  rw [g] <;> omega

/-! ## Keywords and modifiers

Words like `at`, `only`, `generalizing`, `with` or `using` are not tactics.
-/

/--
warning: The tactic 'induction' is not available in this game!
---
warning: The tactic 'induction' is not available in this game!
---
warning: The tactic 'cases' is not available in this game!
---
warning: The tactic 'rcases' is not available in this game!
---
warning: The tactic 'obtain' is not available in this game!
---
warning: The tactic 'by_cases' is not available in this game!
---
warning: The tactic 'simpa' is not available in this game!
---
warning: The tactic 'suffices' is not available in this game!
---
warning: You have not unlocked the tactic 'exact' yet!
---
warning: The tactic 'decide' is not available in this game!
-/
#guard_msgs (warning, drop all) in
Runner "TestForbidden" "W" 1 (difficulty := 1) (inventory := []) := by
  rw [h] at g ⊢
  rw [← g] at h
  simp only [h] at *
  simp [h, g] at h g ⊢
  simp +arith
  induction x generalizing y
  induction x with
    | zero => rfl
    | succ n ih => rw [ih]
  cases h with
    | refl => rfl
  rcases h with ⟨a, b⟩ | c
  obtain ⟨a, b⟩ := h
  by_cases hx : x = 2
  simpa using h
  suffices hx : x = 2 by rfl
  exact fun z => z
  decide +kernel

/-! ## Symbols and always allowed tactics -/

#guard_msgs (warning, drop all) in
Runner "TestForbidden" "W" 1 (difficulty := 1) (inventory := []) := by
  · rfl
  rw [g] <;> rfl
  skip
  clear g
  if hx : x = 2 then rfl else rfl

/-! ## Nested tactics -/

/--
warning: You have not unlocked the tactic 'have' yet!
---
warning: The tactic 'omega' is not available in this game!
---
warning: You have not unlocked the tactic 'exact' yet!
---
warning: The tactic 'decide' is not available in this game!
---
warning: The tactic 'omega' is not available in this game!
---
warning: The tactic 'omega' is not available in this game!
---
warning: The tactic 'try' is not available in this game!
---
warning: You have not unlocked the tactic 'exact?' yet!
---
warning: The tactic 'repeat' is not available in this game!
---
warning: The tactic 'first' is not available in this game!
---
warning: The tactic 'trivial' is not available in this game!
---
warning: The tactic 'all_goals' is not available in this game!
---
warning: The tactic 'constructor' is not available in this game!
---
warning: The tactic 'calc' is not available in this game!
---
warning: The tactic 'conv' is not available in this game!
-/
#guard_msgs (warning, drop all) in
Runner "TestForbidden" "W" 1 (difficulty := 1) (inventory := []) := by
  have k : x = 2 := by omega
  exact (by decide)
  rw [show x = 2 by omega]
  if hx : x = 2 then omega else rfl
  try exact?
  repeat rw [h]
  first | rfl | trivial
  all_goals constructor
  calc x + x = 2 + 2 := by rw [h]
    _ = y := by rw [g]
  conv => lhs; rw [h]

/-! ## Variants

Variants like `simp?` or `exact?` are separate tactics, which need to be listed explicitly.
-/

/--
warning: The tactic 'simp?' is not available in this game!
---
warning: The tactic 'simp?' is not available in this game!
---
warning: The tactic 'simp!' is not available in this game!
---
warning: The tactic 'simp_all' is not available in this game!
---
warning: The tactic 'simpa?' is not available in this game!
---
warning: The tactic 'dsimp' is not available in this game!
---
warning: The tactic 'rw?' is not available in this game!
-/
#guard_msgs (warning, drop all) in
Runner "TestForbidden" "W" 1 (difficulty := 1) (inventory := []) := by
  simp?
  simp? [h] at g
  simp!
  simp_all
  simpa? using h
  dsimp only
  rw?

/--
warning: The tactic 'apply?' is not available in this game!
---
warning: You have not unlocked the tactic 'exact?' yet!
-/
#guard_msgs (warning, drop all) in
Runner "TestForbidden" "W" 2 (difficulty := 1) (inventory := []) := by
  apply?
  exact?

-- `exact?` is listed in level 3
#guard_msgs (warning, drop all) in
Runner "TestForbidden" "W" 3 (difficulty := 1) (inventory := []) := by
  exact?

#guard_msgs (warning, drop all) in
Runner "TestForbidden" "W" 1 (difficulty := 1) (inventory := ["exact?"]) := by
  exact?

/-! ## The statement of the level itself -/

open Lean Elab Command GameServer

/-- error: Structural recursion: you can't use 'my_thm' to prove itself! -/
#guard_msgs (error, drop all) in
Runner "TestForbidden" "W" 4 (difficulty := 0) (inventory := []) := by
  exact my_thm n

/-- error: Structural recursion: you can't use 'my_def' to prove itself! -/
#guard_msgs (error, drop all) in
Runner "TestForbidden" "W" 5 (difficulty := 0) (inventory := []) := by
  exact my_def

/-- info: [true, true, false] -/
#guard_msgs in
#eval show CommandElabM Unit from do
  let disabled (levelId : Nat) (type : InventoryType) (name : Name) : CommandElabM Bool := do
    let some level ← getLevel? ⟨← getCurGameId, `W, levelId⟩
      | throwError "level {levelId} not found"
    let some tile := (level.getInventory type).tiles.find? (·.name == name)
      | throwError "{name} not in the inventory of level {levelId}"
    return tile.disabled
  logInfo m!"{[← disabled 4 .Theorem `my_thm, ← disabled 5 .Definition `my_def,
    ← disabled 5 .Theorem `my_thm]}"

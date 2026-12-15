module

public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.Intro

/-!
# `let_intros` Tactic

`let_intros` is a weaker form of `intros` aimed to only introduce `let` statements,
but not for example `∀`-binders.
-/

namespace GameServer

open Lean Meta Elab Tactic

/-- Number of leading `let`/`have` binders of `e` (`have` is `letE` with `nondep := true`). -/
private meta def letIntrosSize : Expr → Nat
  | .letE _ _ _ b _ => letIntrosSize b + 1
  | .mdata _ b      => letIntrosSize b
  | _               => 0

/--
`let_intros` introduces all `let`/`have` statements at the head of the goal,
keeping their original names (no inaccessible `f✝`). It stops at the first
binder that is not a `let`/`have` (e.g. a `∀`), and does nothing if there is none.
-/
syntax (name := letIntros) "let_intros" : tactic

@[tactic letIntros] public meta def evalLetIntros : Tactic := fun _ =>
  liftMetaTactic fun g => do
    let n := letIntrosSize (← instantiateMVars (← g.getType))
    let (_, g) ← g.introNP n
    return [g]

module

/-!
# `let_intros` Tactic

`let_intros` is a weaker form of `intros` aimed to only introduce `let` statements,
but not for example `∀`-binders.
-/

namespace GameServer

/--
`let_intros` introduces all `let`/`have` statements preceding the goal,
keeping their original names (no innaccessible `f✝`).

See `Lean.Meta.ExtractLetsConfig` for the config options
-/
macro "let_intros" : tactic =>
  `(tactic| extract_lets -descend -merge +preserveBinderNames)

import Lean
import GameApi.SaveData
import GameApi.Tactic.LetIntros
import GameApi.Helpers.DeclSig

namespace GameServer

open Lean Meta Elab Command


-- TODO: use HashSet for allowed tactics?
/--
Find all tactics and theorems in syntax object that are forbidden in the current level,
taking into account the player's `inventory`.
-/
partial def findForbiddenTactics
    (levelId : LevelId) (inventory : List String) (difficulty : Nat) (stx : Syntax) : CommandElabM Unit := do
  let levelInfo ← loadLevelData "." levelId.world levelId.level
  match stx with
  | .missing | .atom .. => return ()
  | .node _info _kind args =>
    if let some val := getTacticName? (← getEnv) stx then
      match levelInfo.tactics.find? (·.name.toString == val) with
      | none =>
        -- Tactic will never be introduced in the game.
        match inventory.find? (· == val) with
        | some _ =>
          -- Tactic is in the inventory, allow it.
          -- Note: This case shouldn't be possible...
          pure ()
        | none =>
          -- Tactic is not in the inventory.
          addMessageByDifficulty stx[0] s!"The tactic '{val}' is not available in this game!"
      | some tac =>
        -- Tactic is introduced at some point in the game.
        if tac.disabled then
          -- Tactic is disabled in this level.
          addMessageByDifficulty stx[0] s!"The tactic '{val}' is disabled in this level!"
        else if tac.locked then
          match inventory.find? (· == val) with
          | none =>
            -- Tactic is marked as locked and not in the inventory.
            addMessageByDifficulty stx[0] s!"You have not unlocked the tactic '{val}' yet!"
          | some _ =>
            -- Tactic is in the inventory, allow it.
            pure ()
    -- Go inside a node.
    for arg in args do
      findForbiddenTactics levelId inventory difficulty arg
  | .ident _ _rawVal val _preresolved =>
    -- Try to resolve the name
    let ns ←
      try resolveGlobalConst (mkIdent val)
      -- Catch "unknown constant" error
      catch | _ => pure []
    for n in ns do
      if some n = levelInfo.statementName then
        -- Forbid the theorem or definition we are proving currently
        logErrorAt stx m!"Structural recursion: you can't use '{n}' to prove itself!"
      let some (.thmInfo ..) := (← getEnv).find? n
        -- Not a theorem, no checks needed.
        | return ()
      let theoremsAndDefs := levelInfo.theorems ++ levelInfo.definitions
      match theoremsAndDefs.find? (·.name == n) with
      | none =>
        -- Theorem will never be introduced in this game
        addMessageByDifficulty stx s!"The theorem/definition '{n}' is not available in this game!"
      | some thm =>
        -- Theorem is introduced at some point in the game.
        if thm.disabled then
          -- Theorem is disabled in this level.
          addMessageByDifficulty stx s!"The theorem/definition '{n}' is disabled in this level!"
        else if thm.locked then
          match inventory.find? (· == n.toString) with
          | none =>
            -- Theorem is still locked.
            addMessageByDifficulty stx s!"You have not unlocked the theorem/definition '{n}' yet!"
          | some _ =>
            -- Theorem is in the inventory, allow it.
            pure ()

where addMessageByDifficulty (ref : Syntax) (s : MessageData) :=
  -- Send nothing/warnings/errors depending on difficulty.
  if difficulty > 0 then
    logAt ref s (if difficulty > 1 then .error else .warning)
  else pure ()

-- TODO(Alex): Use config parser?
-- TODO(Alex): Ensure Runner is the last command in the file
/-- Run a game level -/
elab "Runner" gameId:str worldId:str levelId:num
 "(" &"difficulty" ":=" difficulty:num ")"
 "(" &"inventory" ":=" "[" inventory:str,* "]" ")" ":=" byStx:&"by"
 tacticStx:tacticSeq ? : command => do

  let levelId := {game := gameId.getString, world := worldId.getString, level := levelId.getNat}
  let difficulty := difficulty.getNat
  let inventory := inventory.getElems.map (·.getString) |>.toList

  let some level ← getLevel? levelId
    | logError m!"Level not found: {levelId}"

  -- use open namespaces and options as in the level file
  let scope := { level.scope with
    varDecls := level.scope.varDecls.map (⟨·.raw.rewriteBottomUp fun stx => stx.setInfo .none⟩)
    attrs :=  level.scope.attrs.map (⟨·.raw.rewriteBottomUp fun stx => stx.setInfo .none⟩)
  }
  Elab.Command.withScope (fun _ => scope) do
    for od in scope.openDecls do
      let .simple ns _ := od
        | pure ()
      activateScoped ns
    activateScoped scope.currNamespace

    -- Position before first tactic and any prepended whitespace
    let startPos := byStx.getTailInfo.getRange?.getD (Lean.Syntax.Range.mk 0 0) |>.stop

    -- Position behind the last tactic, including trailing whitespace and comments
    let trailingEnd := (tacticStx.map TSyntax.raw).getD byStx
      |>.getTailInfo |>.getRangeWithTrailing? |>.getD (Lean.Syntax.Range.mk 0 0) |>.stop

    -- Position of the first tactic
    let firstPos := (tacticStx.bind (·.raw.getPos?)).getD trailingEnd

    -- Insert invisible `skip`
    let skip := Syntax.node (.original default startPos default firstPos)
      ``Lean.Parser.Tactic.skip #[]

    let tacticStx : Array (TSyntax `tactic) ← (do
      match tacticStx with
      | some ⟨tacticStx⟩ =>
        -- Check for forbidden tactics
        findForbiddenTactics levelId inventory difficulty tacticStx
        return #[⟨skip⟩] ++ tacticStx.getArgs.map (⟨.⟩)
      | none =>
        -- empty tactic sequence
        return #[⟨skip⟩]
    )

    -- Adjust endPos to be one character earlier (probably the end of file character?)
    let endPos := ⟨trailingEnd.byteIdx-1⟩

    -- Insert final `done` command to display unsolved goal error in the end
    let done := Syntax.node (.synthetic endPos endPos) ``Lean.Parser.Tactic.done #[]
    let tacticStx := tacticStx ++ #[⟨done⟩]

    let tacticStx := ← `(Lean.Parser.Tactic.tacticSeq| $[$(tacticStx)]*)

    let goal := ⟨level.goal.raw.rewriteBottomUp fun stx => stx.setInfo .none⟩

    let isProp := level.isProp
    let optDeclSig := declSig.toOptDeclSig goal


    -- Run the proof
    let thmStatement ← match isProp with
    | true => `(command| theorem the_theorem $(goal) := by {let_intros; $(⟨level.preamble⟩); $(⟨tacticStx⟩)} )
    | false => `(command| def the_theorem $(optDeclSig) := by {let_intros; $(⟨level.preamble⟩); $(⟨tacticStx⟩)} )

    elabCommand thmStatement

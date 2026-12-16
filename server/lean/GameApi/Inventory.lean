import GameApi.Tactic.Branch
import GameApi.Tactic.Hint

namespace GameServer

open Lean Elab Command

/-- Copied from `Mathlib.Tactic.HelpCmd`.

TODO: the original source is now in Batteries: see `licenses/LICENSE_BATTERIES_APACHE`
and `licenses/LICENSE_MATHLIB4_APACHE`

Gets the initial string token in a parser description. For example, for a declaration like
`syntax "bla" "baz" term : tactic`, it returns `some "bla"`. Returns `none` for syntax declarations
that don't start with a string constant. -/
partial def getHeadTk (e : Expr) : Option String :=
  match (Expr.withApp e λ e a => (e.constName?.getD Name.anonymous, a)) with
  | (``ParserDescr.node, #[_, _, p]) => getHeadTk p
  | (``ParserDescr.unary, #[.app _ (.lit (.strVal "withPosition")), p]) => getHeadTk p
  | (``ParserDescr.unary, #[.app _ (.lit (.strVal "atomic")), p]) => getHeadTk p
  | (``ParserDescr.binary, #[.app _ (.lit (.strVal "andthen")), p, _]) => getHeadTk p
  | (``ParserDescr.nonReservedSymbol, #[.lit (.strVal tk), _]) => some tk
  | (``ParserDescr.symbol, #[.lit (.strVal tk)]) => some tk
  | (``Parser.withAntiquot, #[_, p]) => getHeadTk p
  | (``Parser.leadingNode, #[_, _, p]) => getHeadTk p
  | (``HAndThen.hAndThen, #[_, _, _, _, p, _]) => getHeadTk p
  | (``Parser.nonReservedSymbol, #[.lit (.strVal tk), _]) => some tk
  | (``Parser.symbol, #[.lit (.strVal tk)]) => some tk
  | _ => none

/-! ## Doc entries -/

/-- The syntax kinds of the tactic `name`, i.e. the ones starting with the token `name`.

Modified from `#help` in `Mathlib.Tactic.HelpCmd`

TODO: the original source is now in Batteries: see `licenses/LICENSE_BATTERIES_APACHE`
and `licenses/LICENSE_MATHLIB4_APACHE`
-/
def getTacticKinds (env : Environment) (name : String) : Array SyntaxNodeKind := Id.run do
  let some cat := (Parser.parserExtension.getState env).categories.find? `tactic
    | return #[]
  let mut kinds := #[]
  for (k, _) in cat.kinds do
    if let some tk := do getHeadTk (← (← env.find? k).value?) then
      if name == tk.trimAscii.copy then -- was `!name.isPrefixOf tk`
        kinds := kinds.push k
  return kinds

def getTacticDocstring (env : Environment) (name: Name) : CommandElabM (Option String) := do
  let name := name.toString (escape := false)

  let catName : Name := `tactic
  let catStx : Ident := mkIdent catName -- TODO
  let some _ := (Parser.parserExtension.getState env).categories.find? catName
    | throwErrorAt catStx "{catStx} is not a syntax category"
  liftTermElabM <| Term.addCategoryInfo catStx catName
  for k in getTacticKinds env name do
    if let some doc ← findDocString? env k then
      return doc

  logWarning <| m!"Could not find a docstring for tactic {name}, consider adding one " ++
    m!"using `TacticDoc {name} \"some doc\"`"
  return none

/-- Whether the declaration `name` is documented in the mathlib docs, i.e. comes from
mathlib or from Lean itself, unlike the declarations of the game -/
def isInMathlibDocs (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | none => false
  | some idx =>
    let root := (env.header.moduleNames[idx.toNat]?.getD .anonymous).getRoot
    [`Mathlib, `Batteries, `Init, `Std, `Lean, `ImportGraph, `Aesop, `Plausible, `Qq].contains root

/-- The module `module` and all modules it imports transitively, `none` if `env` does not
import `module`, e.g. because it is the current module -/
partial def importClosure? (env : Environment) (module : Name) : Option (Std.HashSet Name) :=
  env.getModuleIdx? module |>.map fun _ => go {} module
where
  go (acc : Std.HashSet Name) (module : Name) : Std.HashSet Name :=
    if acc.contains module then acc else
    let acc := acc.insert module
    match env.getModuleIdx? module with
    | none => acc
    | some idx =>
      let imports := env.header.moduleData[idx.toNat]?.map (·.imports) |>.getD #[]
      imports.foldl (fun acc i => go acc i.module) acc

/-- Whether the inventory item `name` is available with the imports `modules` of a level, see
`importClosure?`. It counts as available if its module cannot be determined. -/
def isImported (env : Environment) (modules : Std.HashSet Name) (name : Name) :
    InventoryType → Bool
  | .Tactic =>
    let kinds := getTacticKinds env (name.toString (escape := false))
    kinds.isEmpty || kinds.any (isIn ·)
  | _ => isIn name
where
  isIn (decl : Name) : Bool :=
    match env.getModuleIdxFor? decl with
    | none => true
    | some idx => modules.contains (env.header.moduleNames[idx.toNat]?.getD .anonymous)

/-- The link to the mathlib documentation of an inventory item, if it is documented there -/
def getMathlibDoc (env : Environment) (name : Name) : InventoryType → Option String
  | .Tactic =>
    let tactic := name.toString (escape := false)
    if (getTacticKinds env tactic).any (isInMathlibDocs env) then
      some s!"https://leanprover-community.github.io/mathlib4_docs/tactics.html#userName-{tactic}"
    else none
  | _ => if isInMathlibDocs env name then some (mathlibDocUrl name) else none

/-- Retrieve the docstring associated to an inventory item. For Tactics, this
is not guaranteed to work. -/
def getDocstring (env : Environment) (name : Name) (type : InventoryType) :
    CommandElabM (Option String) :=
  match type with
  -- for tactics it's a lookup following mathlib's `#help`. not guaranteed to be the correct one.
  | .Tactic => getTacticDocstring env name
  | .Theorem => findDocString? env name
  -- TODO: for definitions not implemented yet, does it work?
  | .Definition => findDocString? env name

/-- Checks if `inventoryTemplateExt` contains an entry with `(type, name)` and yields
a warning otherwise. If `template` is provided, it will add such an entry instead of yielding a
warning.

`ref` is the syntax piece. If `name` is not provided, it will use `ident.getId`.
I used this workaround, because I needed a new name (with correct namespace etc)
to be used, and I don't know how to create a new ident with same position but different name.
-/
def checkInventoryDoc (type : InventoryType) (ref : Ident) (name : Name := ref.getId)
    (template : Option String := none) : CommandElabM Unit := do
  -- note: `name` is an `Ident` (instead of `Name`) for the log messages.
  let env ← getEnv
  let n := name
  -- Find a key with matching `(type, name)`.
  match (inventoryTemplateExt.getState env).findIdx?
    (fun x => x.name == n && x.type == type) with
  -- Nothing to do if the entry exists
  | some _ => pure ()
  | none =>
    match template with
    -- Warn about missing documentation
    | none =>
      let docstring ← match (← getDocstring env name type) with
      | some ds =>
        logInfoAt ref (m!"Missing {type} documentation. Using existing docstring. " ++
        m!"Add {name}\nAdd `{(toString type).capitalize}Doc {name}` somewhere above this statement.")
        pure s!"*(lean docstring)*\\\n{ds}"
      | none =>
        logWarningAt ref (m!"Missing {type} documentation: {name}\nAdd `{(toString type).capitalize}Doc {name}` " ++
        m!"somewhere above this statement.")
        pure "(missing)"

      -- We just add a dummy entry
      modifyEnv (inventoryTemplateExt.addEntry · {
        type := type
        name := name
        category := if type == .Theorem then s!"{n.getPrefix}" else "📖︎"
        content := docstring})
    -- Add the default documentation
    | some s =>
      modifyEnv (inventoryTemplateExt.addEntry · {
        type := type
        name := name
        category := if type == .Theorem then s!"{n.getPrefix}" else "📖︎"
        content := s })
      logInfoAt ref (m!"Missing {type} documentation: {name}, used default (e.g. provided " ++
        m!"docstring) instead. If you want to write a different description, add " ++
        m!"`{(toString type).capitalize}Doc {name}` somewhere above this statement.")

/--
Find all unicode symbols used.

We exclude `·` as it is useful for game authors, but players should always work
with flat proofs.
 -/
partial def collectSymbols (stx : Syntax) (acc : Std.HashSet Char := {}) : Std.HashSet Char :=
  collectSymbolsAux acc stx
where
  collectSymbolsAux (acc : Std.HashSet Char) (stx : Syntax):=
    match stx with
    | .missing => acc
    | .node _ ``GameServer.Tactic.Hint _ => acc -- no symbols from hints
    | .node _ kind args => if kind == strLitKind then acc else args.foldl collectSymbolsAux acc
    | .atom _ val => addSymbols acc val
    | .ident _ rawVal _ _ => addSymbols acc rawVal.toString
  addSymbols (acc : Std.HashSet Char) (text : String) : Std.HashSet Char :=
    text.foldl (fun acc₂ c ↦
      if c.toNat < 128 || c.isWhitespace || c == '·' then acc₂ else acc₂.insert c) acc

/-- The symbols for the inventory's symbols tab, sorted by their code point -/
def sortedSymbols (symbols : Std.HashSet Char) : Array String :=
  symbols.toArray.qsort (·.toNat < ·.toNat) |>.map Char.toString

partial def collectUsedInventory (stx : Syntax) (acc : UsedInventory := {}) : CommandElabM UsedInventory := do
  match stx with
  | .missing => return acc
  | .node _info ``GameServer.Tactic.Branch _args => return acc
  | .node _info ``GameServer.Tactic.Hint _args => return acc
  | .atom .. => return acc
  | .node _info _kind args =>
    let acc := match getTacticName? (← getEnv) stx with
      | some val => {acc with tactics := acc.tactics.insert val}
      | none => acc
    return ← args.foldlM (fun acc arg => collectUsedInventory arg acc) acc
  | .ident _info _rawVal val _preresolved =>
      let ns ←
        try resolveGlobalConst (mkIdent val)
        catch | _ => pure [] -- catch "unknown constant" error
      return ← ns.foldlM (fun acc n => do
        if let some (.thmInfo ..) := (← getEnv).find? n then
          return {acc with theorems := acc.theorems.insertMany ns}
        else
          return {acc with definitions := acc.definitions.insertMany ns}
      ) acc

-- #check expandOptDocComment?

def GameLevel.getInventory (level : GameLevel) : InventoryType → InventoryInfo
| .Tactic => level.tactics
| .Definition => level.definitions
| .Theorem => level.theorems

def GameLevel.setComputedInventory (level : GameLevel) :
    InventoryType → Array InventoryTile → GameLevel
| .Tactic, v =>     {level with tactics     := {level.tactics     with tiles := v}}
| .Definition, v => {level with definitions := {level.definitions with tiles := v}}
| .Theorem, v =>      {level with theorems      := {level.theorems      with tiles := v}}

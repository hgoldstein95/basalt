import Lean
import Basalt.Structured.HostCapabilities

/-! Host generator notation compiles each effect to its own capability.
Pure expressions elaborate as Lean closures over the current bindings.

Use `host_call(arrow, input)` for an application-defined effect. A feature
module can also define a Lean macro that expands to this form. Declare the
capability instances needed by a polymorphic generator in its Lean signature. -/

namespace Basalt.Structured
open Lean Elab Term

syntax "host_generator[" term "] " "fun " ident " => " term : term
syntax "host_generator[" term "] " "rec " ident ident
  " with " "(" term ", " term ")" " => " term : term
syntax "host_call(" term ", " term ")" : term
syntax "host_both(" term ", " term ")" : term

private structure HostCompiler where
  backend : TSyntax `term
  recursive : Option (Name × TSyntax `ident) := none
  /-- The kind of the `choose` being compiled, when its binding was classified. -/
  chooseKind : Option ChoiceKind := none

private abbrev HostBindings := List (TSyntax `ident)

private def hostOperation (ctx : HostCompiler) (operation : Name)
    (args : List (TSyntax `term) := []) : TermElabM (TSyntax `term) := do
  let name := mkIdentFrom (← getRef) operation
  let mut result ← `(term| $name (G := $(ctx.backend)))
  for arg in args do
    result ← `(term| $result $arg)
  return result

private def hostPureLambda (env : HostBindings) (expr : TSyntax `term) :
    TermElabM (TSyntax `term) := do
  let arg := mkIdent (← mkFreshUserName `hostInput)
  let mut cursor : TSyntax `term := ⟨arg.raw⟩
  let mut body := expr
  let arity := env.length
  for (user, index) in env.reverse.zipIdx do
    let value ← if index + 1 == arity then pure cursor
      else `(term| Prod.snd $cursor)
    body ← `(term| let $user := $value; $body)
    cursor ← `(term| Prod.fst $cursor)
  `(term| fun $arg => $body)

private def liftHost (ctx : HostCompiler) (env : HostBindings) (expr : TSyntax `term) :
    TermElabM (TSyntax `term) := do
  hostOperation ctx ``HostLift.lift [← hostPureLambda env expr]

private def hostSeqItems (stx : Syntax) : TermElabM (Array Syntax) := do
  unless stx.getKind == ``Lean.Parser.Term.doSeqIndent do
    throwErrorAt stx "host generator expects an indented do block"
  return stx[0].getArgs.map (·[0])

private def hostUnwrapDo (stx : Syntax) : Syntax :=
  if stx.getKind == ``Lean.Parser.Term.doExpr then stx[0] else stx

private def hostBranch (ctx : HostCompiler) (env : HostBindings) (condition : TSyntax `term)
    (yes no : TSyntax `term) : TermElabM (TSyntax `term) := do
  let predicate ← hostPureLambda env (← `(term| if $condition then true else false))
  hostOperation ctx ``HostBranch.branch [predicate, yes, no]

private def choiceKindTerm : ChoiceKind → TermElabM (TSyntax `term)
  | .data => `(term| ChoiceKind.data)
  | .context => `(term| ChoiceKind.context)
  | .selector => `(term| ChoiceKind.selector)

private partial def mentions (names : List Name) (stx : Syntax) : Bool :=
  (stx.isIdent && names.contains stx.getId) || stx.getArgs.any (mentions names)

/-- Whether a statement or expression applies a generator: `host_call`, `host_both`, or a plain
application, which the compiler reads as one. -/
private def isCall (stx : Syntax) : Bool :=
  match stx with
  | `(term| host_call($_, $_)) | `(term| host_both($_, $_)) | `(term| $_:ident $_) => true
  | _ => false

/-- Where the value bound to `name` goes in the statements after it: a branch condition reached
through pure `let`s makes it a selector, an argument of a generator call a context, anything else
data. A syntactic reading, so flow through a callee's own branches is not seen. -/
private partial def classifyChoice (name : Name) (rest : Array Syntax) : ChoiceKind := Id.run do
  let mut tainted := [name]
  let mut kind := ChoiceKind.data
  for item in rest.toList.flatMap flatten do
    let k := item.getKind
    if k == ``Lean.Parser.Term.doIf && mentions tainted item[1] then return .selector
    if k == ``termIfThenElse && mentions tainted item[1] then return .selector
    if k == ``Lean.Parser.Term.doLet && mentions tainted item[3] then
      tainted := item[3][0][0][0].getId :: tainted
    if k == ``Lean.Parser.Term.doLetArrow && mentions tainted item[3][3] &&
        isCall (unwrap item[3][3]) then kind := .context
    if k == ``Lean.Parser.Term.doExpr && isCall item[0] && mentions tainted item[0] then
      kind := .context
  return kind
where
  unwrap (stx : Syntax) : Syntax :=
    if stx.getKind == ``Lean.Parser.Term.doExpr then stx[0] else stx
  /-- Every node, in source order, so nested blocks' statements are visited after their parent. -/
  flatten (stx : Syntax) : List Syntax := stx :: stx.getArgs.toList.flatMap flatten

mutual
private partial def hostExpr (ctx : HostCompiler) (env : HostBindings) (stx : Syntax) :
    TermElabM (TSyntax `term) := withRef stx do
  match stx with
  | `(term| ($expr)) => hostExpr ctx env expr
  | `(term| do $seq) => hostBlock ctx env (← hostSeqItems seq)
  | `(term| if $condition then $yes else $no) =>
    hostBranch ctx env condition (← hostExpr ctx env yes) (← hostExpr ctx env no)
  | `(term| pure $value) => liftHost ctx env value
  | `(term| host_both($left, $right)) =>
    hostOperation ctx ``HostBoth.both [← hostExpr ctx env left, ← hostExpr ctx env right]
  | `(term| host_call($arrow, $input)) =>
    hostOperation ctx ``HostSeq.seq [← liftHost ctx env input, arrow]
  | `(term| $fn:ident $arg) =>
    if env.any (fun name => name.getId == fn.getId) then
      throwErrorAt fn "a generator call cannot use a name shadowed by a value binding"
    let arrow ←
      if fn.getId == `choose then
        match ctx.chooseKind with
        | some kind => hostOperation ctx ``HostChoose.chooseAs [← choiceKindTerm kind]
        | none => hostOperation ctx ``HostChoose.choose
      else if let some (name, arrow) := ctx.recursive then
        if fn.getId == name then pure ⟨arrow.raw⟩
        else throwErrorAt fn "use host_call(arrow, input) for a feature-defined operation"
      else throwErrorAt fn "use host_call(arrow, input) for a feature-defined operation"
    hostOperation ctx ``HostSeq.seq [← liftHost ctx env arg, arrow]
  | _ =>
    if let some expanded ← liftMacroM (expandMacro? stx) then
      withIncRecDepth <| withMacroExpansion stx expanded (hostExpr ctx env expanded)
    else
      throwErrorAt stx "expected a host generator expression"

private partial def hostBlock (ctx : HostCompiler) (env : HostBindings) (items : Array Syntax) :
    TermElabM (TSyntax `term) := do
  let some first := items[0]? | throwError "empty host generator do block"
  withRef first do
    let rest := items.extract 1 items.size
    let kind := first.getKind
    if kind == ``Lean.Parser.Term.doLetArrow || kind == ``Lean.Parser.Term.doLet then
      let sampled := kind == ``Lean.Parser.Term.doLetArrow
      let decl := if sampled then first[3] else first[3][0]
      let name := if sampled then decl[0] else decl[0][0]
      unless name.isIdent && first[1].getArgs.isEmpty && first[2][0].getArgs.isEmpty &&
          decl[1].getArgs.isEmpty && (sampled || decl[2].getArgs.isEmpty) do
        throwErrorAt first "host generator bindings must be simple identifiers without annotations"
      if rest.isEmpty then throwErrorAt first "a binding needs a continuation"
      let kind := classifyChoice name.getId rest
      let value ← if sampled then hostExpr { ctx with chooseKind := some kind } env (hostUnwrapDo decl[3])
        else liftHost ctx env ⟨decl[4]⟩
      let preserved ← hostOperation ctx ``HostLift.lift [← `(term| id)]
      let extended ← hostOperation ctx ``HostBoth.both [preserved, value]
      let continuation ← hostBlock ctx (env ++ [⟨name⟩]) rest
      return ← hostOperation ctx ``HostSeq.seq [extended, continuation]
    unless rest.isEmpty do throwErrorAt first "use a let binding before the continuation"
    if kind == ``Lean.Parser.Term.doReturn && first[1].getArgs.size == 1 then
      return ← liftHost ctx env ⟨first[1][0]⟩
    if kind == ``Lean.Parser.Term.doIf then
      let condition := first[1]
      unless condition.getKind == ``Lean.Parser.Term.doIfProp && condition[0].getArgs.isEmpty &&
          first[4].getArgs.isEmpty && first[5].getArgs.size == 2 do
        throwErrorAt first "use if ... then ... else ... without a proof binder"
      return ← hostBranch ctx env ⟨condition[1]⟩
        (← hostBlock ctx env (← hostSeqItems first[3]))
        (← hostBlock ctx env (← hostSeqItems first[5][1]))
    if kind == ``Lean.Parser.Term.doExpr then return ← hostExpr ctx env first[0]
    throwErrorAt first "unsupported host generator statement"
end

elab_rules : term <= expectedType
  | `(term| host_generator[$g] fun $input:ident => $body) => do
    let compiled ← hostExpr { backend := g } [input] body
    withMacroExpansion (← getRef) compiled <| elabTerm compiled expectedType
  | `(term| host_generator[$g] rec $self:ident $input:ident
       with ($budget, $fallback) => $body) => do
    if self.getId == input.getId || self.getId == `choose then
      throwErrorAt self "give the recursive arrow a distinct, nonreserved name"
    let recursive := mkIdent (← mkFreshUserName `hostRecursive)
    let ctx : HostCompiler := { backend := g, recursive := some (self.getId, recursive) }
    let env := [input]
    let compiledBody ← hostExpr ctx env body
    let position := (← getFileMap).toPosition ((← getRef).getPos?.getD 0)
    let declaration := (← getDeclName?).getD .anonymous
    let name := Syntax.mkStrLit s!"{declaration}:{position.line}:{position.column}"
    let compiled ← hostOperation ctx ``HostSizedRecursion.fixSizedNamed
      [name, ← hostPureLambda env budget, fallback, ← `(term| fun $recursive => $compiledBody)]
    withMacroExpansion (← getRef) compiled <| elabTerm compiled expectedType

end Basalt.Structured

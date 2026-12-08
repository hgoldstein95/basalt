import Lean
import Basalt.Structured.OrderedRecursion

/-! Surface compilation for the first-order generator language.
The body is parsed as Lean syntax but lowered before normal term elaboration, so all
supported value operations and control flow remain visible to the chosen interpretation.
-/
namespace Basalt.Structured
open Lean Elab Term
open scoped Lean.Order

syntax (name := generator) "generator[" term "," term "] " "fun " ident " => " term : term
syntax (name := recursiveGenerator) "generator[" term "," term "] " "rec " ident ident " => " term : term

initialize pureDefinitionAttribute : TagAttribute ←
  registerTagAttribute `structured_pure "A pure arrow compiled by pure_def."

private abbrev Bindings := List (Name × Syntax)

private structure Compiler where
  pureBackend : Syntax
  genBackend : Syntax
  recursiveArrows : Bindings := []
  pureSelf : Option Name := none
  pureInput : Option Name := none
  recursiveValues : Bindings := []
  foldRoot : Bool := false

private def operation (ctx : Compiler) (name : Name) (args : Array Syntax := #[]) : TermElabM Syntax := do
  let fn := mkIdent (``Language ++ name)
  let p : TSyntax `term := ⟨ctx.pureBackend⟩
  let g : TSyntax `term := ⟨ctx.genBackend⟩
  let mut result ← `(term| $fn (P := $p) (G := $g))
  for arg in args do
    let arg : TSyntax `term := ⟨arg⟩
    result ← `(term| $result $arg)
  return result

private def unsupported (stx : Syntax) (what : String) : TermElabM α :=
  throwErrorAt stx "structured generator: unsupported {what}; this construct cannot be interpreted by Language"

private def lookup (env : Bindings) (name : Name) : Option Syntax :=
  (env.find? fun entry => entry.1 == name).map Prod.snd

private def domainPrimitive (name : Name) : Option (Name × Nat) :=
  match name with
  | `STLC.equalType => some (`typeEq, 2)
  | `some => some (`someType, 1)
  | `STLC.Ty.Bool => some (`base, 0)
  | `STLC.Ty.Fun => some (`arrow, 2)
  | `STLC.isArrow => some (`isArrow, 1)
  | `STLC.domain => some (`domain, 1)
  | `STLC.codomain => some (`codomain, 1)
  | `STLC.emptyCtx => some (`emptyCtx, 0)
  | `STLC.extend => some (`extend, 2)
  | `STLC.varsCount => some (`varsCount, 2)
  | `STLC.varAt => some (`varAt, 3)
  | `STLC.Term.Bool => some (`literal, 1)
  | `STLC.Term.Abs => some (`abs, 2)
  | `STLC.Term.App => some (`app, 2)
  | _ => none

private partial def bundle (ctx : Compiler) (args : List Syntax) : TermElabM Syntax := do
  match args with
  | [arg] => return arg
  | first :: rest => operation ctx `pair #[first, ← bundle ctx rest]
  | [] => throwError "structured generator: internal empty primitive argument bundle"

set_option maxHeartbeats 800000 in
private partial def pureExpr (ctx : Compiler) (env : Bindings) (stx : Syntax) : TermElabM Syntax := do
  if stx.getKind == ``Lean.Parser.Term.proj then
    let projection := stx[2][0].getAtomVal
    let op ← if projection == "1" then operation ctx `fst
      else if projection == "2" then operation ctx `snd
      else unsupported stx "projection (only .1 and .2 are supported)"
    return ← operation ctx `comp #[← pureExpr ctx env stx[0], op]
  match stx with
  | `(term| ($e)) => pureExpr ctx env e
  | `(term| fun $name:ident => $body) =>
    if ctx.pureSelf == some name.getId then throwErrorAt name "structured pure: lambda shadows recursive function"
    let fst ← operation ctx `fst
    let lifted ← env.mapM fun (name, arrow) => do return (name, ← operation ctx `comp #[fst, arrow])
    let recursive ← (ctx.recursiveValues.filter (fun entry => entry.1 != name.getId)).mapM fun (name, arrow) => do
      return (name, ← operation ctx `comp #[fst, arrow])
    let result ← pureExpr { ctx with recursiveValues := recursive } ((name.getId, ← operation ctx `snd) :: lifted) body
    operation ctx `curry #[result]
  | `(term| match $value:term with
      | none => $empty
      | some $name:ident => $present) =>
    let fst ← operation ctx `fst
    let lifted ← env.mapM fun (name, arrow) => do return (name, ← operation ctx `comp #[fst, arrow])
    let recursive ← ctx.recursiveValues.mapM fun (name, arrow) => do return (name, ← operation ctx `comp #[fst, arrow])
    let emptyResult ← pureExpr { ctx with recursiveValues := recursive } lifted empty
    let presentResult ← pureExpr { ctx with recursiveValues := recursive.filter (fun entry => entry.1 != name.getId) }
      ((name.getId, ← operation ctx `snd) :: lifted) present
    let eliminator ← operation ctx `caseOption #[emptyResult, presentResult]
    operation ctx `comp #[← operation ctx `pair #[← operation ctx `id, ← pureExpr ctx env value], eliminator]
  | `(term| match $value:term with
      | List.nil => $empty
      | List.cons $head:ident $tail:ident => $cons) =>
    if ctx.foldRoot then
      unless value.raw.isIdent && ctx.pureInput == some value.raw.getId do
        throwErrorAt value "structured pure: recursive match must inspect the original input"
    let fst ← operation ctx `fst
    let snd ← operation ctx `snd
    let outer := if ctx.foldRoot then env.filter (fun entry => ctx.pureInput != some entry.1) else env
    let lifted ← outer.mapM fun (name, arrow) => do return (name, ← operation ctx `comp #[fst, arrow])
    let recursive ← ctx.recursiveValues.mapM fun (name, arrow) => do return (name, ← operation ctx `comp #[fst, arrow])
    unless head.getId != tail.getId do throwErrorAt head "structured pure: duplicate match binder"
    if ctx.pureSelf == some head.getId || ctx.pureSelf == some tail.getId then
      throwErrorAt head "structured pure: match binder shadows the recursive function"
    let headArrow ← operation ctx `comp #[snd, ← operation ctx `fst]
    let tailArrow ← operation ctx `comp #[snd, ← operation ctx `snd]
    let consEnv := (head.getId, headArrow) :: (if ctx.foldRoot then [] else [(tail.getId, tailArrow)]) ++ lifted
    let consRecursive := (if ctx.foldRoot then [(tail.getId, tailArrow)] else []) ++
      recursive.filter (fun entry => entry.1 != head.getId && entry.1 != tail.getId)
    let emptyResult ← pureExpr { ctx with foldRoot := false, recursiveValues := recursive } lifted empty
    let consResult ← pureExpr { ctx with foldRoot := false, recursiveValues := consRecursive } consEnv cons
    let eliminator ← operation ctx (if ctx.foldRoot then `foldCtx else `caseCtx) #[emptyResult, consResult]
    operation ctx `comp #[← operation ctx `pair #[← operation ctx `id, ← pureExpr ctx env value], eliminator]
  | `(term| true) => operation ctx `bool #[← `(true)]
  | `(term| false) => operation ctx `bool #[← `(false)]
  | `(term| !$value) => operation ctx `comp #[← pureExpr ctx env value, ← operation ctx `boolNot]
  | `(term| $a && $b) => operation ctx `comp #[
      ← operation ctx `pair #[← pureExpr ctx env a, ← pureExpr ctx env b], ← operation ctx `boolAnd]
  | `(term| $a || $b) => operation ctx `comp #[
      ← operation ctx `pair #[← pureExpr ctx env a, ← pureExpr ctx env b], ← operation ctx `boolOr]
  | `(term| decide ($a ≤ $b)) => operation ctx `comp #[
      ← operation ctx `pair #[← pureExpr ctx env a, ← pureExpr ctx env b], ← operation ctx `natLE]
  | `(term| if $condition then $yes else $no) => operation ctx `pureIf #[
      ← pureExpr ctx env condition, ← pureExpr ctx env yes, ← pureExpr ctx env no]
  | `(term| match $value:term with
      | STLC.Term.Bool $b:ident => $literal
      | STLC.Term.Var $n:ident => $variableBody
      | STLC.Term.Abs $ty:ident $body:ident => $abstraction
      | STLC.Term.App $f:ident $x:ident => $application) =>
    if ctx.foldRoot then
      unless value.raw.isIdent && ctx.pureInput == some value.raw.getId do
        throwErrorAt value "structured pure: recursive match must inspect the original input"
    let fst ← operation ctx `fst
    let snd ← operation ctx `snd
    let outer := if ctx.foldRoot then env.filter (fun entry => ctx.pureInput != some entry.1) else env
    let lifted ← outer.mapM fun (name, arrow) => do return (name, ← operation ctx `comp #[fst, arrow])
    let liftedRecursive ← ctx.recursiveValues.mapM fun (name, arrow) => do
      return (name, ← operation ctx `comp #[fst, arrow])
    let firstPayload ← operation ctx `comp #[snd, ← operation ctx `fst]
    let secondPayload ← operation ctx `comp #[snd, ← operation ctx `snd]
    let mut handlers := #[]
    let clauses : List (List (Name × Syntax) × List Name × Syntax) := [
      ([(b.getId, snd)], [], literal), ([(n.getId, snd)], [], variableBody),
      ([(ty.getId, firstPayload), (body.getId, secondPayload)], [body.getId], abstraction),
      ([(f.getId, firstPayload), (x.getId, secondPayload)], [f.getId, x.getId], application)]
    for (bindings, children, rhs) in clauses do
      let names := bindings.map (·.1)
      unless names.eraseDups.length == names.length do
        throwErrorAt rhs "structured pure: duplicate match binder"
      if names.any (fun name => ctx.pureSelf == some name) then
        throwErrorAt rhs "structured pure: match binder shadows the recursive function"
      let ordinary := if ctx.foldRoot then bindings.filter (fun entry => !children.contains entry.1) else bindings
      let recursive := if ctx.foldRoot then bindings.filter (fun entry => children.contains entry.1) else []
      let branchCtx := { ctx with foldRoot := false, recursiveValues := recursive ++ liftedRecursive.filter (fun entry => !names.contains entry.1) }
      handlers := handlers.push (← pureExpr branchCtx (ordinary ++ lifted) rhs)
    let eliminator ← operation ctx (if ctx.foldRoot then `foldTerm else `caseTerm) handlers
    let input ← operation ctx `pair #[← operation ctx `id, ← pureExpr ctx env value]
    operation ctx `comp #[input, eliminator]
  | `(term| $a + $b) =>
    operation ctx `comp #[← operation ctx `pair #[← pureExpr ctx env a, ← pureExpr ctx env b],
      ← operation ctx `add]
  | `(term| $a - $b) =>
    operation ctx `comp #[← operation ctx `pair #[← pureExpr ctx env a, ← pureExpr ctx env b],
      ← operation ctx `sub]
  | `(term| $a == $b) =>
    operation ctx `comp #[← operation ctx `pair #[← pureExpr ctx env a, ← pureExpr ctx env b],
      ← operation ctx `eq]
  | `(term| ($a, $b)) => operation ctx `pair #[← pureExpr ctx env a, ← pureExpr ctx env b]
  | `(term| Tree.node $label $left $right) =>
    let children ← operation ctx `pair #[← pureExpr ctx env left, ← pureExpr ctx env right]
    let fields ← operation ctx `pair #[← pureExpr ctx env label, children]
    operation ctx `comp #[fields, ← operation ctx `node]
  | _ =>
    if let some n := stx.isNatLit? then
      return ← operation ctx `nat #[Syntax.mkNumLit (toString n)]
    if stx.isIdent then
      if let some arrow := lookup env stx.getId then return arrow
      if stx.getId == `none then return ← operation ctx `primitive #[mkIdent ``Primitive.noType]
      if stx.getId == `Tree.leaf then return ← operation ctx `leaf
      if let some (name, 0) := domainPrimitive stx.getId then
        return ← operation ctx `primitive #[mkIdent (``Primitive ++ name)]

      throwErrorAt stx "structured generator: unknown value '{stx.getId}'"
    if stx.getKind == ``Lean.Parser.Term.app && stx[0].isIdent then
      if let some (name, arity) := domainPrimitive stx[0].getId then
        let args := stx[1].getArgs
        unless args.size == arity && arity > 0 do
          throwErrorAt stx "structured generator: domain primitive expects {arity} arguments"
        let arrows ← args.toList.mapM (pureExpr ctx env)
        let primitive ← operation ctx `primitive #[mkIdent (``Primitive ++ name)]
        return ← operation ctx `comp #[← bundle ctx arrows, primitive]
    if stx.getKind == ``Lean.Parser.Term.app then
      let args := stx[1].getArgs
      let mut result := Syntax.missing
      let mut consumed := 0
      if stx[0].isIdent then
        if let some localArrow := lookup env stx[0].getId then
          result := localArrow
        else if ctx.pureSelf == some stx[0].getId then
          unless args.size ≥ 1 && args[0]!.isIdent do
            unsupported stx "structural recursive call (use the direct child binder)"
          if let some arrow := lookup ctx.recursiveValues args[0]!.getId then
            result := arrow
            consumed := 1
          else unsupported stx "structural recursive call (argument must be a direct child)"
        else
          let name? ← try pure (some (← resolveGlobalConstNoOverload stx[0])) catch _ => pure none
          if let some name := name? then
            if pureDefinitionAttribute.hasTag (← getEnv) name then
              unless args.size ≥ 1 do unsupported stx "pure helper call (expected an input)"
              let fn := mkIdent name
              let p : TSyntax `term := ⟨ctx.pureBackend⟩
              let g : TSyntax `term := ⟨ctx.genBackend⟩
              let helper ← `(term| $fn (P := $p) (G := $g))
              result ← operation ctx `comp #[← pureExpr ctx env args[0]!, helper]
              consumed := 1
      else result ← pureExpr ctx env stx[0]
      if !result.isMissing then
        for arg in args.extract consumed args.size do
          result ← operation ctx `comp #[← operation ctx `pair #[result, ← pureExpr ctx env arg],
            ← operation ctx `applyFn]
        return result
    unsupported stx "pure expression"

/-- Extend the input environment with one value. Old variables project through `fst`;
the new variable projects through `snd`. This preserves one evaluation of a sampled binding. -/
private def extendBindings (ctx : Compiler) (env : Bindings) (name : Name) : TermElabM Bindings := do
  let fst ← operation ctx `fst
  let old ← env.mapM fun (name, arrow) => do
    return (name, ← operation ctx `comp #[fst, arrow])
  return (name, ← operation ctx `snd) :: old

private def seqItems (stx : Syntax) : TermElabM (Array Syntax) := do
  unless stx.getKind == ``Lean.Parser.Term.doSeqIndent do
    unsupported stx "do block layout (use an indented do block)"
  return stx[0].getArgs.map (·[0])

private def unwrapDoExpr (stx : Syntax) : Syntax :=
  if stx.getKind == ``Lean.Parser.Term.doExpr then stx[0] else stx

mutual
private partial def genExpr (ctx : Compiler) (env : Bindings) (stx : Syntax) : TermElabM Syntax := do
  match stx with
  | `(term| ($e)) => genExpr ctx env e
  | `(term| do $seq) => genSeq ctx env (← seqItems seq)
  | `(term| if $condition then $yes else $no) =>
    operation ctx `branch #[← pureExpr ctx env condition, ← genExpr ctx env yes, ← genExpr ctx env no]
  | `(term| pure $value) => operation ctx `pure #[← pureExpr ctx env value]
  | `(term| $fn:ident $arg) =>
    if fn.getId == `choose && (lookup env fn.getId).isNone then
      operation ctx `seq #[← operation ctx `pure #[← pureExpr ctx env arg], ← operation ctx `choose]
    else if fn.getId == `challenge && (lookup env fn.getId).isNone then
      let g : TSyntax `term := ⟨ctx.genBackend⟩
      let challenge ← `(term| AdversarialChoice.challenge (G := $g))
      operation ctx `seq #[← operation ctx `pure #[← pureExpr ctx env arg], challenge]
    else if fn.getId == `observe && (lookup env fn.getId).isNone then
      operation ctx `seq #[← operation ctx `pure #[← pureExpr ctx env arg], ← operation ctx `observe]
    else if let some arrow := lookup ctx.recursiveArrows fn.getId then
      if (lookup env fn.getId).isSome then unsupported stx "call to a shadowed recursive name"
      operation ctx `seq #[← operation ctx `pure #[← pureExpr ctx env arg], arrow]
    else unsupported stx "generator call (supported calls are choose, challenge, observe, and the recursive binder)"
  | _ => unsupported stx "generator expression"

private partial def genSeq (ctx : Compiler) (env : Bindings) (items : Array Syntax) : TermElabM Syntax := do
  if items.isEmpty then throwError "structured generator: empty do block"
  let first := items[0]!
  let rest := items.extract 1 items.size
  let kind := first.getKind
  if kind == ``Lean.Parser.Term.doLetArrow || kind == ``Lean.Parser.Term.doLet then
    let decl := if kind == ``Lean.Parser.Term.doLetArrow then first[3] else first[3][0]
    let name := if kind == ``Lean.Parser.Term.doLetArrow then decl[0] else decl[0][0]
    unless name.isIdent do unsupported decl "binding pattern (use a single identifier)"
    -- Reject annotations, patterns, mutable bindings, and binding arguments rather than dropping them.
    unless first[1].getArgs.isEmpty && first[2][0].getArgs.isEmpty && decl[1].getArgs.isEmpty do
      unsupported first "binding modifier or type annotation"
    if kind == ``Lean.Parser.Term.doLet && !decl[2].getArgs.isEmpty then
      unsupported first "binding type annotation"
    if rest.isEmpty then throwErrorAt first "structured generator: a binding needs a continuation"
    let value ← if kind == ``Lean.Parser.Term.doLetArrow then
      genExpr ctx env (unwrapDoExpr decl[3])
    else operation ctx `pure #[← pureExpr ctx env decl[4]]
    let preserve ← operation ctx `pure #[← operation ctx `id]
    let extended ← operation ctx `both #[preserve, value]
    let continuation ← genSeq ctx (← extendBindings ctx env name.getId) rest
    return ← operation ctx `seq #[extended, continuation]
  if kind == ``Lean.Parser.Term.doExpr then
    if let `(term| observe $condition) := first[0] then
      if (lookup env `observe).isNone && !rest.isEmpty then
        let observation ← operation ctx `seq #[← operation ctx `pure #[← pureExpr ctx env condition],
          ← operation ctx `observe]
        let preserved ← operation ctx `both #[← operation ctx `pure #[← operation ctx `id], observation]
        let continuation ← genSeq ctx env rest
        return ← operation ctx `seq #[preserved,
          ← operation ctx `seq #[← operation ctx `pure #[← operation ctx `fst], continuation]]
  if !rest.isEmpty then unsupported first "non-final statement (use let bindings or observe)"
  if kind == ``Lean.Parser.Term.doReturn then
    unless first[1].getArgs.size == 1 do unsupported first "empty return"
    return ← operation ctx `pure #[← pureExpr ctx env first[1][0]]
  if kind == ``Lean.Parser.Term.doIf then
    let condition := first[1]
    unless condition.getKind == ``Lean.Parser.Term.doIfProp && condition[0].getArgs.isEmpty &&
        first[4].getArgs.isEmpty && first[5].getArgs.size == 2 do
      unsupported first "if form (use if ... then ... else ... without a proof binder)"
    return ← operation ctx `branch #[← pureExpr ctx env condition[1],
      ← genSeq ctx env (← seqItems first[3]), ← genSeq ctx env (← seqItems first[5][1])]
  if kind == ``Lean.Parser.Term.doExpr then return ← genExpr ctx env first[0]
  unsupported first "do statement"
end

elab_rules : term <= expectedType
  | `(term| generator[$p, $g] fun $input:ident => $body) => do
    let ctx : Compiler := { pureBackend := p, genBackend := g }
    let compiled ← genExpr ctx [(input.getId, ← operation ctx `id)] body
    withMacroExpansion (← getRef) compiled <| elabTerm compiled expectedType
  | `(term| generator[$p, $g] rec $self:ident $input:ident => $body) => do
    if self.getId == `choose || self.getId == `observe || self.getId == `challenge then
      throwErrorAt self "structured generator: '{self.getId}' is reserved"
    if self.getId == input.getId then throwErrorAt input "structured generator: recursive and input names must differ"
    let arrow := mkIdent (← mkFreshUserName `recursiveArrow)
    let ctx : Compiler := { pureBackend := p, genBackend := g, recursiveArrows := [(self.getId, arrow)] }
    let compiledBody : TSyntax `term := ⟨← genExpr ctx [(input.getId, ← operation ctx `id)] body⟩
    let builder ← `(term| fun $arrow => $compiledBody)
    let probe ← `(term| (inferInstance : OrderedRecursion $p $g))
    let ordered ← withoutModifyingStateWithInfoAndMessages <| observing? <| withoutErrToSorry do
      let _ ← elabTerm probe none (catchExPostpone := false)
      synthesizeSyntheticMVarsNoPostponing
    let compiled : Syntax ← if ordered.isSome then do
      let fixed ← `(term| OrderedRecursion.fix (P := $p) (G := $g) $builder (by
        repeat' first | monotonicity | exact Lean.Order.monotone_const _ | exact Lean.Order.monotone_id))
      pure fixed.raw
    else operation ctx `fix #[builder]
    withMacroExpansion (← getRef) compiled <| elabTerm compiled expectedType


/-! Declaration forms hide the recursive binder. -/
declare_syntax_cat generatorDecl
syntax "def " ident " (" ident " : " term ")" " : " term " := " term : generatorDecl
syntax (name := generatorDef) "generator_def " ident "[" ident "," ident "] "
  "(" ident " : " term ")" " : " term " := " term : command
syntax (name := generatorMutual) "generator_mutual[" ident "," ident "] " "where "
  generatorDecl+ "end" : command
-- Internal term emitted by the command elaborator; all entries share the same fixed point.
syntax (name := generatorGroup) "generator_group[" term "," term "] " num " where "
  generatorDecl+ "end" : term

private partial def objectType (stx : Syntax) : TermElabM (TSyntax `term) := do
  match stx with
  | `(term| Nat) => `(Ty.nat)
  | `(term| Bool) => `(Ty.bool)
  | `(term| Unit) => `(Ty.unit)
  | `(term| Tree) => `(Ty.tree)
  | `(term| STLC.Ty) => `(Ty.stlcTy)
  | `(term| STLC.Term) => `(Ty.stlcTerm)
  | `(term| STLC.Ctx) => `(Ty.stlcCtx)
  | `(term| Option STLC.Ty) => `(Ty.optionTy)
  | `(term| $a → $b) => do
    let a ← objectType a
    let b ← objectType b
    `(Ty.arr $a $b)
  | `(term| ($t)) => objectType t
  | `(term| $a × $b) => do
    let a ← objectType a
    let b ← objectType b
    `(Ty.prod $a $b)
  | _ => unsupported stx "object type (supported types are Nat, Bool, Unit, Tree, STLC.Ty, STLC.Term, STLC.Ctx, and products)"

private structure GroupMember where
  name : TSyntax `ident
  input : TSyntax `ident
  inputType : TSyntax `term
  outputType : TSyntax `term
  body : TSyntax `term
  deriving Inhabited

private def groupMember (stx : TSyntax `generatorDecl) : TermElabM GroupMember := do
  match stx with
  | `(generatorDecl| def $name:ident ($input:ident : $a) : $b := $body) =>
    return { name, input, inputType := ← objectType a, outputType := ← objectType b, body }
  | _ => throwUnsupportedSyntax

private def validateMembers (members : Array GroupMember) : TermElabM Unit := do
  if members.isEmpty then throwError "structured generator: mutual group cannot be empty"
  let names := members.map (·.name.getId)
  unless names.toList.eraseDups.length == names.size do
    throwError "structured generator: duplicate name in mutual group"
  for reserved in [`choose, `challenge, `observe] do
    if names.contains reserved then throwError "structured generator: '{reserved}' is reserved in a mutual group"
  for member in members do
    if names.contains member.input.getId then
      throwErrorAt member.input "structured generator: input name shadows a mutual group member"

/-- A dependent finite vector, built with Fin.cases rather than an untyped list. -/
private def finiteFamily (values : Array (TSyntax `term)) : TermElabM (TSyntax `term) := do
  let mut result ← `(term| fun i : Fin 0 => nomatch i)
  for value in values.reverse do
    result ← `(term| Fin.cases $value $result)
  return result

elab_rules : term <= expectedType
  | `(term| generator_group[$p, $g] $entry:num where $decls:generatorDecl* end) => do
    let members ← decls.mapM groupMember
    validateMembers members
    if entry.getNat ≥ members.size then throwErrorAt entry "structured generator: group entry is out of range"
    let n := Syntax.mkNumLit (toString members.size)
    let inputFamily ← finiteFamily (members.map (·.inputType))
    let outputFamily ← finiteFamily (members.map (·.outputType))
    let a ← `(term| ($inputFamily : Fin $n → Ty))
    let b ← `(term| ($outputFamily : Fin $n → Ty))
    -- Finish the type vectors before checking mutually dependent bodies. Otherwise
    -- Fin.cases motives remain postponed metavariables during recursive-call checking.
    let aExpr ← elabTerm a none
    let bExpr ← elabTerm b none
    synthesizeSyntheticMVarsNoPostponing
    let a ← exprToSyntax (← instantiateMVars aExpr)
    let b ← exprToSyntax (← instantiateMVars bExpr)

    let self := mkIdent (← mkFreshUserName `recursiveFamily)
    let mut refs : Bindings := []
    for i in [:members.size] do
      let index := Syntax.mkNumLit (toString i)
      let ref ← `(term| $self ($index : Fin $n))
      refs := refs ++ [(members[i]!.name.getId, ref.raw)]
    let ctx : Compiler := { pureBackend := p, genBackend := g, recursiveArrows := refs }
    let mut bodies : Array (TSyntax `term) := #[]
    for member in members do
      bodies := bodies.push ⟨← genExpr ctx [(member.input.getId, ← operation ctx `id)] member.body⟩
    let family ← finiteFamily bodies
    let builder ← `(term| fun $self => $family)
    let compiled ← `(term| MutualRecursion.fixMany (G := $g) (a := $a) (b := $b)
      $builder ($entry : Fin $n))
    withMacroExpansion (← getRef) compiled <| elabTerm compiled expectedType

private partial def mentionsCall (name : Name) (stx : Syntax) : Bool :=
  (stx.getKind == ``Lean.Parser.Term.app && stx[0].isIdent && stx[0].getId == name) ||
    stx.getArgs.any (mentionsCall name)

open Lean.Elab.Command in
elab_rules : command
  | `(command| generator_def $name:ident[$p:ident, $g:ident] ($input:ident : $a) : $b := $body) => do
    if name.getId == `choose || name.getId == `observe then
      throwErrorAt name "structured generator: '{name.getId}' is reserved"
    let (a, b) ← liftTermElabM do return (← objectType a, ← objectType b)
    let compiled ← if mentionsCall name.getId body then
      `(term| generator[$p, $g] rec $name $input => $body)
    else `(term| generator[$p, $g] fun $input => $body)
    let declaration ← `(command| def $name [Language $p $g] : $g $a $b := $compiled)
    withMacroExpansion (← getRef) declaration <| elabCommand declaration
  | `(command| generator_mutual[$p:ident, $g:ident] where $decls:generatorDecl* end) => do
    if decls.isEmpty then throwError "structured generator: mutual group cannot be empty"
    -- Validate the entire header before emitting any entry-point declarations.
    let members ← liftTermElabM do decls.mapM groupMember
    liftTermElabM do validateMembers members
    for i in [:members.size] do
      let member := members[i]!
      let name := member.name
      let a := member.inputType
      let b := member.outputType
      let index : TSyntax `num := ⟨Syntax.mkNumLit (toString i)⟩
      let compiled ← `(term| generator_group[$p, $g] $index:num where $decls:generatorDecl* end)
      let declaration ← `(command| def $name [Language $p $g] [MutualRecursion $g] : $g $a $b := $compiled)
      withMacroExpansion (← getRef) declaration <| elabCommand declaration

syntax (name := pureExpression) "pure_arrow[" term "," term "] " "fun " ident " => " term : term
syntax (name := pureDefinition) "pure_def " ident "[" ident "," ident "] "
  "(" ident " : " term ")" " : " term " := " term : command

elab_rules : term <= expectedType
  | `(term| pure_arrow[$p, $g] fun $input:ident => $body) => do
    let ctx : Compiler := { pureBackend := p, genBackend := g }
    let compiled ← pureExpr ctx [(input.getId, ← operation ctx `id)] body
    withMacroExpansion (← getRef) compiled <| elabTerm compiled expectedType

-- Internal elaboration carries the declaration name for structural recursive calls.
syntax (name := pureFoldExpression) "pure_fold[" term "," term "] " ident ident " => " term : term
elab_rules : term <= expectedType
  | `(term| pure_fold[$p, $g] $self:ident $input:ident => $body) => do
    unless body.raw.getKind == ``Lean.Parser.Term.match do
      throwErrorAt body "structured pure: recursion requires a top-level STLC match"
    let ctx : Compiler := { pureBackend := p, genBackend := g, pureSelf := some self.getId, pureInput := some input.getId, foldRoot := true }
    let compiled ← pureExpr ctx [(input.getId, ← operation ctx `id)] body
    withMacroExpansion (← getRef) compiled <| elabTerm compiled expectedType

open Lean.Elab.Command in
elab_rules : command
  | `(command| pure_def $name:ident[$p:ident, $g:ident] ($input:ident : $a) : $b := $body) => do
    if mentionsCall name.getId body then
      match a with
      | `(term| STLC.Term) | `(term| STLC.Ctx) => pure ()
      | _ => throwErrorAt a "structured pure: structural recursion requires an STLC.Term or STLC.Ctx input"
    let (a, b) ← liftTermElabM do return (← objectType a, ← objectType b)
    let compiled ← if mentionsCall name.getId body then
      `(term| pure_fold[$p, $g] $name $input => $body)
    else `(term| pure_arrow[$p, $g] fun $input => $body)
    let declaration ← `(command| @[structured_pure] def $name [Language $p $g] : $p $a $b := $compiled)
    withMacroExpansion (← getRef) declaration <| elabCommand declaration

end Basalt.Structured

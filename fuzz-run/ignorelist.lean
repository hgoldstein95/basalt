/-
Copyright (c) 2026 Harrison Goldstein. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Michael Hicks
-/
import Lean

/-! # The generator ignore list of a fuzz executable

Prints, as SanitizerCoverage `fun:` entries, every compiled function of a fuzz executable that is
generator code rather than code under test: a copy Lean specialized from a `Basalt` declaration or a
generator, a generator's own code, and what only those call. It reads the compiled declarations
of the modules the executable's root imports, so the list is exactly what that build compiles.
`fuzz-run/build.sh` runs it as `lake env lean --run fuzz-run/ignorelist.lean <root module>`. -/

open Lean Meta

/-- A generator: a definition that binds `[Gen g]` or `[RandomChoice g]` and returns something built
on `g` other than a property (`Basalt.PBT.PropM g α`, checked syntactically), or an instance of a
structure whose fields are all generators (`BacktrackGenFor`, whose `gen` binds its own `g`). -/
partial def isGenerator (ty : Expr) : MetaM Bool :=
  forallTelescope ty fun xs body => do
    let bound ← xs.filterMapM fun x => do
      let d ← x.fvarId!.getDecl
      unless d.binderInfo.isInstImplicit do return none
      let t := d.type
      unless t.isAppOfArity `Gen 1 || t.isAppOfArity `RandomChoice 1 do return none
      return some t.appArg!
    if bound.any (body.containsFVar ·.fvarId!) then return !body.isAppOf `Basalt.PBT.PropM
    let .const c _ := body.getAppFn | return false
    let env ← getEnv
    let some info := getStructureInfo? env c | return false
    let fields := info.fieldNames.filterMap (env.find? <| c ++ ·)
    return !fields.isEmpty && (← fields.allM (isGenerator ·.type))

/-- The declaration a compiled name belongs to: the name less the compiler's trailing auxiliary
components (`_redArg`, `_lam_0`, `_boxed`, `_closed_1`, `spec_2`, …). -/
partial def owner : Name → Name
  | n@(.str p s) => if s.startsWith "_" || s.startsWith "spec_" then owner p else n
  | n => n

/-- Generator code: a Basalt declaration's or a generator's own code, a specialization of one
(`f._at_.site`, nested to any depth), or a copy of a function specialized for use in one. -/
def isGeneratorCode (excluded : Name → Bool) (n : Name) : Bool :=
  let segments := n.components.foldr (init := [[]]) fun c acc =>
    if c == `_at_ then [] :: acc else (c :: acc.head!) :: acc.tail
  segments.any fun cs => excluded <| owner <| cs.foldl (init := .anonymous) fun
    | acc, .str _ s => .str acc s
    | acc, .num _ k => .num acc k
    | acc, .anonymous => acc

def main (args : List String) : IO UInt32 := do
  let [root] := args | IO.eprintln "usage: ignorelist <root module>"; return 2
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := root.toName }] {} (level := .private)
  let names := env.header.moduleNames
  let fromBasalt (i : Nat) := names[i]!.getRoot == `Basalt
  let ctx : Core.Context := { fileName := "<ignorelist>", fileMap := default }
  let (generators, _) ← (MetaM.run' (do
    let mut gens : NameSet := {}
    for (n, c) in env.constants.toList do
      if c.isDefinition && (← isGenerator c.type) then gens := gens.insert n
    return gens)).toIO ctx { env }
  let excluded (n : Name) :=
    generators.contains n || (env.getModuleIdxFor? n).any (fromBasalt ·.toNat)
  -- Only a module that imports Basalt, directly or not, can compile generator code; the header's
  -- modules are in import order, so one pass marks them. Basalt's own are uninstrumented anyway.
  let idx : Std.HashMap Name Nat := names.size.fold (fun i _ m => m.insert names[i] i) {}
  let downstream := names.size.fold (init := Array.replicate names.size false) fun i _ d =>
    d.set! i (fromBasalt i ||
      env.header.moduleData[i]!.imports.any fun imp => (idx[imp.module]?.map (d[·]!)).getD false)
  -- The compiled declarations that can hold generator code, with the prefix of their symbols: the
  -- package of the module that emits them.
  let mut decls : Array (IR.Decl × String) := #[]
  for i in [0:names.size] do
    unless downstream[i]! && !fromBasalt i do continue
    let pre := mkPackageSymbolPrefix (env.getModulePackageByIdx? i)
    for d in IR.declMapExt.getModuleIREntries env i do decls := decls.push (d, pre)
  -- What only generator code calls is generator code too (Specimen's checkers, an instance's
  -- lambdas): what generator code reaches and the entry points — `main` and what C may call — do
  -- not, without passing through generator code. A `_boxed` wrapper is its function's.
  let node (n : Name) := match n with | .str p "_boxed" => p | _ => n
  let gen : NameSet := decls.foldl (init := {}) fun s (d, _) =>
    if isGeneratorCode excluded d.name then s.insert (node d.name) else s
  let calls : Std.HashMap Name (Array Name) := decls.foldl (init := {}) fun m (d, _) =>
    m.alter (node d.name) fun cs? => some <| (cs?.getD #[]) ++
      ((IR.collectUsedDecls env [d]).map node).filter (· != node d.name)
  let reach (roots : Array Name) (stop : Name → Bool) : NameSet := Id.run do
    let mut seen : NameSet := {}
    let mut todo := roots
    while h : todo.size > 0 do
      let n := todo.back
      todo := todo.pop
      if seen.contains n || stop n then continue
      seen := seen.insert n
      todo := todo ++ calls.getD n #[]
    return seen
  let entries := calls.keys.toArray.filter fun n => n == `main || (getExportNameFor? env n).isSome
  let live := reach entries gen.contains
  let genOnly := reach gen.toArray live.contains
  IO.println "# Generated by fuzz-run/ignorelist.lean: generator code, left out of the coverage signal."
  for (d, pre) in decls do
    if genOnly.contains (node d.name) then
      -- The module initializes a closed term in `_init_<symbol>`.
      let sym := d.name.mangle pre
      IO.println s!"fun:{sym}"
      IO.println s!"fun:_init_{sym}"
  return 0

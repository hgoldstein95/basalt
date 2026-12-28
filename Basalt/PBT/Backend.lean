/-
Copyright (c) 2026 Harrison Goldstein. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Michael Hicks, Harrison Goldstein
-/
module

public meta import Lean.Elab.ElabRules
public meta import Lean.Meta.AppBuilder
public import Basalt.PBT.Campaign

/-!
# Backends Registry

A `Backend` is a way of running a `Property`.  `@[basalt_backend]` adds one to a global registry, so
an interpretation's backend lives with the interpretation, downstream of the front end, and is still
reached from the command line.
-/

public section

open Lean Meta Elab

namespace Basalt.PBT

/-- One way to run a property: an interpretation of `Gen`, and a campaign over it. Register with
`@[basalt_backend]` rather than naming it anywhere. -/
structure Backend where
  /-- The `--backend=` spelling. -/
  name : String
  /-- Start a campaign, given the property and the command-line arguments after the property name. -/
  campaign : Property → Array String → IO Unit
  /-- Reproduce one saved input, for a backend whose inputs are files (a fuzzer's artifacts). -/
  replay? : Option (Property → String → IO Unit) := none
  /-- The Basalt flags the campaign reads, by bare name (`"--truncate"`), each given as `--name` or
  `--name=value`. `dispatch` rejects any other `--` flag, which this backend would silently ignore;
  single-dash flags (`-runs=`, libFuzzer's) are passed on unchecked, since one command line serves
  every backend. -/
  flags : List String := []
  /-- Whether `dispatch` runs this backend when the command line names none: the registered backend
  of highest priority does, the first registered among equals. Registration follows import order,
  which an executable does not choose, so the backend an executable is for outranks the others it
  also offers. -/
  priority : Nat := 0

meta section

/-- The registered backends, in declaration order, imports first. -/
initialize backendExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := Array.flatten
  }

/-- `@[basalt_backend]` — make this `Backend` one of the ones `dispatch` offers. -/
syntax (name := backendAttr) "basalt_backend" : attr

initialize registerBuiltinAttribute {
  name := `backendAttr
  descr := "make this `Backend` one of the ones `dispatch` offers"
  applicationTime := .afterCompilation
  add := fun declName _ kind => do
    unless kind == .global do
      throwError "basalt_backend: must be a global attribute"
    let type := (← getConstInfo declName).type
    unless type.isConstOf ``Backend do
      throwError "basalt_backend: expected a definition of type `Backend`, got{indentExpr type}"
    modifyEnv (backendExt.addEntry · declName)
}

/-- Elaborates to the `List Backend` of everything tagged `@[basalt_backend]`. -/
elab "registered_backends%" : term => do
  mkListLit (mkConst ``Backend) ((backendExt.getState (← getEnv)).toList.map (mkConst ·))

end

end Basalt.PBT

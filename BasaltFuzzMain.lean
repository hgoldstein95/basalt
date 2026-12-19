/-
Copyright (c) 2026 Harrison Goldstein. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Michael Hicks
-/
module

public import Basalt.Combinators
public import Basalt.Fuzz.Literals
public import Basalt.Fuzz.Measure
public import Basalt.Fuzz.Runner
public import Basalt.IO.Backend
public import Basalt.PlausibleGen.Backend
public import BasaltFuzz.BuggyBST
public import BasaltFuzz.Staged

/-!
# `basalt-fuzz` executable entry point

Lean owns `main`: `PBT.dispatch` selects a named property and a backend and runs the campaign. This
module and everything it imports must stay Mathlib-free, since the executable links whatever it
imports; it is built by `fuzz-run/build.sh`, never by the default `lake build`.
-/

@[expose] public section

open Basalt.Fuzz Basalt.PBT RandomChoice

/-- Infrastructure self-test: a deliberately false property. Its failure lives on a distinct branch
(`fail` vs `pass`), so it is reachable by coverage-guided search — libFuzzer hits a byte `≥ 200`
quickly, the counterexample is reported, and the process crashes for libFuzzer to record. -/
def propThreshold [Gen G] : PropM G Unit :=
  forAll (chooseNat 0 255) (· < 200)

/-- The property registry, selected by the first non-flag CLI argument. `bst-*` are the worked BST
demo (`BasaltFuzz/BuggyBST.lean`): the `-buggy-*` ones have real bugs every backend can find,
and the others must never fail. `chain-*`, `long-*` and `needle-*` are the staged microbenchmarks
(`BasaltFuzz/Staged.lean`), the one place the backends differ by orders of magnitude; `long-*`
is the one whose difficulty is buffer length, and `needle-*` the one only a planted comparison
constant solves.

Each entry is a `Property`, so one registry serves every backend; `fun _ =>` is the explicit `G`
binder it asks for. -/
def properties : List (String × Property) :=
  [ ("threshold",            fun _ => propThreshold),
    ("bst-gen",              fun _ => BuggyBST.prop_genBST_isBST),
    ("bst-insert",           fun _ => BuggyBST.prop_insert_preserves_BST),
    ("bst-buggy-insert",     fun _ => BuggyBST.prop_insertBuggy_preserves_BST),
    ("bst-insert2",          fun _ => BuggyBST.prop_insert_two_distinct),
    ("bst-buggy-insert2",    fun _ => BuggyBST.prop_insertBuggy_two_distinct),
    ("bst-delete",           fun _ => BuggyBST.prop_delete_model),
    ("bst-buggy-delete",     fun _ => BuggyBST.prop_deleteBuggy_model),
    ("chain-2",              fun _ => Staged.propChain 2),
    ("chain-3",              fun _ => Staged.propChain 3),
    ("chain-4",              fun _ => Staged.propChain 4),
    ("long-16",              fun _ => Staged.propLong 16),
    ("long-32",              fun _ => Staged.propLong 32),
    ("long-64",              fun _ => Staged.propLong 64),
    ("needle",               fun _ => Staged.propNeedle 1),
    ("needle-2",             fun _ => Staged.propNeedle 2) ]

/-- `dispatch`'s default backend is the first one registered, which depends on import order. This
executable is a fuzzer, so it moves `fuzzBackend` to the front rather than listing the backends:
anything else tagged `@[basalt_backend]` is still offered. The targets' literals go to `--cmp`. -/
def main (args : List String) : IO Unit := do
  for n in harvested_literals% Staged BuggyBST do cmpLiteralImpl n.toUInt64
  let (fuzz, others) := (registered_backends% : List Backend).partition (·.name == fuzzBackend.name)
  dispatch "basalt-fuzz" properties args (fuzz ++ others)

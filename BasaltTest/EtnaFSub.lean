import Basalt.Examples.Etna.FSub
import Basalt.Structured.HostGen

open Basalt.Structured Basalt.Examples.Etna.FSub

/-! Etna ships no witnesses for System F<:, so the port is checked on generated terms: the bespoke
generator makes a term of the type it aims at, the correct implementation never falsifies a
property under either dialect, and sampling alone already falsifies some mutant. -/

#eval show IO Unit from do
  unless tasks.length == 36 do throw (IO.userError s!"{tasks.length} tasks, expected 36")
  let types : HostGenArrow IO (Nat × Env) Typ := exactTyp
  let terms : HostGenArrow IO (Nat × Env × Typ) (Option Term) := exactTerm
  let mut caught := false
  for _ in [:200] do
    let type ← types (5, .empty)
    let some t ← terms (5, .empty, type) | throw (IO.userError "bespoke made no term")
    unless typeCheck correct .empty t type do
      throw (IO.userError s!"bespoke made {repr t}, not of type {repr type}")
    for dialect in [Dialect.haskell, .rocq] do
      for p in properties do
        if p.holds { dialect } t == some false then
          throw (IO.userError s!"{repr dialect} {p.name} fails on the correct implementation: {repr t}")
        caught := caught || mutantNames.any fun (_, m) => p.holds { dialect, mutant := m } t == some false
  unless caught do throw (IO.userError "no mutant falsified by 200 bespoke terms")

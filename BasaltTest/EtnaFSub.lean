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

/-- Whether some application or type application of a binder sits under a binder. -/
def redexUnder (under : Bool) : Term → Bool
  | .var _ => false
  | .abs _ b | .tabs _ b => redexUnder true b
  | .app f a => (under && f matches .abs ..) || redexUnder under f || redexUnder under a
  | .tapp f _ => (under && f matches .tabs ..) || redexUnder under f

/- `bindersTerm` makes terms of the type it aims at, puts redexes under binders, which `exactTerm`
never does, and so falsifies a mutant that only fires on a free variable. -/
#eval show IO Unit from do
  let types : HostGenArrow IO (Nat × Env) Typ := exactTyp
  let terms : HostGenArrow IO (Nat × Env × Typ) (Option Term) := bindersTerm
  let olds : HostGenArrow IO (Nat × Env × Typ) (Option Term) := exactTerm
  let mutant : Impl := { dialect := .haskell, mutant := .tsubstTvarNoShift }
  let some multi := property? "MultiPreserve" | throw (IO.userError "no MultiPreserve")
  let mut under := false
  let mut caught := false
  for _ in [:500] do
    let type ← types (5, .empty)
    if let some t ← olds (5, .empty, type) then
      if redexUnder false t then throw (IO.userError s!"exactTerm made a redex under a binder: {repr t}")
    let some t ← terms (5, .empty, type) | throw (IO.userError "bindersTerm made no term")
    unless typeCheck correct .empty t type do
      throw (IO.userError s!"bindersTerm made {repr t}, not of type {repr type}")
    if multi.holds { dialect := .haskell } t == some false then
      throw (IO.userError s!"MultiPreserve fails on the correct implementation: {repr t}")
    under := under || redexUnder false t
    caught := caught || multi.holds mutant t == some false
  unless under do throw (IO.userError "bindersTerm made no redex under a binder in 500 terms")
  unless caught do throw (IO.userError "bindersTerm never falsified tsubst_tvar_no_shift in 500 terms")

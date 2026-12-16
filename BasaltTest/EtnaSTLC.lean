import Basalt.Examples.Etna.STLC
import Basalt.Structured.HostGen

open Basalt.Structured Basalt.Examples.Etna.STLC

/-! The STLC port agrees with Etna's: each of the 20 witnesses parses, is well typed, satisfies
the correct implementation, and falsifies its mutant; the bespoke generator's terms all have the
type it aimed at. -/

#eval show IO Unit from do
  unless tasks.length == 20 do throw (IO.userError s!"{tasks.length} tasks, expected 20")
  for (mutantName, propertyName, witness) in tasks do
    let some property := property? propertyName | throw (IO.userError s!"unknown {propertyName}")
    let some mutant := Mutant.ofName mutantName | throw (IO.userError s!"unknown {mutantName}")
    let some e := Expr.parse witness | throw (IO.userError s!"{mutantName}: witness does not parse")
    unless property.holds .base e == some true do
      throw (IO.userError s!"{mutantName}/{propertyName}: the correct implementation fails")
    unless property.holds mutant e == some false do
      throw (IO.userError s!"{mutantName}/{propertyName}: the witness does not falsify the mutant")

#eval show IO Unit from do
  let type : HostGenArrow IO Nat Typ := typGen
  let gen : HostGenArrow IO (List Typ × Typ × Nat) Expr := bespokeExpr
  for _ in [:300] do
    let t ← type 2
    let e ← gen ([], t, 5)
    unless getTyp [] e == some t do
      throw (IO.userError s!"bespoke made an ill-typed term {repr e} for {repr t}")

import Basalt.Examples.Etna.RBT
import Basalt.Structured.HostGen

open Basalt.Structured Basalt.Examples.Etna Basalt.Examples.Etna.RBT

/-! The red-black tree port agrees with Etna's: all 58 witnesses parse and satisfy the correct
implementation, and every one falsifies its mutant except the workload's placeholders for
`swap_bc`/`swap_cd` and the seven pinned in `wrongWitnesses`; generated trees take the arguments'
shape, and `inserts` trees are always red-black. -/

/-- Witnesses that do not falsify their mutant. The `(E 0 0 0)` ones have `k = k'`, where
`InsertDelete` holds for any `delete`; the others need no rebalancing. -/
def wrongWitnesses : List (String × String) :=
  [("delete_4", "InsertDelete"), ("insert_2", "InsertDelete"), ("insert_3", "InsertDelete"),
   ("no_balance_insert_1", "InsertDelete"), ("no_balance_insert_2", "InsertValid"),
   ("no_balance_insert_2", "DeleteInsert"), ("no_balance_insert_2", "InsertDelete")]

#eval show IO Unit from do
  unless tasks.length == 58 do throw (IO.userError s!"{tasks.length} tasks, expected 58")
  let mut wrong := []
  for t in tasks do
    let some p := property? t.property | throw (IO.userError s!"unknown {t.property}")
    let some m := Mutant.ofName t.mutant | throw (IO.userError s!"unknown {t.mutant}")
    let some a := Args.parse p.signature t.witness | throw (IO.userError s!"{t.mutant}: no parse")
    unless p.holds .base a == some true do
      throw (IO.userError s!"{t.mutant}/{t.property}: the correct implementation fails")
    if p.holds m a != some false && !(t.mutant == "swap_bc" || t.mutant == "swap_cd") then
      wrong := wrong ++ [(t.mutant, t.property)]
  unless wrong == wrongWitnesses do throw (IO.userError s!"witnesses that miss: {wrong}")

#eval show IO Unit from do
  let g : HostGenArrow IO (BST.Family × List BST.Kind) Args := args
  for family in [BST.Family.naive, .inserts, .bespoke] do
    for p in properties do
      let a ← g (family, p.signature)
      unless a.trees.length == 1 && a.keys.length + a.vals.length + 1 == p.signature.length do
        throw (IO.userError s!"{p.name}: wrong argument shape")
      if family == .inserts && !isRBT (a.tree 0) then
        throw (IO.userError s!"inserts made an invalid tree {repr (a.tree 0)}")

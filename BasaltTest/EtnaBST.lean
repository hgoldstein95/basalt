import Basalt.Examples.Etna.BST
import Basalt.Structured.HostGen

open Basalt.Structured Basalt.Examples.Etna.BST

/-! The BST port agrees with Etna's: each of the 52 witnesses parses by its property's signature and
satisfies the correct implementation, and all but `wrongWitnesses` falsify their mutant; and the generator families draw
arguments of the right shape, with `inserts` and `bespoke` trees always valid. -/

/-- The tasks whose Etna witness does not falsify the mutant under the workload's own Haskell
semantics (checked by hand for `insert_3/InsertUnion`, `delete_5/DeleteUnion`, `union_7/UnionValid`). -/
def wrongWitnesses : List (String × String) :=
  [("insert_2", "InsertDelete"), ("insert_3", "InsertDelete"), ("insert_3", "InsertUnion"),
   ("delete_4", "UnionDeleteInsert"), ("delete_5", "DeleteUnion"), ("delete_5", "UnionDeleteInsert"),
   ("union_7", "UnionValid"), ("union_7", "UnionDeleteInsert"), ("union_8", "DeleteUnion"),
   ("union_8", "UnionDeleteInsert")]

#eval show IO Unit from do
  unless tasks.length == 52 do throw (IO.userError s!"{tasks.length} tasks, expected 52")
  let mut wrong := []
  for task in tasks do
    let some property := property? task.property
      | throw (IO.userError s!"unknown property {task.property}")
    let some mutant := Mutant.ofName task.mutant
      | throw (IO.userError s!"unknown mutant {task.mutant}")
    let some args := Args.parse property.signature task.witness
      | throw (IO.userError s!"{task.mutant}/{task.property}: witness does not parse")
    unless property.holds .base args != some false do
      throw (IO.userError s!"{task.mutant}/{task.property}: the correct implementation fails")
    unless property.holds .base args == some true && property.holds mutant args == some false do
      wrong := wrong ++ [(task.mutant, task.property)]
  unless wrong == wrongWitnesses do
    throw (IO.userError s!"witnesses that do not falsify their mutant: {wrong}")

#eval show IO Unit from do
  let gen : HostGenArrow IO (Family × List Kind) Args := args
  for family in [Family.naive, .inserts, .bespoke] do
    for property in properties do
      for _ in [:20] do
        let drawn ← gen (family, property.signature)
        let count := fun k => (property.signature.filter (· == k)).length
        unless drawn.trees.length == count .tree && drawn.keys.length == count .key &&
            drawn.vals.length == count .val do
          throw (IO.userError s!"{family.name}/{property.name}: wrong argument shape")
        unless family == .naive || drawn.trees.all isBST do
          throw (IO.userError s!"{family.name}: an invalid tree")

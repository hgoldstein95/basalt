import Basalt.Examples.SystemF
import Basalt.Structured.Incremental

open Basalt.Structured.Incremental Basalt.Examples.SystemF

private abbrev Typed := Expr × FType
private abbrev Pieces := (Typed × Typed) × Expr

private def typedTerm : Replay Unit Typed :=
  ((Replay.arr (fun _ : Unit => 3)).seq Replay.choose).seq <|
    Replay.arr fun draw =>
      let index := draw % 2
      let type := FType.var index
      let argument := Expr.var index
      let term := if draw < 2 then argument else Expr.app (.abs type (.var 0)) argument
      (term, type)

private def body : Replay (FType × FType) Expr :=
  ((Replay.arr (fun (a, b) => if a = b then 1 else 0)).seq Replay.choose).seq
    (Replay.arr Expr.var)

private def program : Replay Unit Pieces :=
  let project : Replay (Typed × Typed) (FType × FType) :=
    Replay.arr fun (a, b) => (a.2, b.2)
  (typedTerm.both typedTerm).seq ((Replay.arr id).both (project.seq body))

private def valid (parts : Pieces) : Bool :=
  let ((a, b), c) := parts
  infer ambientDepth ambientContext a.1 == some a.2 &&
    infer ambientDepth ambientContext b.1 == some b.2 &&
    (infer ambientDepth (a.2 :: b.2 :: ambientContext) c).isSome

#eval show IO Unit from do
  let draws : Draws := fun path _ => if path == [1, 1, 1, 0, 1] then 1 else 0
  let cache := program.start draws ()
  let first : Patch := [([0, 0, 0, 1], 2)]
  let (edited, reused) := program.updateSameInput cache first
  let output := (program.read edited).val
  let (((a, aType), b), c) := output.value
  unless a == .app (.abs (.var 0) (.var 0)) (.var 0) && aType == .var 0 &&
      b == (.var 0, .var 0) && c == .var 1 && valid output.value do
    throw (IO.userError "unexpected same-type System F edit")
  unless reused.contains [0, 1] && reused.contains [1, 1, 1] &&
      output == program.eval (first.apply draws) () do
    throw (IO.userError "a same-type edit should reuse both B and the dependent body")
  IO.println s!"same-type edit reused {reused}; B at [0, 1], body at [1, 1, 1]"

  let second : Patch := [([0, 0, 0, 1], 3)]
  let (changed, reused) := program.updateSameInput edited second
  let output := (program.read changed).val
  let (((_, aType), _), c) := output.value
  unless aType == .var 1 && c == .var 0 && valid output.value &&
      reused.contains [0, 1] && !reused.contains [1, 1, 1] &&
      output == program.eval (second.apply (first.apply draws)) () do
    throw (IO.userError "a new type should rerun the dependent body and still reuse B")
  IO.println s!"type-changing edit reused {reused}"

private def switch : Replay Bool Nat :=
  let arm := (Replay.arr (fun _ : Bool => 20)).seq Replay.choose
  Replay.branch id arm arm

#eval show IO Unit from do
  let draws : Draws := fun _ _ => 0
  let patch : Patch := [([0, 1], 17)]
  let before := switch.start draws false
  let (edited, reused) := switch.updateSameInput before patch
  unless reused == [[1]] && (switch.read edited).val == (switch.read before).val do
    throw (IO.userError "editing a dormant arm changed the active branch")
  let (activated, reused) := switch.update edited [] true
  unless reused.isEmpty && (switch.read activated).val.value == 17 &&
      (switch.read activated).val == switch.eval (patch.apply draws) true do
    throw (IO.userError "switching branches did not use the previously dormant edit")
  IO.println "dormant-arm edit reused the active branch, then produced 17 when activated"

private def recursive (fuel : Nat) : Replay Nat Nat :=
  Replay.iterate (Replay.arr (fun _ => 0)) (fun self =>
    let tail := (Replay.arr (· - 1)).seq self
    let nonzero := (Replay.choose.both tail).seq (Replay.arr fun (head, sum) => head + sum)
    Replay.branch (· != 0) nonzero (Replay.arr fun _ => 0)) fuel

#eval show IO Unit from do
  let arrow := recursive 4
  let draws : Draws := fun path _ => path.length
  let patch : Patch := [([0, 0, 0], 7), ([0, 0, 1, 1, 0, 0, 0], 8), ([0, 0, 0], 1)]
  for before in [:6] do
    for after in [:6] do
      let cache := arrow.start draws before
      let (edited, _) := arrow.update cache patch after
      unless (arrow.read edited).val == arrow.eval (patch.apply draws) after do
        throw (IO.userError "incremental bounded recursion disagrees with fresh execution")
  IO.println "bounded recursion agreed with fresh replay on 36 input transitions"

#print axioms Replay.update_correct
#print axioms Replay.updateSameInput_correct

-- Functions have no general decidable equality.
private def throughFunction : Replay Unit Nat :=
  let makeFunction := ((Replay.arr (fun _ : Unit => 10)).seq Replay.choose).seq
    (Replay.arr fun (offset : Nat) => fun (x : Nat) => x + offset)
  makeFunction.seq (Replay.arr fun f => f 2)

#eval show IO Unit from do
  let draws : Draws := fun _ _ => 0
  let cache := throughFunction.start draws ()
  let patch : Patch := [([0, 0, 1], 4)]
  let (edited, reused) := throughFunction.updateSameInput cache patch
  let actual := (throughFunction.read edited).val
  unless actual.value == 6 && actual == throughFunction.eval (patch.apply draws) () &&
      !reused.contains [1] do
    throw (IO.userError "fallback replay through a function value disagrees with fresh evaluation")
  IO.println "function-valued intermediate recomputed without DecidableEq"

private def decreasingBody (n : Nat)
    (recur : (m : Nat) → m < n → Replay Unit Nat) : Replay Unit Nat :=
  match n with
  | 0 => Replay.arr (fun _ => 0)
  | n + 1 =>
    let chooseNext := (Replay.arr (fun _ : Unit => n)).seq Replay.choose
    chooseNext.seq (Replay.dispatch fun drawn =>
      (recur (min drawn n) (Nat.lt_succ_of_le (Nat.min_le_right ..))).seq
        (Replay.arr (· + 1)))

private def decreasing : Replay Nat Nat :=
  Replay.dispatch (Replay.fixDecreasing id decreasingBody)

#eval show IO Unit from do
  let draws : Draws := fun _ _ => 0
  let cache := decreasing.start draws 10
  let patch : Patch := [([0, 1], 9)]
  let (edited, _) := decreasing.updateSameInput cache patch
  let actual := (decreasing.read edited).val
  unless (decreasing.read cache).val.value == 1 && actual.value == 2 &&
      actual == decreasing.eval (patch.apply draws) 10 do
    throw (IO.userError "draw-dependent recursion disagrees with fresh evaluation")
  IO.println "fuel-free recursion changed its call depth after a draw edit"

import Basalt.Examples.SystemFSampling
import Basalt.Structured.HostGen
import Basalt.Structured.HostArrow

open Basalt.Structured Basalt.Structured.Incremental Basalt.Examples.SystemF

private abbrev Typed := Expr × FType

private def identityType : FType := .all (.arrow (.var 0) (.var 0))
private def context : List FType := [identityType, .var 0]

private class SystemFFragmentPure (P : Type → Type → Type) where
  headBound : P Unit Nat
  head : P Nat Typed
  isUniversal : P Typed Bool
  keep : P Typed Typed
  argumentBound : P Typed Nat
  instantiate : P Nat Typed

private instance : SystemFFragmentPure LeanFn where
  headBound _ := 1
  head index := (.var index, context[index]?.getD (.var 0))
  isUniversal := fun (_, type) => match type with
    | .all _ => true
    | _ => false
  keep := id
  argumentBound _ := 1
  instantiate index :=
    let argument := FType.var index
    (.typeApp (.var 0) argument, .arrow argument argument)

private def fragment [HostArrow G P] [SystemFFragmentPure P] : G Unit (Typed × Typed) :=
  let head : G Unit Typed :=
    HostArrow.seq (HostArrow.seq (HostArrow.pure SystemFFragmentPure.headBound) HostArrow.choose)
      (HostArrow.pure SystemFFragmentPure.head)
  let instantiate : G Typed Typed :=
    HostArrow.seq (HostArrow.pure SystemFFragmentPure.argumentBound)
      (HostArrow.seq HostArrow.choose (HostArrow.pure SystemFFragmentPure.instantiate))
  let eliminate := HostArrow.branch SystemFFragmentPure.isUniversal instantiate
    (HostArrow.pure SystemFFragmentPure.keep)
  HostArrow.both (HostArrow.seq head eliminate) head

private def events (path : Address) : Trace → List Event
  | .pure => []
  | .choice bound value => [.choice path bound value]
  | .seq left right | .both left right =>
    events (path ++ [0]) left ++ events (path ++ [1]) right
  | .call body => .call path :: events (path ++ [0]) body
  | .branch left body =>
    .branch path left :: events (path ++ [if left then 0 else 1]) body

private def valid (term : Typed) : Bool :=
  infer 2 context term.1 == some term.2

#eval show IO Unit from do
  let traced : TraceArrow Unit (Typed × Typed) := fragment
  let replay : Replay Unit (Typed × Typed) := fragment
  let headAddress := [0, 0, 0, 1]
  let argumentAddress := [0, 1, 0, 1, 0]
  let draws : Draws := fun path _ => if path == headAddress || path == argumentAddress then 1 else 0
  let patch : Patch := [(headAddress, 0)]
  let traceFrom (source : Draws) := traced.runWithChoices 0 () fun path bound =>
    source path bound % (bound + 1)

  let snapshot := replay.snapshot draws ()
  let (before, beforeEvents) ← traceFrom draws
  unless before == snapshot.read.value && beforeEvents == events [] snapshot.read.trace &&
      before.1 == (.var 1, .var 0) && !beforeEvents.contains (.choice argumentAddress 1 1) do
    throw (IO.userError "shared generator baseline disagrees or the branch was already active")

  let (edited, reused) := snapshot.updateSameInput patch
  let (after, afterEvents) ← traceFrom (patch.apply draws)
  unless after == edited.read.value && afterEvents == events [] edited.read.trace &&
      afterEvents.contains (.choice argumentAddress 1 1) &&
      after.1 == (.typeApp (.var 0) (.var 1), .arrow (.var 1) (.var 1)) &&
      valid after.1 && valid after.2 && reused.contains [1] do
    throw (IO.userError "shared generator diverged or replay missed the independent sibling")
  IO.println "shared System F generator: same values and events, dormant choice activated, sibling [1] reused"

open Basalt.Examples.SystemF.Sampling in
#eval show IO Unit from do
  for n in [:16] do
    let seed := n.toUInt64
    let request := { startRequest with size := 1 + n % 4 }
    let mut snapshot := startReplay seed request
    let mut source : AddressedRandomness := { seed }
    let (original, recorded) ← programs.runAddressed replayFuel request source
    unless original == snapshot.read.value && recorded == events [] snapshot.read.trace do
      throw (IO.userError s!"full sampler baseline disagreed at seed {seed}")
    let left := [0, 1, 0]
    let right := [0, 1, 1]
    let some (site, bound) := (drawSites recorded).toList.find? (left.isPrefixOf ·.1)
      | throw (IO.userError "the full sampler did not choose a left-hand constructor")
    unless bound == 6 do
      throw (IO.userError "expected the left-hand term constructor choice")
    for tag in [:bound + 1] do
      let (edited, reused) := snapshot.updateSameInput [(site, tag)]
      snapshot := edited
      source := source.setChoice site (.value tag)
      let (fresh, trace) ← programs.runAddressed replayFuel request source
      unless fresh == snapshot.read.value && trace == events [] snapshot.read.trace &&
          reused.contains right do
        throw (IO.userError s!"full sampler edit disagreed at seed {seed}, constructor {tag}")
      let bodyContext := (bodyRequest request fresh.left fresh.right).context
      unless infer request.depth request.context fresh.left.term == some fresh.left.type &&
          infer request.depth request.context fresh.right.term == some fresh.right.type &&
          infer request.depth bodyContext fresh.body.term == some fresh.body.type do
        throw (IO.userError s!"full sampler produced an ill-typed result at seed {seed}")
  IO.println "full recursive System F sampler: 16 SplitMix seeds, 112 chained constructor edits, identical values and events, independent sibling reused on every edit"

#eval show IO Unit from do
  let tape : AddressedRandomness := { seed := 0, overrides := [([0], .value 2)] }
  let arrow := TraceArrow.both (TraceArrow.choose.withLocalTape tape) TraceArrow.choose
  let (value, trace) ← arrow.runWithChoices 0 3 (fun _ _ => 1)
  unless value == (2, 1) && trace == [.choice [0] 3 2, .choice [1] 3 1] do
    throw (IO.userError "a local tape did not restore the enclosing draw source")

private def lexicographic [HostArrow G LeanFn] [HostCalls G] : G (Nat × Nat) Nat :=
  HostCalls.fixWellFounded fun input recur =>
    let increment (rest : G Unit Nat) := HostArrow.seq rest (HostArrow.arr (· + 1))
    match input with
    | (0, 0) => HostArrow.arr (fun _ => 0)
    | (outer, inner + 1) =>
      increment (recur (outer, inner) (Prod.Lex.right _ (Nat.lt_succ_self inner)))
    | (outer + 1, 0) =>
      let draw : G Unit Nat := HostArrow.seq (HostArrow.arr (fun _ => 3)) HostArrow.choose
      increment (HostArrow.seq draw (HostCalls.dispatch fun inner =>
        recur (outer, inner) (Prod.Lex.left _ _ (Nat.lt_succ_self outer))))

#eval show IO Unit from do
  let traced : TraceArrow (Nat × Nat) Nat := lexicographic
  let replay : Replay (Nat × Nat) Nat := lexicographic
  let gen : HostGenArrow IO (Nat × Nat) Nat := lexicographic
  let input := (1, 0)
  let draws : Draws := fun _ _ => 0
  let patch : Patch := [([0, 0, 0, 1], 3)]
  let before := replay.snapshot draws input
  let (edited, _) := before.updateSameInput patch
  let (tracedValue, trace) ← traced.runWithChoices 0 input (patch.apply draws)
  let generated ← gen input
  unless before.read.value == 1 && edited.read.value == 4 &&
      edited.read.value == tracedValue && events [] edited.read.trace == trace &&
      1 ≤ generated && generated ≤ 4 do
    throw (IO.userError "lexicographic recursion disagreed across interpreters")
  IO.println "lexicographic recursion ran through tracing, replay, and Basalt Gen; editing the reset draw changed the call depth"

open Lean.Order in
private def countdown : HostGenArrow IO Nat Nat :=
  HostGenArrow.fix (fun recur n => if n = 0 then pure 7 else recur (n - 1)) (by
    intro f g less n
    dsimp only
    split
    · exact PartialOrder.rel_refl
    · exact less (n - 1))

#eval show IO Unit from do
  let result ← countdown 20
  unless result == 7 do
    throw (IO.userError "Basalt least-fixed-point interpretation did not unfold")
  IO.println "Basalt Gen least-fixed-point recursion ran without fuel or a decreasing-call proof"

open Basalt.Examples.SystemF.Sampling in
#eval show IO Unit from do
  let generator : HostGenArrow IO Request Sample := samplePrograms
  let sample ← generator startRequest
  let request := bodyRequest startRequest sample.left sample.right
  unless infer startRequest.depth startRequest.context sample.left.term == some sample.left.type &&
      infer startRequest.depth startRequest.context sample.right.term == some sample.right.type &&
      infer request.depth request.context sample.body.term == some sample.body.type do
    throw (IO.userError "full System F sampler produced an ill-typed Basalt sample")
  IO.println "full System F sampler ran through Basalt Gen and passed the type checker"

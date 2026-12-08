import Basalt.Structured.HostElab
import Basalt.Structured.HostGen
import Basalt.Examples.SystemFSampling

open Basalt.Structured Basalt.Structured.Incremental Basalt.Examples.SystemF
open Basalt.Examples.SystemF.Sampling

private structure Plain (α β : Type) where
  run : α → β

private instance : HostLift Plain where
  lift := Plain.mk

private instance : HostSeq Plain where
  seq f g := ⟨g.run ∘ f.run⟩

private def stringLength [HostLift G] : G String Nat :=
  host_generator[G] fun input => pure input.length

/-- A separate module can define its own capability and source syntax. -/
private class HostBoost (G : Type → Type → Type) where
  boost : G Nat Nat

private instance : HostBoost Plain where
  boost := ⟨(· + 100)⟩

syntax "boost_value(" term ")" : term
macro_rules
  | `(term| boost_value($input)) => `(term| host_call(HostBoost.boost, $input))

private def lengthBoost [HostLift G] [HostSeq G] [HostBoost G] : G String Nat :=
  host_generator[G] fun input => boost_value(input.length)

example : (stringLength (G := Plain)).run "arrow" = 5 := rfl
example : (lengthBoost (G := Plain)).run "arrow" = 105 := rfl

private def paired [HostLift G] [HostSeq G] [HostBoth G] [HostChoose G] : G Nat (Nat × Nat) :=
  host_generator[G] fun input => host_both(choose input, choose input)

private def shadowed [HostLift G] [HostSeq G] [HostBoth G] [HostChoose G] :
    G Nat (Nat × Nat) :=
  host_generator[G] fun input => do
    let input := input + 1
    let value ← choose input
    let input := input + 1
    return (input, value)

private def typeChain [HostLift G] [HostSeq G] [HostBoth G] [HostBranch G] [HostChoose G]
    [HostSizedRecursion G] : G Request FType :=
  host_generator[G] rec self input with (input.size + 1,
      HostLift.lift (G := G) (fun _ : Request => FType.var 0)) => do
    if input.size == 0 then
      let index ← choose (input.depth - 1)
      return FType.var index
    else
      let child ← self input.underType
      return FType.all child

private def handWritten : TraceArrow Request FType :=
  TraceArrow.fix fun self =>
    let bind {β : Type} (source : TraceArrow Request β) (finish : Request × β → FType) :=
      (TraceArrow.both (TraceArrow.arr id) source).seq (TraceArrow.arr finish)
    TraceArrow.branch (fun request => request.size == 0)
      (bind ((TraceArrow.arr fun request : Request => request.depth - 1).seq TraceArrow.choose)
        (fun (_, index) => FType.var index))
      (bind ((TraceArrow.arr Request.underType).seq self)
        (fun (_, child) => FType.all child))

#eval show IO Unit from do
  let pair : TraceArrow Nat (Nat × Nat) := paired
  let (values, trace) ← pair.runWithChoices 0 8 (fun path _ => if path == [0, 1] then 1 else 2)
  unless values == (1, 2) && trace == [.choice [0, 1] 8 1, .choice [1, 1] 8 2] do
    throw (IO.userError "host_both did not preserve separate child addresses")
  let shadow : TraceArrow Nat (Nat × Nat) := shadowed
  let (values, trace) ← shadow.runWithChoices 0 8 (fun _ _ => 3)
  unless values == (10, 3) && trace.length == 1 do
    throw (IO.userError "host bindings failed to share a draw or preserve shadowing")
  let traced : TraceArrow Request FType := typeChain
  let replay : Replay Request FType := typeChain
  let gen : HostGenArrow IO Request FType := typeChain
  for n in [:5] do
    let request := { startRequest with size := n }
    let draws : Draws := AddressedRandomness.seededChoice n.toUInt64
    let (value, events) ← traced.runWithChoices replayFuel request draws
    let (expected, expectedEvents) ← handWritten.runWithChoices replayFuel request draws
    let sampled ← gen request
    unless value == expected && events == expectedEvents && value == (replay.eval draws request).value &&
        wellScoped request.depth sampled do
      throw (IO.userError "host recursive syntax disagreed with the hand-written generator")
  IO.println "host notation preserved binding, choice, and call addresses; the recursive generator ran through tracing, Replay, and Basalt Gen"

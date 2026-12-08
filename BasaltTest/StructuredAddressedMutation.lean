import Basalt.Structured.Elab
import Basalt.Structured.Replay

open Basalt.Structured

private def left [ArrowLanguage P G] : G .nat .nat :=
  generator[P, G] fun unused => do
    let selector ← choose 1
    if selector == 0 then
      return 0
    else
      choose 99

private def right [ArrowLanguage P G] : G .nat .nat :=
  generator[P, G] fun unused => choose 1000

private def paired [ArrowLanguage P G] : G .nat (.prod .nat .nat) :=
  ArrowLanguage.both (P := P) (left (P := P)) (right (P := P))

private def choiceAt (path : Address) (trace : List Event) : Option Event :=
  trace.find? fun event => match event with
    | .choice address _ _ => address == path
    | _ => false

private def leftChoices (trace : List Event) : Nat :=
  (trace.filter fun event => match event with
    | .choice (0 :: _) _ _ => true
    | _ => false).length

#eval show IO Unit from do
  let arrow := paired (P := Function) (G := Traced)
  let seed : AddressedRandomness := { seed := 42 }
  let (_, discovery) ← runAddressed arrow 1 0 seed
  let some (.choice selector 1 _) := discovery.find? (fun event =>
    match event with | .choice (0 :: _) 1 _ => true | _ => false)
    | throw (IO.userError "did not find the branch selector")
  let some (.choice sibling 1000 _) := discovery.find? (fun event =>
    match event with | .choice (1 :: _) 1000 _ => true | _ => false)
    | throw (IO.userError "did not find the right-hand choice")
  let before := seed.setChoice selector (.value 0)
  let after := before.setChoice selector (.value 1)
  let (original, originalTrace) ← runAddressed arrow 1 0 before
  let (mutated, mutatedTrace) ← runAddressed arrow 1 0 after
  unless leftChoices originalTrace == 1 && leftChoices mutatedTrace == 2 do
    throw (IO.userError "edit did not introduce a new draw on the left")
  unless original.2 == mutated.2 && choiceAt sibling originalTrace == choiceAt sibling mutatedTrace do
    throw (IO.userError "changing the left branch changed the right-hand draw")
  let code := (paired (P := Pure) (G := Code)).build 0
  let (captured, capturedTrace) ← executeAddressed code 1 0 after
  unless captured == mutated && capturedTrace == mutatedTrace do
    throw (IO.userError "direct and captured addressed runs disagree")
  let reseeded := after.setChoice sibling (.seed 17)
  let (_, reseededTrace) ← runAddressed arrow 1 0 reseeded
  let withoutRight := fun trace : List Event => trace.filter fun event =>
    match event with
    | .choice address _ _ => address != sibling
    | _ => true
  unless choiceAt sibling reseededTrace ==
      some (.choice sibling 1000 ((SplitMix.ofSeed 17).randNat 0 1000).1) &&
      withoutRight reseededTrace == withoutRight mutatedTrace do
    throw (IO.userError "reseeding one address had effects outside that address")

  let parent := (after.reseedRegion [0, 1] 23).setChoice selector (.value 0)
  let (_, parentTrace) ← runAddressed arrow 1 0 parent
  let mut sawNewChoice := false
  for regionSeed in [:16] do
    let localSeed := regionSeed.toUInt64
    let edited := parent.reseedRegion [0] localSeed
    let (expected, expectedTrace) ← runAddressed
      (left (P := Function) (G := Traced)) 1 0 { seed := localSeed }
    let (actual, actualTrace) ← runAddressed arrow 1 0 edited
    let localTrace := actualTrace.filterMap fun event => match event with
      | .choice (0 :: path) bound value => some (.choice path bound value)
      | .branch (0 :: path) decision => some (.branch path decision)
      | _ => none
    unless actual.1 == expected && localTrace == expectedTrace &&
        choiceAt sibling actualTrace == choiceAt sibling parentTrace do
      throw (IO.userError "reseeded region did not behave like a fresh standalone computation")
    if leftChoices actualTrace > leftChoices parentTrace then sawNewChoice := true
    let forced := edited.setChoice selector (.value 0)
    let (_, forcedTrace) ← runAddressed arrow 1 0 forced
    unless leftChoices forcedTrace == 1 do
      throw (IO.userError "a subsequent point edit did not take precedence")
  unless sawNewChoice do
    throw (IO.userError "region test did not exercise a newly active draw")

private def dependent : Traced .nat .nat :=
  generator[Function, Traced] fun unused => do
    let limit ← choose 1
    choose limit

#eval show IO Unit from do
  let arrow := paired (P := Function) (G := Traced)
  let original : AddressedRandomness := { seed := 95 }
  let (_, trace) ← runAddressed arrow 1 0 original
  let some (.choice selector 1 _) := trace.find? (fun event =>
    match event with | .choice (0 :: _) 1 _ => true | _ => false)
    | throw (IO.userError "missing selector for stream swap")
  let (before, trace) ← runAddressed arrow 1 0 (original.setChoice selector (.value 1))
  let [.choice _ 1 _, .choice payload 99 _, .choice sibling 1000 _] :=
    trace.filter (fun event => match event with | .choice _ _ _ => true | _ => false)
    | throw (IO.userError "missing unequal-bound choices for stream swap")
  let assigned := ((original.setChoice selector (.value 1)).setChoice
    payload (.seed 17)).setChoice sibling (.seed 29)
  let swapped := assigned.swapChoiceStreams payload sibling
  let expected := (((SplitMix.ofSeed 29).randNat 0 99).1, ((SplitMix.ofSeed 17).randNat 0 1000).1)
  let .ok preview := assigned.previewChoiceSwap (payload, 99) (sibling, 1000)
    | throw (IO.userError "swap preview failed")
  let (output, outputTrace) ← runAddressed arrow 1 0 swapped
  unless preview == expected && output == expected &&
      choiceAt selector outputTrace == some (.choice selector 1 1) do
    throw (IO.userError "swapped draws did not sample in their destination ranges")
  let base := original.setChoice selector (.value 1)
  let (restored, _) ← runAddressed arrow 1 0
    ((base.swapChoiceStreams payload sibling).swapChoiceStreams payload sibling)
  unless restored == before do
    throw (IO.userError "swapping inherited streams twice did not restore their draws")

#eval show IO Unit from do
  let localTape : AddressedRandomness := {
    seed := 0, overrides := [([0], .value 1), ([1], .value 37)] }
  let outerTape : AddressedRandomness := {
    seed := 0, overrides := [([0], .value 713)] }
  let withTape : Traced .nat (.prod .nat .nat) :=
    TraceArrow.both ((left (P := Function) (G := Traced)).withLocalTape localTape)
      (right (P := Function) (G := Traced))
  let (values, trace) ← runPositioned withTape 1 0 outerTape
  unless values == (37, 713) && leftChoices trace == 2 do
    throw (IO.userError "the local tape consumed or changed the enclosing tape")
  let (replayed, events) ← runTraced withTape 1 0 (some trace)
  unless replayed == values && events == trace do
    throw (IO.userError "strict replay did not reproduce the scoped tape run")

private def swapOrFail (randomness : AddressedRandomness) (first second : Address) :
    IO AddressedRandomness :=
  match randomness.swapRegions first second with
  | .ok swapped => pure swapped
  | .error message => throw (IO.userError message)

#eval show IO Unit from do
  let subtree := left (P := Function) (G := Traced)
  let arrow := ArrowLanguage.both (P := Function) subtree subtree
  let original : AddressedRandomness := { seed := 95 }
  let (_, trace) ← runAddressed arrow 1 0 original
  let [.choice (0 :: selector) 1 _] := trace.filter (fun event =>
    match event with | .choice (0 :: _) 1 _ => true | _ => false)
    | throw (IO.userError "missing subtree selector")
  let active := (original.setChoice (0 :: selector) (.value 1)).setChoice
    (1 :: selector) (.value 1)
  let (recipient, trace) ← runAddressed arrow 1 0 active
  let [.choice (0 :: payload) 99 _] := trace.filter (fun event =>
    match event with | .choice (0 :: _) 99 _ => true | _ => false)
    | throw (IO.userError "missing subtree payload")
  let edited := (active.setChoice (0 :: payload) (.value 13)).reseedRegion (1 :: payload) 32
  let (before, beforeTrace) ← runAddressed arrow 1 0 edited
  let snapshot := edited.captureRegion [0]
  let (copied, _) ← runAddressed arrow 1 0 (active.installRegion [1] snapshot)
  unless copied == (recipient.1, 13) do
    throw (IO.userError "transplant did not copy the forced donor choices")
  let swapped ← swapOrFail edited [0] [1]
  let (after, afterTrace) ← runAddressed arrow 1 0 swapped
  unless after == (before.2, before.1) &&
      choiceAt (0 :: payload) afterTrace ==
        some (.choice (0 :: payload) 99 before.2) do
    throw (IO.userError "swap did not move the nested reseed and point override")
  let restored ← swapOrFail swapped [0] [1]
  let (_, restoredTrace) ← runAddressed arrow 1 0 restored
  unless restoredTrace == beforeTrace do
    throw (IO.userError "swapping twice did not restore the original draws")
  match edited.swapRegions [0] (0 :: payload) with
  | .ok _ => throw (IO.userError "overlapping regions should be rejected")
  | .error _ => pure ()

private def branchDraw : Traced .bool .nat :=
  let draw := generator[Function, Traced] fun _unused => choose 100
  ArrowLanguage.branch (P := Function) (fun b => b) draw draw

#eval show IO Unit from do
  let original : AddressedRandomness := { seed := 95 }
  let (leftValue, _) ← runAddressed branchDraw 1 true original
  let (rightValue, _) ← runAddressed branchDraw 1 false original
  let swapped ← swapOrFail original [0] [1]
  let (sameBranch, trace) ← runAddressed branchDraw 1 true swapped
  let (otherBranch, _) ← runAddressed branchDraw 1 false swapped
  unless sameBranch == rightValue && otherBranch == leftValue &&
      trace.head? == some (.branch [] true) do
    throw (IO.userError "branch swap did not exchange just the arm streams")

#eval show IO Unit from do
  let first := generator[Function, Traced] fun _unused => choose 15
  let next := generator[Function, Traced] fun bound => choose bound
  let boundDraw : Traced .nat .nat := ArrowLanguage.seq (P := Function) first next
  let original : AddressedRandomness := { seed := 95 }
  let swapped ← swapOrFail ((original.reseedRegion [0] 23).reseedRegion [1] 11) [0] [1]
  let (bound, _) ← runAddressed first 1 0 { seed := 11 }
  let (expected, _) ← runAddressed next 1 bound { seed := 23 }
  let (actual, _) ← runAddressed boundDraw 1 0 swapped
  unless actual == expected do
    throw (IO.userError "swapped bind continuation did not sample using its new input")

#eval show IO Unit from do
  let seed : AddressedRandomness := { seed := 7 }
  let (_, initial) ← runAddressed dependent 1 0 seed
  let [.choice first 1 _, .choice second _ _] := initial
    | throw (IO.userError "unexpected trace for dependent choice")
  let edited := (seed.setChoice second (.seed 17)).setChoice first (.value 0)
  let (smallValue, smallTrace) ← runAddressed dependent 1 0 edited
  let (largeValue, largeTrace) ← runAddressed dependent 1 0 (edited.setChoice first (.value 1))
  unless smallValue == 0 && largeValue == ((SplitMix.ofSeed 17).randNat 0 1).1 &&
      choiceAt second smallTrace == some (.choice second 0 smallValue) &&
      choiceAt second largeTrace == some (.choice second 1 largeValue) do
    throw (IO.userError "the continuation did not reuse its stream with the new range")

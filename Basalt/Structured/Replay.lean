import Basalt.Structured.Prototype

/-! Typed-syntax execution and strict structural trace/replay.
Addresses describe interpreter traversal and are stable only for unchanged syntax.
-/
namespace Basalt.Structured

abbrev Address := List Nat

inductive Event where
  | choice : Address → Nat → Nat → Event
  | branch : Address → Bool → Event
  | observation : Address → Bool → Event
  | call : Address → Event
  deriving BEq, Repr

/-- Override either a choice's random stream or its result. Seed and stream
overrides sample using the range encountered on this execution. -/
inductive ChoiceOverride where
  | seed (value : UInt64)
  | stream (state : SplitMix)
  | value (value : Nat)
  deriving Repr

/-- A run's choices come from its seed and their structural addresses.
An override affects exactly one address. Overrides at inactive addresses are retained
until explicitly replaced or cleared by a region reseed. -/
structure AddressedRandomness where
  seed : UInt64
  overrides : List (Address × ChoiceOverride) := []
  private regions : List (Address × SplitMix) := []
  deriving Repr

def AddressedRandomness.setChoice (run : AddressedRandomness) (address : Address)
    (replacement : ChoiceOverride) : AddressedRandomness :=
  { run with overrides := (address, replacement) :: run.overrides.filter (·.1 != address) }

private def AddressedRandomness.clearRegion (run : AddressedRandomness)
    (region : Address) : AddressedRandomness :=
  { run with
    overrides := run.overrides.filter fun (path, _) => !region.isPrefixOf path
    regions := run.regions.filter fun (path, _) => !region.isPrefixOf path }

/-- Start fresh randomness at a structural prefix, including for choices that
become active later. Clear older overrides inside the region. Later edits may
override a choice or a smaller region, and disjoint regions keep their streams. -/
def AddressedRandomness.reseedRegion (run : AddressedRandomness) (region : Address)
    (seed : UInt64) : AddressedRandomness :=
  let cleared := run.clearRegion region
  { cleared with regions := (region, SplitMix.ofSeed seed) :: cleared.regions }

/-- The left split is child zero. Remaining children are taken from successive
right splits, so a recursion group can have more than two children. -/
private def childStream : Nat → SplitMix → SplitMix
  | 0, stream => (stream.split).1
  | index + 1, stream => childStream index (stream.split).2

private def AddressedRandomness.streamAt (run : AddressedRandomness) (path : Address) : SplitMix :=
  let (region, stream) := match run.regions.find? (fun (region, _) => region.isPrefixOf path) with
    | some entry => entry
    | none => ([], SplitMix.ofSeed run.seed)
  (path.drop region.length).foldl (fun parent child => childStream child parent) stream

private def AddressedRandomness.choiceStream (run : AddressedRandomness) (path : Address) :
    SplitMix :=
  match run.overrides.lookup path with
  | some (.seed seed) => SplitMix.ofSeed seed
  | some (.stream stream) => stream
  | _ => run.streamAt path

/-- Swap the random streams at two choices. A forced value is replaced by the
incoming stream, and its outgoing stream comes from the enclosing region.
Descendants and other choices keep their own streams. -/
def AddressedRandomness.swapChoiceStreams (run : AddressedRandomness)
    (first second : Address) : AddressedRandomness :=
  if first == second then run
  else
    (run.setChoice first (.stream (run.choiceStream second))).setChoice second
      (.stream (run.choiceStream first))

/-- A region's effective root stream and overrides, relative to that region. -/
structure RegionRandomness where
  private root : SplitMix
  private overrides : List (Address × ChoiceOverride)
  private nested : List (Address × SplitMix)

/-- Snapshot a region without retaining the surrounding run. -/
def AddressedRandomness.captureRegion (run : AddressedRandomness) (source : Address) :
    RegionRandomness :=
  let relative := fun (path : Address) => path.drop source.length
  let overrides := run.overrides.filterMap fun (path, value) =>
    if source.isPrefixOf path then some (relative path, value) else none
  let nested := run.regions.filterMap fun (path, stream) =>
    if source.isPrefixOf path && path != source then some (relative path, stream) else none
  ⟨run.streamAt source, overrides, nested⟩

/-- Install a saved region at a new address. The computation still uses its
current input, and copied fixed values must fit the bounds it encounters. -/
def AddressedRandomness.installRegion (run : AddressedRandomness) (target : Address)
    (snapshot : RegionRandomness) : AddressedRandomness :=
  let cleared := run.clearRegion target
  let rebase {α : Type} (entry : Address × α) := (target ++ entry.1, entry.2)
  { cleared with
    overrides := snapshot.overrides.map rebase ++ cleared.overrides
    regions := snapshot.nested.map rebase ++ (target, snapshot.root) :: cleared.regions }

/-- Copy the donor's region randomness onto the target. -/
def AddressedRandomness.transplantRegion (run : AddressedRandomness) (target : Address)
    (donor : AddressedRandomness) (source : Address) : AddressedRandomness :=
  run.installRegion target (donor.captureRegion source)

/-- Exchange two disjoint regions using their original streams and overrides.
An address can be swapped with itself. Strictly overlapping regions are ambiguous. -/
def AddressedRandomness.swapRegions (run : AddressedRandomness) (first second : Address) :
    Except String AddressedRandomness :=
  if first == second then .ok run
  else if first.isPrefixOf second || second.isPrefixOf first then
    .error "cannot swap overlapping randomness regions"
  else .ok ((run.transplantRegion first run second).transplantRegion second run first)

private def AddressedRandomness.draw (run : AddressedRandomness) (path : Address)
    (hi : Nat) : Except String Nat :=
  match run.overrides.lookup path with
  | some (.value value) =>
    if value ≤ hi then .ok value else .error s!"choice override at {repr path} exceeds its current range"
  | some (.seed localSeed) => .ok ((SplitMix.ofSeed localSeed).randNat 0 hi).1
  | some (.stream stream) => .ok (stream.randNat 0 hi).1
  | none => .ok ((run.streamAt path).randNat 0 hi).1

/-- The bounded draw used by an addressed run with a seed and no overrides. -/
def AddressedRandomness.seededChoice (seed : UInt64) (path : Address) (bound : Nat) : Nat :=
  ((({ seed } : AddressedRandomness).streamAt path).randNat 0 bound).1

/-- Preview a swap using the bounds at the two observed sites. A replay can
change downstream bounds or skip a site when one of these draws changes. -/
def AddressedRandomness.previewChoiceSwap (run : AddressedRandomness)
    (first second : Address × Nat) : Except String (Nat × Nat) := do
  if first.1 == second.1 then
    return (← run.draw first.1 first.2, ← run.draw second.1 second.2)
  return (((run.choiceStream second.1).randNat 0 first.2).1,
    ((run.choiceStream first.1).randNat 0 second.2).1)

private structure MutationReplay where
  remaining : List Event
  values : List (Address × Nat)

private def samePath (previous actual : Event) : Bool :=
  match previous, actual with
  | .choice old _ _, .choice path _ _ => old == path
  | _, _ => previous == actual

structure TraceState where
  /-- `none` records; `some events` consumes an existing trace strictly. -/
  remaining : Option (List Event) := none
  emitted : List Event := []
  addressed : Option AddressedRandomness := none
  private suppliedChoice : Option (Address → Nat → Nat) := none
  private position : Option Nat := none
  private mutation : Option MutationReplay := none

abbrev TraceM := StateT TraceState IO
abbrev TraceArrow (α β : Type) := Nat → Address → α → TraceM β
abbrev Traced (a b : Ty) := TraceArrow a.denote b.denote

private def failTrace (message : String) : TraceM α :=
  throw (IO.userError s!"structured replay: {message}")

private def emit (event : Event) : TraceM Unit := do
  let state ← get
  if let some mutation := state.mutation then
    let expected :: rest := mutation.remaining
      | failTrace "mutation exceeded the recorded path"
    unless samePath expected event do failTrace "mutation changed the recorded control path"
    let next := { mutation with remaining := rest }
    set { state with mutation := some next, emitted := event :: state.emitted }
    return ()
  match state.remaining with
  | none => set { state with emitted := event :: state.emitted }
  | some (expected :: rest) =>
    if expected != event then failTrace s!"event mismatch: expected {repr expected}, got {repr event}"
    set { state with remaining := some rest, emitted := event :: state.emitted }
  | some [] => failTrace "trace ended early"

private def draw (path : Address) (hi : Nat) : TraceM Nat := do
  let state ← get
  if let some mutation := state.mutation then
    let some (.choice expectedPath oldBound oldValue) := mutation.remaining.head?
      | failTrace "expected a recorded choice during mutation"
    unless path == expectedPath do failTrace "mutation changed a choice address"
    let value := (mutation.values.lookup path).getD oldValue
    unless value ≤ hi do failTrace "recorded or edited value is outside its new range"
    if value != oldValue || hi != oldBound then
      set { state with addressed := state.addressed.map (fun run => AddressedRandomness.setChoice run path (.value value)) }
    emit (.choice path hi value)
    return value
  match state.remaining with
  | none =>
    if let some choose := state.suppliedChoice then
      let value := choose path hi
      unless value ≤ hi do failTrace "supplied choice is outside its range"
      emit (.choice path hi value)
      return value
    let value ← match state.addressed with
      | none => (fun value => value.down.val) <$> RandomChoice.choose (m := IO) 0 hi (Nat.zero_le hi)
      | some run =>
        let key := state.position.map (fun index => [index]) |>.getD path
        if let some index := state.position then
          set { state with position := some (index + 1) }
        match run.draw key hi with
        | .ok value => pure value
        | .error message => failTrace message
    emit (.choice path hi value)
    return value
  | some (.choice expectedPath expectedHi value :: _) =>
    unless expectedPath == path && expectedHi == hi do
      failTrace "choice address or range changed"
    unless value ≤ hi do failTrace "replayed choice is outside its range"
    emit (.choice path hi value)
    return value
  | _ => failTrace "expected a choice event"

namespace TraceArrow

def arr (f : α → β) : TraceArrow α β :=
  fun _ _ input => pure (f input)

def seq (f : TraceArrow α β) (g : TraceArrow β γ) : TraceArrow α γ :=
  fun fuel path input => do
    let middle ← f fuel (path ++ [0]) input
    g fuel (path ++ [1]) middle

def both (f : TraceArrow α β) (g : TraceArrow α γ) : TraceArrow α (β × γ) :=
  fun fuel path input => do
    let left ← f fuel (path ++ [0]) input
    let right ← g fuel (path ++ [1]) input
    return (left, right)

def branch (p : α → Bool) (yes no : TraceArrow α β) : TraceArrow α β :=
  fun fuel path input => do
    let decision := p input
    emit (.branch path decision)
    if decision then yes fuel (path ++ [0]) input else no fuel (path ++ [1]) input

def choose : TraceArrow Nat Nat := fun _ path hi => draw path hi

/-- Run this subcomputation with its own zero-based positional tape. Trace
events still carry structural addresses. The enclosing random source resumes
where it was, and recorded replay continues to use its recorded choices. -/
def withLocalTape (arrow : TraceArrow α β) (tape : AddressedRandomness) : TraceArrow α β :=
  fun fuel path input => do
    let outer ← get
    if outer.remaining.isSome || outer.mutation.isSome then
      arrow fuel path input
    else
      set { outer with addressed := some tape, suppliedChoice := none, position := some 0 }
      let result ← arrow fuel path input
      modify fun state => { state with
        addressed := outer.addressed
        suppliedChoice := outer.suppliedChoice
        position := outer.position }
      return result

/-- Introduce the same call event and child scope as a recursive unfolding. -/
def call (body : TraceArrow α β) : TraceArrow α β :=
  fun fuel path input => do
    emit (.call path)
    body fuel (path ++ [0]) input

def fix (body : TraceArrow α β → TraceArrow α β) : TraceArrow α β
  | 0, _, _ => failTrace "recursion fuel exhausted"
  | n + 1, path, x => (body (fun _ p y => fix body n p y)).call n path x

/-- Unfold a bounded fixpoint and run its fallback at depth zero.
The runner's fuel is still available to separately fuelled arrows in the body. -/
def fixBounded (fallback : TraceArrow α β)
    (body : TraceArrow α β → TraceArrow α β) : Nat → TraceArrow α β
  | 0 => fallback
  | n + 1 => (body (fixBounded fallback body n)).call

/-- Execute with structural streams. This also supports host-language types
that are outside the reified `Ty` universe. -/
def runAddressed (arrow : TraceArrow α β) (fuel : Nat) (input : α)
    (randomness : AddressedRandomness) : IO (β × List Event) := do
  let (value, state) ← (arrow fuel [] input).run { addressed := some randomness }
  return (value, state.emitted.reverse)

/-- Run with an explicit bounded choice source at each structural address.
The source must return a value within the inclusive bound. -/
def runWithChoices (arrow : TraceArrow α β) (fuel : Nat) (input : α)
    (choose : Address → Nat → Nat) : IO (β × List Event) := do
  let (value, state) ← (arrow fuel [] input).run { suppliedChoice := some choose }
  return (value, state.emitted.reverse)

/-- Execute with one random slot per draw, indexed by execution order. -/
def runPositioned (arrow : TraceArrow α β) (fuel : Nat) (input : α)
    (randomness : AddressedRandomness) : IO (β × List Event) := do
  let (value, state) ← (arrow fuel [] input).run
    { addressed := some randomness, position := some 0 }
  return (value, state.emitted.reverse)

end TraceArrow


private def tracedFixMany {n : Nat} {a b : Fin n → Ty}
    (body : ((i : Fin n) → Traced (a i) (b i)) → (i : Fin n) → Traced (a i) (b i))
    (i : Fin n) : Traced (a i) (b i)
  | 0, _, _ => failTrace "recursion fuel exhausted"
  | fuel + 1, path, x => do
    let callPath := path ++ [i.val]
    emit (.call callPath)
    body (fun j _ p y => tracedFixMany body j fuel p y) i fuel (callPath ++ [0]) x

instance : MutualRecursion Traced := ⟨tracedFixMany⟩
/-- Trace/replay is an interpretation of the generator language, usable without syntax. -/
instance : Language Function Traced where
  curry f := fun a b => f (a, b)
  applyFn := fun (f, x) => f x
  caseCtx := caseContext
  foldCtx := foldContext
  caseOption := caseOptionType

  bool b := fun _ => b
  boolNot := not
  boolAnd := fun (a, b) => a && b
  boolOr := fun (a, b) => a || b
  natLE := fun (a, b) => decide (a ≤ b)
  pureIf p t e := fun x => if p x then t x else e x
  caseTerm := caseSTLC
  foldTerm := foldSTLC

  primitive := Primitive.eval
  id := fun x => x
  comp f g := g ∘ f
  fst := Prod.fst
  snd := Prod.snd
  pair f g := fun x => (f x, g x)
  nat n := fun _ => n
  add := fun (a, b) => a + b
  sub := fun (a, b) => a - b
  eq := fun (a, b) => a == b
  leaf := fun _ => .leaf
  node := fun (n, l, r) => .node n l r
  pure := TraceArrow.arr
  seq := TraceArrow.seq
  both := TraceArrow.both
  branch := TraceArrow.branch
  choose := TraceArrow.choose
  observe := fun _ path accepted => do
    emit (.observation path accepted)
    unless accepted do failTrace "observation rejected"
  fix := TraceArrow.fix

abbrev Scope := List (Nat × Ty × Ty)

/-- Reject dangling/mistyped references, including in branches that execution won't take.
A binder shadows outer binders with the same name, just as the runtime environment does. -/
def Term.wellScoped (scope : Scope := []) : Term a b → Bool
  | .pure _ | .choose | .observe => true
  | .seq f g | .both f g => f.wellScoped scope && g.wellScoped scope
  | .branch _ t e => t.wellScoped scope && e.wellScoped scope
  | @Term.ref a b name =>
    match scope.find? (fun entry => entry.1 == name) with
    | some (_, c, d) => a == c && b == d
    | none => false
  | @Term.mu a b name body => body.wellScoped ((name, a, b) :: scope)
  | .group a b names bodies _ =>
    let indices := List.ofFn (fun i => i)
    let groupScope := indices.foldl (fun current i => (names i, a i, b i) :: current) scope
    -- Duplicate names make a simultaneous binder ambiguous.
    (indices.map names).eraseDups.length == indices.length &&
      indices.all (fun i => (bodies i).wellScoped groupScope)


/-- Run a backend arrow directly, without capturing syntax. -/
def runTraced (arrow : Traced a b) (fuel : Nat) (input : a.denote)
    (replay : Option (List Event) := none) : IO (b.denote × List Event) := do
  let (value, state) ← (arrow fuel [] input).run { remaining := replay }
  match state.remaining with
  | some (_ :: _) => throw (IO.userError "structured replay: unused events")
  | _ => return (value, state.emitted.reverse)

/-- Re-execute an arrow with per-address randomness. The new trace may contain
different branches and choices. A surviving choice with the same range and no
changed override gets the same value, regardless of other draws. -/
def runAddressed (arrow : Traced a b) (fuel : Nat) (input : a.denote)
    (randomness : AddressedRandomness) : IO (b.denote × List Event) :=
  TraceArrow.runAddressed arrow fuel input randomness

/-- Execute with one random slot per draw, indexed by execution order. Override
keys are singleton lists containing the zero-based slot. Trace events keep their
structural addresses so callers can compare the two executions. -/
def runPositioned (arrow : Traced a b) (fuel : Nat) (input : a.denote)
    (randomness : AddressedRandomness) : IO (b.denote × List Event) :=
  TraceArrow.runPositioned arrow fuel input randomness

private def traceTerm (term : Term a b) : IO (Traced a b) := do
  unless term.wellScoped do throw (IO.userError "structured syntax: invalid recursive reference")
  return term.fold (P := Function) (fun _ _ name => fun _ _ _ => failTrace s!"free reference {name}")

/-- Scope-check captured syntax, fold it into the trace backend, and run it. -/
def execute (term : Term a b) (fuel : Nat) (input : a.denote)
    (replay : Option (List Event) := none) : IO (b.denote × List Event) := do
  runTraced (← traceTerm term) fuel input replay

/-- Scope-check and run captured syntax with per-address randomness. -/
def executeAddressed (term : Term a b) (fuel : Nat) (input : a.denote)
    (randomness : AddressedRandomness) : IO (b.denote × List Event) := do
  runAddressed (← traceTerm term) fuel input randomness

/-- Validate a mutation on the recorded path. An unchanged draw reuses its recorded
value without consulting the PRNG. If its bound changes, pin the checked value
so that the returned randomness also reproduces the trace on ordinary replay. -/
def replayAddressedMutation (term : Term a b) (fuel : Nat) (input : a.denote)
    (randomness : AddressedRandomness) (trace : List Event) (values : List (Address × Nat)) :
    IO (b.denote × List Event × AddressedRandomness) := do
  let arrow ← traceTerm term
  let paths := values.map Prod.fst
  let active := trace.filterMap fun event => match event with
    | .choice path _ _ => some path
    | _ => none
  unless paths.eraseDups.length == paths.length && paths.all active.contains do
    throw (IO.userError "structured mutation replay: duplicate or inactive override")
  let (output, state) ← (arrow fuel [] input).run
    { addressed := some randomness, mutation := some ⟨trace, values⟩ }
  unless state.mutation.any (·.remaining.isEmpty) do
    throw (IO.userError "structured mutation replay: unused recorded events")
  return (output, state.emitted.reverse, state.addressed.getD randomness)

/-- Change one recorded choice without changing its address or range.
Strict replay rejects edits that change subsequent control flow or choice ranges. -/
def editChoice (events : List Event) (address : Address) (value : Nat) : Except String (List Event) := do
  let candidates := events.filter fun event => match event with
    | .choice path _ _ => path == address
    | _ => false
  match candidates with
  | [.choice _ hi _] =>
    if value > hi then throw "replacement is outside the choice range"
    return events.map fun event => match event with
      | .choice path bound old => .choice path bound (if path == address then value else old)
      | event => event
  | [] => throw "choice address was not found"
  | _ => throw "choice address is ambiguous"

end Basalt.Structured

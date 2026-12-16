/-
Copyright (c) 2026 Harrison Goldstein. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Segev Elazar Mittelman
-/
module

public import Basalt.AddressHints
public import Basalt.Gen
public import Std.Data.HashMap

/-!
# The `AddrGen` interpretation

An executable `Gen` in which every choice has an address, derived from where it sits among the
binds, and draws from a seed that is a pure function of that address unless an override pins it. A
`do` block's statements are sibling scopes, so an edit at one address leaves its siblings in place.
-/

@[expose] public section

namespace Basalt.Fuzz.Addressed

open Lean.Order

/-- SplitMix64's finalizer. -/
@[inline] def mix64 (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

/-- The `i`-th child of an address or a seed. -/
@[inline] def child (a : UInt64) (i : Nat) : UInt64 :=
  mix64 (a ^^^ mix64 (i.toUInt64 + 0x632be59bd9b4e019))

/-- Keeps seeds in a different stream from addresses. -/
@[inline] def seedSalt : UInt64 := 0xd1b54a32d192ed03

/-- What an address can be overridden with. -/
inductive Override where
  /-- Re-roll: the choice, or everything in the scope, draws from this seed. -/
  | seed (s : UInt64)
  /-- Pin a choice to a value, reduced into its range. On a scope it acts as a seed. -/
  | value (n : Nat)
  deriving Repr, Inhabited, BEq

def Override.toSeed : Override → UInt64
  | .seed s => s
  | .value n => mix64 n.toUInt64

/-- What a trace event records. -/
inductive Kind where
  /-- A bind's left-hand side that drew, and how many draws it made. -/
  | scope (draws : Nat)
  /-- A choice in `[lo, hi]` and the value it took. -/
  | choice (lo hi value : Nat)
  deriving Repr, Inhabited, BEq

/-- One site, with the seed it drew from after overrides. A scope is recorded when it is left, after
everything under it, so the events under a scope are the deeper ones just before it. -/
structure Event where
  addr : UInt64
  seed : UInt64
  depth : Nat
  kind : Kind
  /-- The steps from the root, innermost first; `addr` is `addressOf path`. -/
  path : List Nat := []
  deriving Repr, Inhabited

/-- An unfolding of a labelled recursion: its scope's path, its label, and its events
`[first, stop)` in the trace. -/
structure Region where
  path : List Nat
  tag : UInt64
  first : Nat
  stop : Nat
  deriving Repr, Inhabited

/-- How `AddrGen` reads a generator's `AddressHints`, and when a scope's counter advances. -/
structure Mode where
  /-- Honour `label` and `arm`; off, both are the identity. -/
  hints : Bool := false
  /-- Advance the counter after every bind, not only after one that drew. -/
  advanceAll : Bool := false
  deriving Inhabited, BEq, Repr

/-- The step an arm's scope takes: far above any counter, so arms never meet siblings. -/
def armStep (arm : Nat) : Nat := 2 ^ 40 + arm

structure St where
  addr : UInt64
  seed : UInt64
  next : Nat := 0
  depth : Nat := 0
  overrides : Std.HashMap UInt64 Override := {}
  trace : Array Event := #[]
  draws : Nat := 0
  fuel : Nat := 100000
  path : List Nat := []
  regions : Array Region := #[]
  mode : Mode := {}
  deriving Inhabited

/-- A `def`, so that its `bind` is its own and not `StateT`'s. -/
def AddrGen (α : Type) : Type := St → Option (α × St)

namespace AddrGen

/-- The child scope at step `step`. -/
@[inline] def enterAt (st : St) (step : Nat) : St :=
  let a := child st.addr step
  let s := match st.overrides.get? a with
    | some o => o.toSeed
    | none => child (st.seed ^^^ seedSalt) step
  { st with addr := a, seed := s, next := 0, depth := st.depth + 1, path := step :: st.path }

@[inline] def enter (st : St) : St := enterAt st st.next

/-- Return to the parent scope. Its counter advances, and the scope is recorded, only if the child
drew (unless `Mode.advanceAll`), so pure plumbing never shifts an address. -/
@[inline] def leave (st st' : St) : St :=
  let back := { st' with addr := st.addr, seed := st.seed, depth := st.depth, path := st.path }
  if st'.draws == st.draws then
    { back with next := if st.mode.advanceAll then st.next + 1 else st.next }
  else
    let event := { addr := st'.addr, seed := st'.seed, depth := st.depth, path := st'.path,
                   kind := .scope (st'.draws - st.draws) }
    { back with next := st.next + 1, trace := st'.trace.push event }

@[inline] protected def pure (a : α) : AddrGen α := fun st => some (a, st)

/-- Run the left-hand side in a child scope and continue in this one. -/
@[inline] protected def bind (x : AddrGen α) (f : α → AddrGen β) : AddrGen β := fun st =>
  (x (enter st)).bind fun p => f p.1 (leave st p.2)

/-- `f <$> x` draws where `x` does: it opens no scope. -/
@[inline] protected def map (f : α → β) (x : AddrGen α) : AddrGen β := fun st =>
  (x st).map fun p => (f p.1, p.2)

instance : Monad AddrGen where
  pure := AddrGen.pure
  bind := AddrGen.bind
  map := AddrGen.map

instance : Inhabited (AddrGen α) := ⟨fun _ => none⟩

instance instPartialOrder : PartialOrder (AddrGen α) :=
  inferInstanceAs (PartialOrder (St → Option (α × St)))

instance instCCPO : CCPO (AddrGen α) :=
  inferInstanceAs (CCPO (St → Option (α × St)))

instance instMonoBind : MonoBind AddrGen where
  bind_mono_left h := by
    intro st
    exact MonoBind.bind_mono_left (m := Option) (h (enter st))
  bind_mono_right h := by
    intro st
    exact MonoBind.bind_mono_right (m := Option) (fun p => h p.1 (leave st p.2))

/-- A draw from `[0, k)` keyed by `seed`. -/
def draw (seed : UInt64) (k : Nat) : Nat :=
  if k ≤ 2 ^ 32 then (mix64 seed).toNat % k
  else
    let words := k.log2 / 64 + 2
    (List.range words).foldl (fun acc j => acc * 2 ^ 64 + (child seed j).toNat) 0 % k

/-- The choice at the current scope's next child address. Past the fuel, the run fails. -/
@[inline] def choose (lo hi : Nat) (h : lo ≤ hi) : AddrGen (ULift {x : Nat // lo ≤ x ∧ x ≤ hi}) :=
  fun st =>
    if st.draws ≥ st.fuel then none else
    let a := child st.addr st.next
    let k := hi - lo + 1
    let fallback := child (st.seed ^^^ seedSalt) st.next
    let (seed, off) := match st.overrides.get? a with
      | some (.value n) => (mix64 n.toUInt64, if lo ≤ n ∧ n ≤ hi then n - lo else n % k)
      | some (.seed s) => (s, draw s k)
      | none => (fallback, draw fallback k)
    have hk : off % k < k := Nat.mod_lt _ (Nat.succ_pos _)
    let v := lo + off % k
    let event := { addr := a, seed, depth := st.depth + 1, kind := .choice lo hi v,
                   path := st.next :: st.path }
    some (ULift.up ⟨v, by omega, by omega⟩,
      { st with next := st.next + 1, draws := st.draws + 1, trace := st.trace.push event })

instance : RandomChoice AddrGen where
  choose := AddrGen.choose

/-- Run `x` in a child scope at `step`. -/
@[inline] def scopeAt (step : Nat) (x : AddrGen α) : AddrGen α := fun st =>
  (x (enterAt st step)).map fun p => (p.1, leave st p.2)

/-- Arm `arm` gets a scope of its own, apart from every other arm and sibling. -/
@[inline] def arm (arm : Nat) (x : AddrGen α) : AddrGen α := fun st =>
  if st.mode.hints then scopeAt (armStep arm) x st else x st

/-- A labelled unfolding gets a scope, recorded as a region with its label's hash. -/
@[inline] def label (name : String) (x : AddrGen α) : AddrGen α := fun st =>
  if !st.mode.hints then x st else
  let inner := enter st
  (x inner).map fun (a, st') =>
    let region := { path := inner.path, tag := hash name, first := st.trace.size,
                    stop := st'.trace.size }
    (a, leave st { st' with regions := st'.regions.push region })

instance : AddressHints AddrGen where
  label := AddrGen.label
  arm := AddrGen.arm

example : Gen AddrGen := inferInstance

end AddrGen

/-- A run's input: a root seed and overrides. -/
structure Input where
  root : UInt64
  overrides : Std.HashMap UInt64 Override := {}
  deriving Inhabited

/-- A run's value, and its trace, in the order sites were left. -/
structure Run (α : Type) where
  value : α
  trace : Array Event
  regions : Array Region := #[]

/-- The root scope's address, the same for every input. -/
def rootAddr : UInt64 := 0x5851f42d4c957f2d

def run (g : AddrGen α) (input : Input) (mode : Mode := {}) (fuel : Nat := 100000) :
    Option (Run α) :=
  (g { addr := rootAddr, seed := input.root, overrides := input.overrides, fuel, mode }).map
    fun (value, st) => { value, trace := st.trace, regions := st.regions }

/-- The address of a path, innermost step first. -/
def addressOf (path : List Nat) : UInt64 := path.foldr (fun step a => child a step) rootAddr

/-- Every choice of a run pinned to the value it took, under `root`: a run of the result redraws
the same value, and any choice it newly reaches draws from `root`. -/
def Run.pinned (r : Run α) (root : UInt64) : Input :=
  { root, overrides := r.trace.foldl (init := {}) fun map event =>
      match event.kind with
      | .choice _ _ value => map.insert event.addr (.value value)
      | .scope _ => map }

/-- The addresses under the scope at `index` in `trace`: the deeper events just before it. -/
def under (trace : Array Event) (index : Nat) : List UInt64 := Id.run do
  let some scope := trace[index]? | return []
  let mut out := []
  let mut i := index
  while i > 0 do
    i := i - 1
    let event := trace[i]!
    if event.depth ≤ scope.depth then break
    out := event.addr :: out
  return out

/-- Override the site at `index` with `override`, dropping the pins beneath it so that a re-rolled
scope redraws its whole subtree. -/
def Input.set (input : Input) (trace : Array Event) (index : Nat) (override : Override) : Input :=
  match trace[index]? with
  | none => input
  | some event =>
    let cleared := (under trace index).foldl (·.erase ·) input.overrides
    { input with overrides := cleared.insert event.addr override }

def pushU64 (bytes : ByteArray) (x : UInt64) : ByteArray := Id.run do
  let mut out := bytes
  for i in [:8] do out := out.push (x >>> (8 * i).toUInt64).toUInt8
  return out

def readU64 (bytes : ByteArray) (at_ : Nat) : UInt64 := Id.run do
  let mut x : UInt64 := 0
  for i in [:8] do x := x ||| ((bytes.get! (at_ + i)).toUInt64 <<< (8 * i).toUInt64)
  return x

/-- The root, then each override as its address, a tag (0 seed, 1 value) and a word. -/
def Input.encode (input : Input) : ByteArray :=
  input.overrides.fold (init := pushU64 .empty input.root) fun bytes addr override =>
    match override with
    | .seed s => pushU64 (pushU64 bytes addr |>.push 0) s
    | .value n => pushU64 (pushU64 bytes addr |>.push 1) n.toUInt64

/-- Decode an input; a truncated or short buffer keeps what fits. -/
def Input.decode (bytes : ByteArray) : Input := Id.run do
  if bytes.size < 8 then return { root := 0 }
  let mut input : Input := { root := readU64 bytes 0 }
  let mut at_ := 8
  while at_ + 17 ≤ bytes.size do
    let addr := readU64 bytes at_
    let word := readU64 bytes (at_ + 9)
    let override := if bytes.get! (at_ + 8) == 0 then Override.seed word else .value word.toNat
    input := { input with overrides := input.overrides.insert addr override }
    at_ := at_ + 17
  return input

/-- `basalt-addrgen`'s operators, without input-to-state, plus `copy`. -/
inductive Operator where
  /-- Re-roll a site, half the time one of the last four events. -/
  | reroll
  /-- Pin a choice near its value or at an end of its range. -/
  | pin
  /-- Take a donor run's effective seed at one of its sites: where this run has that address, it
  now draws what the donor did. -/
  | splice
  /-- A new root and no overrides. -/
  | fresh
  /-- Replace one labelled unfolding with a copy of another of the same label (either may contain
  the other), by re-basing the source's pins onto the target's path; both are picked by size, as
  `ArrowFuzz` picks them. Needs `Mode.hints`. -/
  | copy
  deriving BEq, Repr

def below (rng : UInt64) (n : Nat) : Nat × UInt64 :=
  let next := mix64 rng
  (if n == 0 then 0 else next.toNat % n, next)

def pickEvent (rng : UInt64) (trace : Array Event) : Option Nat × UInt64 :=
  if trace.isEmpty then (none, rng) else
  let (coin, rng) := below rng 2
  if coin == 0 then
    let (i, rng) := below rng (min 4 trace.size)
    (some (trace.size - 1 - i), rng)
  else
    let (i, rng) := below rng trace.size
    (some i, rng)

/-- A region with probability proportional to its events, as `ArrowFuzz` picks one. -/
def pickRegion (rng : UInt64) (regions : Array Region) : Option Region × UInt64 :=
  let weight := fun (region : Region) => region.stop - region.first + 1
  let (target, rng) := below rng (regions.foldl (fun sum region => sum + weight region) 0)
  let found := regions.foldl (init := (none, 0)) fun (found, before) region =>
    match found with
    | some _ => (found, before)
    | none =>
      if target < before + weight region then (some region, before) else (none, before + weight region)
  (found.1, rng)

/-- `basalt-addrgen`'s mix: 5% fresh; otherwise re-roll (one site, or two one time in nine) 75
times in 95, pin 10, splice 10. -/
def Operator.mixed (rng : UInt64) : Operator × Bool × UInt64 :=
  let (restart, rng) := below rng 100
  if restart < 5 then (.fresh, false, rng) else
  let (op, rng) := below rng 95
  if op < 45 || op ≥ 75 then (.reroll, false, rng)
  else if op < 55 then (.reroll, true, rng)
  else if op < 65 then (.pin, false, rng)
  else (.splice, false, rng)

/-- `copy` one time in four, otherwise `Operator.mixed`: the share `ArrowFuzz`'s mix gives its
copy. -/
def Operator.mixedWithCopy (rng : UInt64) : Operator × Bool × UInt64 :=
  let (coin, rng) := below rng 4
  if coin == 0 then (.copy, false, rng) else Operator.mixed rng

/-- An edit of `parent`, whose draws are pinned under a fresh root so that choices the edit newly
reaches are drawn afresh. `none` when the operator has no site. -/
def edit (operator : Operator) (parent : Run α) (rng : UInt64) (twice := false)
    (donor : Option (Run α) := none) : Option Input := Id.run do
  let rng := mix64 rng
  let input := parent.pinned rng
  let trace := parent.trace
  match operator with
  | .fresh => return some { root := mix64 (rng ^^^ 0x51) }
  | .reroll =>
    let (some first, rng) := pickEvent rng trace | return none
    let input := input.set trace first (.seed (mix64 (rng ^^^ 0x7e)))
    if !twice then return some input
    let (some second, rng) := pickEvent rng trace | return some input
    return some (input.set trace second (.seed (mix64 (rng ^^^ 0x7f))))
  | .pin =>
    let choices := (List.range trace.size).filter fun i =>
      match trace[i]!.kind with | .choice .. => true | .scope _ => false
    if choices.isEmpty then return none
    let (pick, rng) := below rng choices.length
    let index := choices[pick]!
    let .choice lo hi value := trace[index]!.kind | return none
    let (how, _) := below rng 5
    let pinned := match how with
      | 0 => lo
      | 1 => hi
      | 2 => max lo (value - 1)
      | 3 => min hi (value + 1)
      | _ => lo + (value - lo) / 2
    return some (input.set trace index (.value pinned))
  | .copy =>
    let (target, rng) := pickRegion rng parent.regions
    let some target := target | return none
    let sources := parent.regions.filter fun r => r.tag == target.tag && r.path != target.path
    let some source := (pickRegion rng sources).1 | return none
    let cleared := (List.range (target.stop - target.first)).foldl (init := input.overrides)
      fun map i => map.erase trace[target.first + i]!.addr
    let depth := source.path.length
    let overrides := (List.range (source.stop - source.first)).foldl (init := cleared) fun map i =>
      let event := trace[source.first + i]!
      match event.kind with
      | .choice _ _ value =>
        map.insert (addressOf (event.path.take (event.path.length - depth) ++ target.path))
          (.value value)
      | .scope _ => map
    return some { input with overrides }
  | .splice =>
    let some donor := donor | return none
    if donor.trace.isEmpty then return none
    let (pick, _) := below rng donor.trace.size
    let event := donor.trace[pick]!
    match trace.findIdx? (·.addr == event.addr) with
    | some index => return some (input.set trace index (.seed event.seed))
    | none => return none

end Basalt.Fuzz.Addressed

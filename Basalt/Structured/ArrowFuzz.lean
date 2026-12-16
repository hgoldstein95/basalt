import Basalt.Structured.HostArrow
import Std.Data.HashMap

/-! # Addressed fuzzing for host-arrow generators

`FuzzArrow` runs any `HostArrow` generator so that each draw's randomness is a function of its
structural address, an input is a root seed plus overrides at addresses, and every run is total.
The edits below use only what the arrow structure exposes: draws, and recursion regions tagged by
the name of the fixpoint they unfold (`fixSizedNamed`), so a transplant between same-tagged regions
moves a value of one type. -/

namespace Basalt.Structured.ArrowFuzz

/-- A structural path, innermost index first, so a child's path shares its parent's. -/
abbrev Path := List Nat

def mix64 (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

def child (parent : UInt64) (index : Nat) : UInt64 :=
  mix64 (parent + 0x9e3779b97f4a7c15 * (index.toUInt64 + 1))

def rootAddress : UInt64 := 0x5851f42d4c957f2d

def Path.address : Path → UInt64
  | [] => rootAddress
  | index :: parent => child (Path.address parent) index

inductive Override where
  /-- Fresh randomness for the draw or the region at this address. -/
  | seed (value : UInt64)
  /-- The draw's value, reduced into whatever range the run meets there. -/
  | value (value : Nat)
  deriving BEq, Repr, Inhabited

/-- What a run is given. The first override at a path wins. -/
structure Input where
  root : UInt64
  overrides : List (Path × Override) := []
  deriving BEq, Repr, Inhabited

def Input.set (input : Input) (path : Path) (override : Override) : Input :=
  { input with overrides := (path, override) :: input.overrides.filter (·.1 != path) }

/-- Drop every override at or under `region`. -/
def Input.clearUnder (input : Input) (region : Path) : Input :=
  { input with overrides := input.overrides.filter fun (path, _) => !region.isSuffixOf path }

structure Draw where
  path : Path
  bound : Nat
  value : Nat
  /-- Where the value goes (`ChoiceKind`); `data` when the generator did not say. -/
  kind : ChoiceKind := .data
  /-- The draw's place within its innermost fixpoint, the same in every unfolding and every run. -/
  site : UInt64 := 0
  deriving Inhabited

/-- One unfolding of a fixpoint: its address, effective seed, the fixpoint's tag, and the draws it
contains, `[first, stop)`. Tag 0 is a region with no known type. -/
structure Region where
  path : Path
  seed : UInt64
  tag : Nat
  first : Nat
  stop : Nat
  deriving Inhabited

structure St where
  path : Path := []
  address : UInt64 := rootAddress
  seed : UInt64
  /-- The address relative to the innermost region, so a rule is the same at every depth. -/
  relative : UInt64 := 0
  tag : Nat := 0
  overrides : Std.HashMap UInt64 Override
  draws : Array Draw := #[]
  regions : Array Region := #[]
  /-- The enclosing rules, innermost first, at most `derivK - 1` of them. -/
  rules : List UInt64 := []
  features : Array UInt64 := #[]
  derivK : Nat
  fuel : Nat
  script : Option (Array Nat) := none

abbrev FuzzM := StateT St Option
abbrev FuzzArrow (α β : Type) := α → FuzzM β

@[inline] private def within (index : Nat) (action : FuzzM β) : FuzzM β := do
  let s ← get
  set { s with path := index :: s.path, address := child s.address index,
                seed := child s.seed index, relative := child s.relative index }
  let result ← action
  modify fun t => { t with path := s.path, address := s.address, seed := s.seed, relative := s.relative }
  return result

private def override? (s : St) : Option Override :=
  if s.overrides.isEmpty then none else s.overrides[s.address]?

def chooseAs (kind : ChoiceKind) : FuzzArrow Nat Nat := fun hi => do
  let s ← get
  if s.draws.size ≥ s.fuel then failure
  let value := match s.script with
    | some values => (values[s.draws.size]?.getD 0) % (hi + 1)
    | none => match override? s with
      | some (.value value) => value % (hi + 1)
      | some (.seed seed) => ((SplitMix.ofSeed seed).randNat 0 hi).1
      | none => ((SplitMix.ofSeed s.seed).randNat 0 hi).1
  let draw : Draw := { path := s.path, bound := hi, value, kind, site := child s.relative s.tag }
  set { s with draws := s.draws.push draw }
  return value

def choose : FuzzArrow Nat Nat := chooseAs .data

/-- A rule is a branch arm at a position in a fixpoint's body. A run's features are its rules, each
with up to `derivK - 1` enclosing rules. -/
def branch (p : α → Bool) (yes no : FuzzArrow α β) : FuzzArrow α β := fun input => do
  let decision := p input
  let arm := if decision then 0 else 1
  let s ← get
  let rule := child (child s.relative arm) s.tag
  let (features, _) := s.rules.foldl (fun (features, path) ancestor =>
    let path := child path ancestor.toNat
    (features.push path, path)) (s.features.push rule, rule)
  set { s with features, rules := (rule :: s.rules).take (s.derivK - 1) }
  let result ← within arm (if decision then yes input else no input)
  modify fun t => { t with rules := s.rules }
  return result

/-- A fixpoint's tag: nonzero, and the same for every fixpoint of that name. -/
def tagOf (name : String) : Nat := (hash name).toNat + 1

def region (tag : Nat) (action : FuzzM β) : FuzzM β := do
  let s ← get
  let seed := match override? s with
    | some (.seed seed) => seed
    | _ => s.seed
  let index := s.regions.size
  set { s with seed, relative := mix64 tag.toUInt64, tag,
                regions := s.regions.push ⟨s.path, seed, tag, s.draws.size, s.draws.size⟩ }
  let result ← action
  modify fun t =>
    let regions := t.regions.modify index fun r => { r with stop := t.draws.size }
    { t with seed := s.seed, relative := s.relative, tag := s.tag, regions }
  return result

/-- `HostGenArrow`'s recursion: `budget input` unfoldings of the body, then the fallback, each
unfolding a region with this tag. -/
def fixSized (tag : Nat) (budget : α → Nat) (fallback : FuzzArrow α β)
    (body : FuzzArrow α β → FuzzArrow α β) : FuzzArrow α β := fun input =>
  let rec unfold : Nat → FuzzArrow α β
    | 0 => fallback
    | n + 1 => fun next => region tag (body (unfold n) next)
  unfold (budget input) input

instance : HostArrow FuzzArrow LeanFn where
  pure f := fun input => pure (f input)
  seq f g := fun input => do within 1 (g (← within 0 (f input)))
  both f g := fun input => return (← within 0 (f input), ← within 1 (g input))
  branch := branch
  choose := choose
  chooseAs := chooseAs

instance : HostSizedRecursion FuzzArrow where
  fixSized budget fallback body := fixSized 0 budget fallback body
  fixSizedNamed name budget fallback body := fixSized (tagOf name) budget fallback body

instance : HostCalls FuzzArrow where
  dispatch program := fun input => program input ()
  call body := fun input => region 0 (body input)

structure Run (β : Type) where
  value : β
  draws : Array Draw
  regions : Array Region
  features : Array UInt64

/-- Run on an input; `none` once the run exceeds `fuel` draws. With a `script`, the `i`th draw
takes `script[i]` instead, so a run can be steered to a known program. -/
def run (arrow : FuzzArrow α β) (argument : α) (input : Input)
    (fuel := 100000) (derivK := 2) (script : Option (Array Nat) := none) : Option (Run β) :=
  let overrides := input.overrides.foldr (fun (path, override) map =>
    map.insert (Path.address path) override) {}
  (arrow argument { seed := input.root, overrides, derivK, fuel, script }).map fun (value, s) =>
    ⟨value, s.draws, s.regions, s.features⟩

/-- The input that reproduces a run without its root: every draw fixed to its value. -/
def Run.pinned (run : Run β) (root : UInt64) : Input :=
  { root, overrides := run.draws.toList.map fun draw => (draw.path, .value draw.value) }

/-! ## Edits -/

inductive Operator where
  | point | reroll | copy | donor
  /-- `point` sized by the draw's kind: a selector takes another value, anything else moves to a
  neighbour, so a data edit stays small. -/
  | nudge
  deriving BEq, Repr, Inhabited

/-- Copy `source`'s region of `donor` onto `target`: its seed, and its overrides rebased. -/
def transplant (input : Input) (target : Region) (donor : Input) (source : Region) : Input :=
  let rebased := donor.overrides.filterMap fun (path, override) =>
    if source.path.isSuffixOf path && path != source.path then
      some (path.take (path.length - source.path.length) ++ target.path, override)
    else none
  let cleared := (input.clearUnder target.path).set target.path (.seed source.seed)
  { cleared with overrides := rebased ++ cleared.overrides }

private def pick (rng : SplitMix) (size : Nat) : Nat × SplitMix :=
  let (word, next) := rng.nextUInt64
  (word.toNat % max size 1, next)

/-- `nudge`'s new value for `draw`: another value for a selector, a neighbour otherwise. -/
def nudged (draw : Draw) (rng : SplitMix) : Nat :=
  let (shift, rng) := pick rng draw.bound
  let (up, _) := pick rng 2
  if draw.kind == .selector then (draw.value + 1 + shift) % (draw.bound + 1)
  else if up == 0 && draw.value < draw.bound || draw.value == 0 then draw.value + 1
  else draw.value - 1

/-- Per static site, the edits made there and how many draws they removed in total. -/
abbrev SiteReach := Std.HashMap UInt64 (Nat × Nat)

def SiteReach.record (reach : SiteReach) (site : UInt64) (gone : Nat) : SiteReach :=
  let (edits, total) := reach.getD site (0, 0)
  reach.insert site (edits + 1, total + gone)

/-- The draws of the innermost fixpoint unfolding that contains draw `index`. -/
def unfoldingSize (run : Run β) (index : Nat) : Nat :=
  let sizes := run.regions.filterMap fun region =>
    if region.first ≤ index && index < region.stop then some (region.stop - region.first) else none
  sizes.foldl min run.draws.size

/-- How much of `run` an edit at draw `index` is expected to disturb: for a selector, its
`unfoldingSize`; for any other draw, the mean number of draws earlier edits at its site removed. -/
def disturbance (reach : SiteReach) (run : Run β) (index : Nat) : Float :=
  let draw := run.draws[index]!
  if draw.kind == .selector then (unfoldingSize run index).toFloat
  else
    let (edits, gone) := reach.getD draw.site (0, 0)
    if edits == 0 then 0 else gone.toFloat / edits.toFloat

/-- A point edit at a draw picked with probability proportional to `1 / (1 + disturbance)`, so
choices known to change much of the run are rarely the ones edited. -/
def editCalm (reach : SiteReach) (parent : Run β) (rng : SplitMix) : Option (Input × Draw) := do
  let (root, rng) := rng.nextUInt64
  let candidates := (List.range parent.draws.size).filter fun i => parent.draws[i]!.bound > 0
  let weights := candidates.map fun i => 1 / (1 + disturbance reach parent i)
  let total := weights.foldl (· + ·) 0
  if candidates.isEmpty then none
  let (word, rng) := rng.nextUInt64
  let target := word.toFloat / 18446744073709551616.0 * total
  let (chosen, _) := (candidates.zip weights).foldl (init := (candidates.getLast!, 0)) fun
    (found, before) (i, w) => if before ≤ target && target < before + w then (i, before + w)
      else (found, before + w)
  let draw ← parent.draws[chosen]?
  let (shift, _) := pick rng draw.bound
  return ((parent.pinned root).set draw.path (.value ((draw.value + 1 + shift) % (draw.bound + 1))), draw)

/-- A move along one contour of the space, for a scheduler that weighs moves by what they find. -/
inductive Contour where
  /-- Redraw a selector whose unfolding holds more than a quarter of the run's draws. -/
  | largeSelector
  /-- Redraw any other selector. -/
  | smallSelector
  /-- Redraw a draw that is not a selector. -/
  | data
  /-- Reroll a whole fixpoint unfolding. -/
  | reroll
  deriving BEq, Repr, Inhabited

/-- A point edit at a draw of the contour's class, uniform among them; `none` when it has none. -/
def editContour (move : Contour) (parent : Run β) (rng : SplitMix) : Option (Input × Path) := do
  if move == .reroll then
    let (root, rng) := rng.nextUInt64
    let (index, rng) := pick rng parent.regions.size
    let region ← parent.regions[index]?
    return (((parent.pinned root).clearUnder region.path).set region.path (.seed rng.nextUInt64.1),
      region.path)
  let (root, rng) := rng.nextUInt64
  let fits := fun i =>
    let draw := parent.draws[i]!
    draw.bound > 0 && match move with
      | .largeSelector => draw.kind == .selector && 4 * unfoldingSize parent i > parent.draws.size
      | .smallSelector => draw.kind == .selector && 4 * unfoldingSize parent i ≤ parent.draws.size
      | _ => draw.kind != .selector
  let candidates := (List.range parent.draws.size).filter fits
  let (index, rng) := pick rng candidates.length
  let draw ← parent.draws[← candidates[index]?]?
  let (shift, _) := pick rng draw.bound
  return ((parent.pinned root).set draw.path (.value ((draw.value + 1 + shift) % (draw.bound + 1))),
    draw.path)

/-- A region, with probability proportional to the draws it contains, so a transplant favours the
large regions near the root. -/
private def pickRegion (rng : SplitMix) (regions : Array Region) : Option Region × SplitMix :=
  let weight := fun (region : Region) => region.stop - region.first + 1
  let total := regions.foldl (fun sum region => sum + weight region) 0
  let (target, next) := pick rng total
  let (found, _) := regions.foldl (fun (found, before) region =>
    match found with
    | some _ => (found, before)
    | none => if target < before + weight region then (some region, before) else (none, before + weight region))
    (none, 0)
  (found, next)

/-- One edit of the input whose run is `parent`. The result names the edited region's path; `none`
when the run offers the operator no site. `donor` is another input and its run, for `.donor`.

The edit starts from every parent draw pinned under a fresh root, so the child keeps what the parent
drew and draws anything the edit newly reaches afresh. -/
def edit (operator : Operator) (parent : Run β) (rng : SplitMix)
    (donor : Option (Input × Run β) := none) : Option (Input × Path) := do
  let (root, rng) := rng.nextUInt64
  let input := parent.pinned root
  match operator with
  | .point =>
    let sites := parent.draws.filter (·.bound > 0)
    let (index, rng) := pick rng sites.size
    let draw ← sites[index]?
    let (shift, _) := pick rng draw.bound
    return (input.set draw.path (.value ((draw.value + 1 + shift) % (draw.bound + 1))), draw.path)
  | .nudge =>
    let sites := parent.draws.filter (·.bound > 0)
    let (index, rng) := pick rng sites.size
    let draw ← sites[index]?
    return (input.set draw.path (.value (nudged draw rng)), draw.path)
  | .reroll =>
    let (index, rng) := pick rng parent.regions.size
    let region ← parent.regions[index]?
    return ((input.clearUnder region.path).set region.path (.seed rng.nextUInt64.1), region.path)
  | .copy =>
    let (target, rng) := pickRegion rng (parent.regions.filter (·.tag != 0))
    let target ← target
    let sources := parent.regions.filter fun r => r.tag == target.tag && r.path != target.path
    let source ← (pickRegion rng sources).1
    return (transplant input target input source, target.path)
  | .donor =>
    let (other, otherRun) ← donor
    let (target, rng) := pickRegion rng (parent.regions.filter (·.tag != 0))
    let target ← target
    let source ← (pickRegion rng (otherRun.regions.filter (·.tag == target.tag))).1
    return (transplant input target other source, target.path)

/-- How far an edit reached: of the parent's draws outside the edited region that the child still
makes, how many changed value, and how many the child no longer makes. -/
def locality (parent child : Run β) (edited : Path) : Nat × Nat := Id.run do
  let after : Std.HashMap UInt64 Nat := child.draws.foldl (fun map draw =>
    map.insert (Path.address draw.path) draw.value) {}
  let mut changed := 0
  let mut gone := 0
  for draw in parent.draws do
    unless edited.isSuffixOf draw.path do
      match after[Path.address draw.path]? with
      | some value => if value != draw.value then changed := changed + 1
      | none => gone := gone + 1
  return (changed, gone)

/-! ## Bytes -/

private def pushWord (out : ByteArray) (word : UInt64) : ByteArray := Id.run do
  let mut out := out
  for i in [:8] do out := out.push (word >>> (8 * i).toUInt64).toUInt8
  return out

private def readWord (bytes : ByteArray) (at_ : Nat) : UInt64 := Id.run do
  let mut word : UInt64 := 0
  for i in [:8] do
    word := word ||| ((bytes.get! (at_ + i)).toUInt64 <<< (8 * i).toUInt64)
  return word

/-- Root, then per override: kind, path length (two bytes), one byte per index, payload. -/
def Input.encode (input : Input) : ByteArray := Id.run do
  let mut out := pushWord .empty input.root
  for (path, override) in input.overrides do
    let (kind, payload) := match override with
      | .seed seed => ((0 : UInt8), seed)
      | .value value => (1, value.toUInt64)
    out := (out.push kind).push path.length.toUInt8 |>.push (path.length >>> 8).toUInt8
    for index in path do out := out.push index.toUInt8
    out := pushWord out payload
  return out

/-- Reads what `encode` writes; a truncated or malformed tail is dropped. -/
def Input.decode (bytes : ByteArray) : Input := Id.run do
  if bytes.size < 8 then return { root := 0 }
  let mut at_ := 8
  let mut overrides : Array (Path × Override) := #[]
  while at_ + 3 ≤ bytes.size do
    let kind := bytes.get! at_
    let length := (bytes.get! (at_ + 1)).toNat + 256 * (bytes.get! (at_ + 2)).toNat
    if at_ + 3 + length + 8 > bytes.size || kind > 1 then break
    let path := (List.range length).map fun i => (bytes.get! (at_ + 3 + i)).toNat
    let payload := readWord bytes (at_ + 3 + length)
    overrides := overrides.push (path, if kind == 0 then .seed payload else .value payload.toNat)
    at_ := at_ + 3 + length + 8
  return { root := readWord bytes 0, overrides := overrides.toList }

end Basalt.Structured.ArrowFuzz

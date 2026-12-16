/-! An incremental interpretation of pure arrows with addressed draws.
Draws are relative to a node. Caches contain a certificate for both the value
and trace produced by a fresh run. -/

namespace Basalt.Structured.Incremental

abbrev Path := List Nat
abbrev Draws := Path → Nat → Nat

def Draws.ofRaw (draws : Path → Nat) : Draws := fun path _ => draws path
abbrev Patch := List (Path × Nat)

def Draws.child (draws : Draws) (side : Nat) : Draws :=
  fun path bound => draws (side :: path) bound

def Patch.apply : Patch → Draws → Draws
  | [], draws => draws
  | (target, value) :: rest, draws =>
    fun path bound => if path = target then value else Patch.apply rest draws path bound

def Patch.child (patch : Patch) (side : Nat) : Patch :=
  patch.filterMap fun (path, value) => match path with
    | [] => none
    | head :: tail => if side = head then some (tail, value) else none

@[simp] theorem Patch.child_apply (patch : Patch) (draws : Draws) (side : Nat) :
    (patch.apply draws).child side = (patch.child side).apply (draws.child side) := by
  induction patch with
  | nil => rfl
  | cons edit rest ih =>
    obtain ⟨target, value⟩ := edit
    funext path bound
    cases target with
    | nil =>
      simp [Patch.apply, Patch.child, Draws.child] at ih ⊢
      exact congrFun (congrFun ih path) bound
    | cons head tail =>
      by_cases h : side = head
      · subst head
        have step := congrFun (congrFun ih path) bound
        simp [Patch.apply, Patch.child, Draws.child] at step ⊢
        rw [step]
      · have step := congrFun (congrFun ih path) bound
        simp [Patch.apply, Patch.child, Draws.child, h] at step ⊢
        exact step

/-- Replace every draw in a region. The replacement receives addresses relative to it. -/
def Draws.replaceRegion : Path → Draws → Draws → Draws
  | [], replacement, _ => replacement
  | side :: target, replacement, base => fun path bound => match path with
    | [] => base [] bound
    | key :: rest =>
      if key = side then replaceRegion target replacement (base.child key) rest bound
      else base path bound

/-- An update changes either a finite list of points or a whole structural region. -/
inductive Edit where
  | points (patch : Patch)
  | region (path : Path) (replacement : Draws)

def Edit.apply : Edit → Draws → Draws
  | .points patch => patch.apply
  | .region path replacement => Draws.replaceRegion path replacement

def Edit.child : Edit → Nat → Edit
  | .points patch, side => .points (patch.child side)
  | .region [] replacement, side => .region [] (replacement.child side)
  | .region (key :: rest) replacement, side =>
    if side = key then .region rest replacement else .points []

@[simp] theorem Edit.child_apply (edit : Edit) (draws : Draws) (side : Nat) :
    (edit.apply draws).child side = (edit.child side).apply (draws.child side) := by
  cases edit with
  | points patch => exact Patch.child_apply patch draws side
  | region region replacement =>
    cases region with
    | nil => rfl
    | cons head rest =>
      funext path bound
      by_cases h : side = head <;> simp [Edit.apply, Edit.child, Draws.replaceRegion, Draws.child, Patch.apply, h]

/-- A relative trace. Pairing and sequencing link two existing traces in
constant time, so a cache hit does not require copying a subtree's events. -/
inductive Trace where
  | pure
  | choice (bound value : Nat)
  | seq (left right : Trace)
  | both (left right : Trace)
  | branch (tookLeft : Bool) (body : Trace)
  | call (body : Trace)
  deriving BEq, Repr

structure Result (β : Type) where
  value : β
  trace : Trace
  deriving BEq, Repr

/-- A successful comparison certifies sameness. An inconclusive comparison
lets replay conservatively recompute. -/
class CompareInput (α : Type) where
  same (old new : α) : Option (PLift (old = new))

instance (priority := low) : CompareInput α where
  same _ _ := none

instance [DecidableEq α] : CompareInput α where
  same old new := if h : old = new then some ⟨h⟩ else none

/-- A cache records a fresh evaluation at its indexed random source and input.
The result and trace are cached separately from the child states. -/
structure Replay (α β : Type) where
  eval : Draws → α → Result β
  Cache : Draws → α → Type
  read : {draws : Draws} → {input : α} →
    Cache draws input → { result : Result β // result = eval draws input }
  start : (draws : Draws) → (input : α) → Cache draws input
  recompute : {draws : Draws} → {old : α} → Cache draws old →
    (edit : Edit) → (input : α) → Option (PLift (old = input)) →
    Cache (edit.apply draws) input × List Path

namespace Replay

/-- The second component lists maximal reused subtrees by relative address. -/
def updateEdit (arrow : Replay α β) [CompareInput α] {draws : Draws} {old : α}
    (cache : arrow.Cache draws old) (edit : Edit) (input : α) :
    arrow.Cache (edit.apply draws) input × List Path :=
  match edit with
  | .points [] =>
    match CompareInput.same old input with
    | some ⟨equal⟩ => (equal ▸ cache, [[]])
    | none => arrow.recompute cache (.points []) input none
  | edit => arrow.recompute cache edit input none

def updateEditSameInput (arrow : Replay α β) {draws : Draws} {input : α}
    (cache : arrow.Cache draws input) (edit : Edit) :
    arrow.Cache (edit.apply draws) input × List Path :=
  match edit with
  | .points [] => (cache, [[]])
  | edit => arrow.recompute cache edit input (some ⟨rfl⟩)

def update (arrow : Replay α β) [CompareInput α] {draws : Draws} {old : α}
    (cache : arrow.Cache draws old) (patch : Patch) (input : α) :
    arrow.Cache (patch.apply draws) input × List Path :=
  arrow.updateEdit cache (.points patch) input

/-- Replay an edit when the caller already knows that the input is unchanged. -/
def updateSameInput (arrow : Replay α β) {draws : Draws} {input : α}
    (cache : arrow.Cache draws input) (patch : Patch) :
    arrow.Cache (patch.apply draws) input × List Path :=
  arrow.updateEditSameInput cache (.points patch)

theorem updateSameInput_correct (arrow : Replay α β) {draws : Draws} {input : α}
    (cache : arrow.Cache draws input) (patch : Patch) :
    (arrow.read (arrow.updateSameInput cache patch).1).val = arrow.eval (patch.apply draws) input :=
  (arrow.read (arrow.updateSameInput cache patch).1).property

/-- Incremental evaluation agrees with full replay, including its trace.
The returned cache can be supplied to the next update. -/
theorem update_correct (arrow : Replay α β) [CompareInput α] {draws : Draws} {old : α}
    (cache : arrow.Cache draws old) (patch : Patch) (input : α) :
    (arrow.read (arrow.update cache patch input).1).val = arrow.eval (patch.apply draws) input :=
  (arrow.read (arrow.update cache patch input).1).property

@[simp] theorem update_unchanged (arrow : Replay α β) [DecidableEq α] {draws : Draws}
    {input : α} (cache : arrow.Cache draws input) :
    arrow.update cache [] input = (cache, [[]]) := by
  simp [update, updateEdit, CompareInput.same] <;> rfl

private def leaf (run : Draws → α → Result β) : Replay α β where
  eval := run
  Cache := fun draws input => { result : Result β // result = run draws input }
  read := id
  start := fun draws input => ⟨run draws input, rfl⟩
  recompute := fun {draws} {_} _ patch input _ => (⟨run (patch.apply draws) input, rfl⟩, [])

def arr (f : α → β) : Replay α β :=
  leaf fun _ input => ⟨f input, .pure⟩

def choose : Replay Nat Nat :=
  leaf fun draws bound =>
    let value := draws [] bound % (bound + 1)
    ⟨value, .choice bound value⟩

private structure Entry (expected : Result β) (Children : Type) where
  state : Children
  result : Result β
  correct : result = expected

private def Entry.read (entry : Entry expected Children) :
    { result // result = expected } :=
  ⟨entry.result, entry.correct⟩

private def seqResult (first : Result β) (second : Result γ) : Result γ :=
  ⟨second.value, .seq first.trace second.trace⟩

private def evalSeq (f : Replay α β) (g : Replay β γ) (draws : Draws) (input : α) :
    Result γ :=
  let first := f.eval (draws.child 0) input
  seqResult first (g.eval (draws.child 1) first.value)

private abbrev SeqState (f : Replay α β) (g : Replay β γ) (draws : Draws) (input : α) :=
  Σ first : f.Cache (draws.child 0) input, g.Cache (draws.child 1) (f.read first).val.value

private def packSeq (f : Replay α β) (g : Replay β γ) {draws : Draws} {input : α}
    (first : f.Cache (draws.child 0) input)
    (second : g.Cache (draws.child 1) (f.read first).val.value) :
    Entry (evalSeq f g draws input) (SeqState f g draws input) :=
  ⟨⟨first, second⟩, seqResult (f.read first).val (g.read second).val, by
    rw [(g.read second).property, (f.read first).property]
    rfl⟩

private def updateChild (arrow : Replay α β) [CompareInput α] {draws : Draws} {old : α}
    (patch : Edit) (side : Nat) (cache : arrow.Cache (draws.child side) old) (input : α)
    (same : Option (PLift (old = input))) :
    arrow.Cache ((patch.apply draws).child side) input × List Path :=
  let childPatch := patch.child side
  let (updated, reused) := match same with
    | none => arrow.updateEdit cache childPatch input
    | some ⟨equal⟩ => arrow.updateEditSameInput (equal ▸ cache) childPatch
  (by simpa only [Edit.child_apply] using updated, reused.map (side :: ·))

def seq (f : Replay α β) (g : Replay β γ) [CompareInput α] [CompareInput β] : Replay α γ where
  eval := evalSeq f g
  Cache := fun draws input => Entry (evalSeq f g draws input) (SeqState f g draws input)
  read := Entry.read
  start := fun draws input =>
    let first := f.start (draws.child 0) input
    let second := g.start (draws.child 1) (f.read first).val.value
    packSeq f g first second
  recompute := fun cache patch input same =>
    let (first, left) := updateChild f patch 0 cache.state.1 input same
    let (second, right) := updateChild g patch 1 cache.state.2 (f.read first).val.value none
    (packSeq f g first second, left ++ right)

private def bothResult (first : Result β) (second : Result γ) : Result (β × γ) :=
  ⟨(first.value, second.value), .both first.trace second.trace⟩

private def evalBoth (f : Replay α β) (g : Replay α γ) (draws : Draws) (input : α) :
    Result (β × γ) :=
  bothResult (f.eval (draws.child 0) input) (g.eval (draws.child 1) input)

private abbrev BothState (f : Replay α β) (g : Replay α γ) (draws : Draws) (input : α) :=
  f.Cache (draws.child 0) input × g.Cache (draws.child 1) input

private def packBoth (f : Replay α β) (g : Replay α γ) {draws : Draws} {input : α}
    (first : f.Cache (draws.child 0) input) (second : g.Cache (draws.child 1) input) :
    Entry (evalBoth f g draws input) (BothState f g draws input) :=
  ⟨(first, second), bothResult (f.read first).val (g.read second).val, by
    rw [(f.read first).property, (g.read second).property]
    rfl⟩

def both (f : Replay α β) (g : Replay α γ) [CompareInput α] : Replay α (β × γ) where
  eval := evalBoth f g
  Cache := fun draws input => Entry (evalBoth f g draws input) (BothState f g draws input)
  read := Entry.read
  start := fun draws input => packBoth f g (f.start (draws.child 0) input) (g.start (draws.child 1) input)
  recompute := fun cache patch input same =>
    let (first, left) := updateChild f patch 0 cache.state.1 input same
    let (second, right) := updateChild g patch 1 cache.state.2 input same
    (packBoth f g first second, left ++ right)

private def evalArm (yes no : Replay α β) (selected : Bool) (draws : Draws) (input : α) :
    Result β :=
  match selected with
  | true =>
    let result := yes.eval (draws.child 0) input
    ⟨result.value, .branch true result.trace⟩
  | false =>
    let result := no.eval (draws.child 1) input
    ⟨result.value, .branch false result.trace⟩

private def ArmState (yes no : Replay α β) (selected : Bool) (draws : Draws) (input : α) : Type :=
  match selected with
  | true => yes.Cache (draws.child 0) input
  | false => no.Cache (draws.child 1) input

private def packArm (yes no : Replay α β) (selected : Bool) {draws : Draws} {input : α}
    (state : ArmState yes no selected draws input) :
    Entry (evalArm yes no selected draws input) (ArmState yes no selected draws input) := by
  cases selected
  · exact ⟨state, ⟨(no.read state).val.value, .branch false (no.read state).val.trace⟩,
      by rw [(no.read state).property]; rfl⟩
  · exact ⟨state, ⟨(yes.read state).val.value, .branch true (yes.read state).val.trace⟩,
      by rw [(yes.read state).property]; rfl⟩

private def startArm (yes no : Replay α β) (selected : Bool) (draws : Draws) (input : α) :
    ArmState yes no selected draws input :=
  match selected with
  | true => yes.start (draws.child 0) input
  | false => no.start (draws.child 1) input

private def updateArm (yes no : Replay α β) [CompareInput α] (old new : Bool)
    {draws : Draws} {oldInput : α} (cache : ArmState yes no old draws oldInput)
    (patch : Edit) (input : α) (same : Option (PLift (oldInput = input))) :
    ArmState yes no new (patch.apply draws) input × List Path :=
  match old, new with
  | true, true => updateChild yes patch 0 cache input same
  | false, false => updateChild no patch 1 cache input same
  | _, new => (startArm yes no new (patch.apply draws) input, [])

def branch (predicate : α → Bool) (yes no : Replay α β) [CompareInput α] : Replay α β where
  eval := fun draws input => evalArm yes no (predicate input) draws input
  Cache := fun draws input =>
    Entry (evalArm yes no (predicate input) draws input) (ArmState yes no (predicate input) draws input)
  read := Entry.read
  start := fun draws input =>
    packArm yes no (predicate input) (startArm yes no (predicate input) draws input)
  recompute := fun {_} {old} cache patch input same =>
    let (arm, reused) := updateArm yes no (predicate old) (predicate input) cache.state patch input same
    (packArm yes no (predicate input) arm, reused)

private def packDispatch (arrow : Replay Unit β) {draws : Draws}
    (cache : arrow.Cache draws ()) :
    Entry (arrow.eval draws ()) (arrow.Cache draws ()) :=
  let result := arrow.read cache
  ⟨cache, result.val, result.property⟩

/-- Select a replay program by input. A new input can select a different
program, so its old child cache is reusable only with evidence of equality. -/
def dispatch (program : α → Replay Unit β) [CompareInput α] : Replay α β where
  eval draws input := (program input).eval draws ()
  Cache draws input := Entry ((program input).eval draws ()) ((program input).Cache draws ())
  read := Entry.read
  start draws input :=
    let arrow := program input
    packDispatch arrow (arrow.start draws ())
  recompute := fun {draws} {old} cache patch input same =>
    let arrow := program input
    let same := match same with
      | some proof => some proof
      | none => CompareInput.same old input
    match same with
    | some ⟨equal⟩ =>
      let (child, reused) := arrow.updateEditSameInput (equal ▸ cache.state) patch
      (packDispatch arrow child, reused)
    | none => (packDispatch arrow (arrow.start (patch.apply draws) ()), [])

/-- Supply a fixed input without adding an address segment. -/
def withInput (arrow : Replay α β) (input : α) : Replay Unit β where
  eval draws _ := arrow.eval draws input
  Cache draws _ := arrow.Cache draws input
  read := arrow.read
  start draws _ := arrow.start draws input
  recompute cache patch _ _ := arrow.updateEditSameInput cache patch

private def callResult (result : Result β) : Result β :=
  ⟨result.value, .call result.trace⟩

private def packCall (body : Replay α β) {draws : Draws} {input : α}
    (state : body.Cache (draws.child 0) input) :
    Entry (callResult (body.eval (draws.child 0) input)) (body.Cache (draws.child 0) input) :=
  let result := body.read state
  ⟨state, callResult result.val, congrArg callResult result.property⟩

/-- Record a call and run its body under child zero, as structural tracing does. -/
def call (body : Replay α β) [CompareInput α] : Replay α β where
  eval draws input := callResult (body.eval (draws.child 0) input)
  Cache draws input := Entry (callResult (body.eval (draws.child 0) input)) (body.Cache (draws.child 0) input)
  read := Entry.read
  start draws input := packCall body (body.start (draws.child 0) input)
  recompute := fun cache patch input same =>
    let (state, reused) := updateChild body patch 0 cache.state input same
    (packCall body state, reused)

/-- Build a recursive replay program with no runtime fuel. A call is allowed
whenever its input has strictly smaller measure, including calls selected by a draw. -/
def fixDecreasing (measure : α → Nat)
    (body : (input : α) → ((next : α) → measure next < measure input → Replay Unit β) →
      Replay Unit β) (input : α) : Replay Unit β :=
  body input fun next _ => fixDecreasing measure body next
termination_by measure input

/-- Bounded recursion assembled from verified combinators. `base` defines
the behavior at exhausted fuel and can return an error type if desired. -/
def iterate (base : Replay α β) (body : Replay α β → Replay α β) : Nat → Replay α β
  | 0 => base
  | fuel + 1 => body (iterate base body fuel)

end Replay
end Basalt.Structured.Incremental

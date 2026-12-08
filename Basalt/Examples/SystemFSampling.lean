import Basalt.Structured.HostArrow
import Basalt.Structured.IncrementalTrie
import Basalt.Examples.SystemF

/-! Shared typed sampler and starting programs for the System F experiments. -/

namespace Basalt.Examples.SystemF.Sampling
open Basalt.Structured

structure Request where
  size : Nat
  depth : Nat
  context : List FType
  deriving BEq, DecidableEq, Hashable

def Request.smaller (request : Request) : Request :=
  { request with size := request.size - 1 }

def Request.underTerm (request : Request) (type : FType) : Request :=
  { request.smaller with context := type :: request.context }

def Request.underType (request : Request) : Request :=
  { request.smaller with
    depth := request.depth + 1, context := request.context.map (shift 1 0) }

structure Typed where
  term : Expr
  type : FType
  deriving BEq, DecidableEq

local infixl:70 " >>>ₕ " => HostArrow.seq

def keepInput [HostArrow G LeanFn] (first : G α β) (second : G (α × β) γ) :
    G α γ :=
  (HostArrow.both (HostArrow.arr id) first) >>>ₕ second

private def typeVariable [HostArrow G LeanFn] : G (Nat × Nat) FType :=
  (HostArrow.arr (fun request : Nat × Nat => request.1 - 1) >>>ₕ HostArrow.choose) >>>ₕ
    HostArrow.arr FType.var

def typeProgram [HostArrow G LeanFn] [HostSizedRecursion G] : G (Nat × Nat) FType :=
  HostSizedRecursion.fixSized (fun request => request.2 + 1) typeVariable fun self =>
    let fromVar := typeVariable (G := G)
    let smaller := HostArrow.arr fun request : Nat × Nat => (request.1, request.2 - 1)
    let arrow := smaller >>>ₕ ((HostArrow.both self self) >>>ₕ
      HostArrow.arr (fun (domain, codomain) => .arrow domain codomain))
    let universal := ((HostArrow.arr fun request : Nat × Nat =>
      (request.1 + 1, request.2 - 1)) >>>ₕ self) >>>ₕ (HostArrow.arr FType.all)
    let choices := keepInput ((HostArrow.arr fun _ => 3) >>>ₕ HostArrow.choose)
      (HostArrow.branch (fun (_, tag) => tag == 2) ((HostArrow.arr Prod.fst) >>>ₕ arrow)
        (HostArrow.branch (fun (_, tag) => tag == 3) ((HostArrow.arr Prod.fst) >>>ₕ universal)
          ((HostArrow.arr Prod.fst) >>>ₕ fromVar)))
    HostArrow.branch (fun request => request.2 == 0) fromVar choices

def annotationProgram [HostArrow G LeanFn] [HostSizedRecursion G] : G Request FType :=
  (HostArrow.arr fun request : Request => (request.depth, min request.size 1)) >>>ₕ typeProgram

def variableProgram [HostArrow G LeanFn] : G Request Typed :=
  keepInput ((HostArrow.arr fun request : Request => request.context.length - 1) >>>ₕ HostArrow.choose)
    (HostArrow.arr fun (request, index) =>
      ⟨.var index, request.context[index]?.getD (.var 0)⟩)

def neutralArguments (request : Request) : List (Nat × Nat × FType) :=
  request.context.zipIdx.flatMap fun (type, functionIndex) =>
    match type with
    | .arrow domain codomain => request.context.zipIdx.filterMap fun (argumentType, argumentIndex) =>
      if argumentType == domain then some (functionIndex, argumentIndex, codomain) else none
    | _ => []

def neutralProgram [HostArrow G LeanFn] : G Request Typed :=
  let use : G Request Typed := keepInput
    ((HostArrow.arr fun request => (neutralArguments request).length - 1) >>>ₕ HostArrow.choose)
    (HostArrow.arr fun (request, index) =>
      match (neutralArguments request)[index]? with
      | some (fn, arg, result) => ⟨.app (.var fn) (.var arg), result⟩
      | none => ⟨.var 0, request.context.head?.getD (.var 0)⟩)
  HostArrow.branch (fun request => (neutralArguments request).isEmpty) variableProgram use

def termProgram [HostArrow G LeanFn] [HostSizedRecursion G] : G Request Typed :=
  HostSizedRecursion.fixSized (fun request => request.size + 1) variableProgram fun self =>
    let body := fun extend : Request × FType → Request => (HostArrow.arr extend) >>>ₕ self
    let abstraction := keepInput annotationProgram
      ((HostArrow.both (HostArrow.arr Prod.snd)
        (body fun (request, type) => request.underTerm type)) >>>ₕ
          HostArrow.arr (fun (type, term) => ⟨.abs type term.term, .arrow type term.type⟩))
    let polymorphic := (HostArrow.arr Request.underType >>>ₕ self) >>>ₕ
      HostArrow.arr (fun term => ⟨.typeAbs term.term, .all term.type⟩)
    let application := keepInput ((HostArrow.arr Request.smaller) >>>ₕ self)
      ((HostArrow.both (HostArrow.arr Prod.snd)
        ((HostArrow.arr fun (request, arg) => request.underTerm arg.type) >>>ₕ self)) >>>ₕ
          HostArrow.arr (fun (arg, term) => ⟨.app (.abs arg.type term.term) arg.term, term.type⟩))
    let instantiation := (HostArrow.both ((HostArrow.arr Request.underType) >>>ₕ self) annotationProgram) >>>ₕ
      HostArrow.arr (fun (term, argument) =>
        ⟨.typeApp (.typeAbs term.term) argument, substitute true argument 0 term.type⟩)
    let eliminateUniversal : G (Request × Typed) Typed :=
      (HostArrow.both (HostArrow.arr Prod.snd) ((HostArrow.arr Prod.fst) >>>ₕ annotationProgram)) >>>ₕ
        HostArrow.arr (fun (head, argument) =>
          match head.type with
          | .all result => ⟨.typeApp head.term argument, substitute true argument 0 result⟩
          | _ => head)
    let elimination := keepInput ((HostArrow.arr Request.smaller) >>>ₕ self)
      (HostArrow.branch (fun (_, head) => match head.type with | .all _ => true | _ => false)
        eliminateUniversal (HostArrow.arr fun (request, head) =>
          match head.type with
          | .arrow domain codomain =>
            match request.context.zipIdx.find? (fun (type, _) => type == domain) with
            | some (_, index) => ⟨.app head.term (.var index), codomain⟩
            | none => head
          | _ => head))
    let arms : List (G Request Typed) :=
      [variableProgram, abstraction, polymorphic, application, instantiation, neutralProgram, elimination]
    let dispatch := arms.zipIdx.foldr (fun (arm, tag) rest =>
      HostArrow.branch (fun (_, selected) => selected == tag) ((HostArrow.arr Prod.fst) >>>ₕ arm) rest)
      ((HostArrow.arr Prod.fst) >>>ₕ variableProgram)
    HostArrow.branch (fun request => request.size == 0) variableProgram
      (keepInput ((HostArrow.arr fun _ => 6) >>>ₕ HostArrow.choose) dispatch)

def startRequest : Request :=
  ⟨4, ambientDepth, ambientContext⟩

structure Sample where
  left : Typed
  right : Typed
  body : Typed
  deriving BEq

def bodyRequest (request : Request) (left right : Typed) : Request :=
  { request with context := right.type :: left.type :: request.context }

def sampleWith [HostArrow G LeanFn] (left right : G Request Typed)
    (body : G Request Typed) : G Request Sample :=
  keepInput (HostArrow.both left right)
    ((HostArrow.both (HostArrow.arr Prod.snd)
      ((HostArrow.arr fun (request, left, right) => bodyRequest request left right) >>>ₕ body)) >>>ₕ
      HostArrow.arr (fun ((left, right), body) => ⟨left, right, body⟩))

def samplePrograms [HostArrow G LeanFn] [HostSizedRecursion G] : G Request Sample :=
  sampleWith termProgram termProgram termProgram

-- Keep the existing traced entry points for callers that supply their own arrows.
def keeping (first : TraceArrow α β) (second : TraceArrow (α × β) γ) :
    TraceArrow α γ := keepInput first second

def sampleType : TraceArrow (Nat × Nat) FType := typeProgram
def annotation : TraceArrow Request FType := annotationProgram
def termVar : TraceArrow Request Typed := variableProgram
def neutral : TraceArrow Request Typed := neutralProgram
def sampleTerm : TraceArrow Request Typed := termProgram

def programsWith (left right : TraceArrow Request Typed)
    (body : TraceArrow Request Typed := sampleTerm) : TraceArrow Request Sample :=
  sampleWith left right body

def programs : TraceArrow Request Sample := samplePrograms

/-- The same sampler with certified incremental updates. The size fields give
the call-depth bounds for term and type recursion. -/
def programsReplay : Incremental.Replay Request Sample := samplePrograms

/-- Start a replay snapshot using the same bounded draws as an addressed run. -/
def startReplay (seed : UInt64) (request : Request := startRequest) :
    programsReplay.Snapshot (AddressedRandomness.seededChoice seed) request :=
  programsReplay.snapshot (AddressedRandomness.seededChoice seed) request

def Sample.close (sample : Sample) : Expr :=
  let body := Expr.app
    (.app (.abs sample.left.type (.abs sample.right.type sample.body.term)) sample.left.term)
    sample.right.term
  .typeAbs (.typeAbs (startRequest.context.foldl (fun term type => .abs type term) body))

def drawSites (trace : List Event) : Array (Address × Nat) :=
  trace.toArray.filterMap fun event => match event with
    | .choice path bound _ => some (path, bound)
    | _ => none

abbrev Tape := Array ChoiceOverride

def toTapeState (tape : Tape) : AddressedRandomness :=
  { seed := 0, overrides := tape.toList.zipIdx.map fun (choice, index) => ([index], choice) }

structure Start where
  tape : Tape
  addressed : AddressedRandomness
  sample : Sample
  trace : List Event

def replayFuel : Nat := 12

def seededTape (seed : UInt64) : Tape := Id.run do
  let mut rng := SplitMix.ofSeed seed
  let mut tape : Tape := #[]
  for _ in [:128] do
    let (word, next) := rng.nextUInt64
    rng := next
    tape := tape.push (.seed word)
  return tape

def newStart (seed : UInt64) (verify := true) : IO Start := do
  let tape := seededTape seed
  let (sample, trace) ← TraceArrow.runPositioned programs replayFuel startRequest (toTapeState tape)
  let mut addressed : AddressedRandomness := { seed }
  for ((path, _), index) in (drawSites trace).toList.zipIdx do
    let some choice := tape[index]? | throw (IO.userError "initial trace exceeded tape")
    addressed := addressed.setChoice path choice
  if verify then
    let (copy, copiedTrace) ← TraceArrow.runAddressed programs replayFuel startRequest addressed
    unless copy.close == sample.close && copiedTrace == trace do
      throw (IO.userError "initial System F traces differ")
  return ⟨tape, addressed, sample, trace⟩

end Basalt.Examples.SystemF.Sampling

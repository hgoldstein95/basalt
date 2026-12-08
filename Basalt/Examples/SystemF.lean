/-! Syntax, typing, and beta reduction for the System F experiments. -/

namespace Basalt.Examples.SystemF

inductive FType where
  | var (index : Nat)
  | arrow (domain codomain : FType)
  | all (body : FType)
  deriving BEq, DecidableEq, Hashable, Repr

inductive Expr where
  | var (index : Nat)
  | abs (domain : FType) (body : Expr)
  | app (fn argument : Expr)
  | typeAbs (body : Expr)
  | typeApp (fn : Expr) (argument : FType)
  deriving BEq, DecidableEq, Hashable, Repr

def wellScoped (depth : Nat) : FType → Bool
  | .var i => i < depth
  | .arrow a b => wellScoped depth a && wellScoped depth b
  | .all a => wellScoped (depth + 1) a

def shift (amount cutoff : Nat) : FType → FType
  | .var i => .var (if cutoff ≤ i then i + amount else i)
  | .arrow a b => .arrow (shift amount cutoff a) (shift amount cutoff b)
  | .all a => .all (shift amount (cutoff + 1) a)

/-- Remove the variable at `cutoff`, inserting the replacement there. The mutation
omits weakening the replacement when its occurrence is under intervening binders. -/
def substituteUsing (weaken : Nat → Bool) (lower : Bool) (replacement : FType)
    (cutoff : Nat) : FType → FType
  | .var i =>
    if i == cutoff then
      if weaken cutoff then shift cutoff 0 replacement else replacement
    else .var (if lower && cutoff < i then i - 1 else i)
  | .arrow a b =>
    .arrow (substituteUsing weaken lower replacement cutoff a) (substituteUsing weaken lower replacement cutoff b)
  | .all a => .all (substituteUsing weaken lower replacement (cutoff + 1) a)

def substituteWith (weaken lower : Bool) := substituteUsing (fun _ => weaken) lower

def substitute (weaken : Bool) := substituteWith weaken true

def transformTypes (f : Nat → FType → FType) (cutoff : Nat) : Expr → Expr
  | .var i => .var i
  | .abs type body => .abs (f cutoff type) (transformTypes f cutoff body)
  | .app fn argument => .app (transformTypes f cutoff fn) (transformTypes f cutoff argument)
  | .typeAbs body => .typeAbs (transformTypes f (cutoff + 1) body)
  | .typeApp fn type => .typeApp (transformTypes f cutoff fn) (f cutoff type)

def infer (depth : Nat) (ctx : List FType) : Expr → Option FType
  | .var i => ctx[i]?
  | .abs domain body => do
    if !wellScoped depth domain then none
    else return .arrow domain (← infer depth (domain :: ctx) body)
  | .app fn argument => do
    let .arrow domain codomain ← infer depth ctx fn | none
    if (← infer depth ctx argument) == domain then some codomain else none
  | .typeAbs body =>
    .all <$> infer (depth + 1) (ctx.map (shift 1 0)) body
  | .typeApp fn argument => do
    if !wellScoped depth argument then none
    else
      let .all result ← infer depth ctx fn | none
      return substitute true argument 0 result

def shiftTerms (amount cutoff : Nat) : Expr → Expr
  | .var i => .var (if cutoff ≤ i then i + amount else i)
  | .abs ty body => .abs ty (shiftTerms amount (cutoff + 1) body)
  | .app fn arg => .app (shiftTerms amount cutoff fn) (shiftTerms amount cutoff arg)
  | .typeAbs body => .typeAbs (shiftTerms amount cutoff body)
  | .typeApp fn ty => .typeApp (shiftTerms amount cutoff fn) ty

def substTermWith (weakenTerm weakenType : Bool) (replacement : Expr)
    (cutoff : Nat) : Expr → Expr
  | .var i =>
    if i == cutoff then if weakenTerm then shiftTerms cutoff 0 replacement else replacement
    else .var (if cutoff < i then i - 1 else i)
  | .abs ty body => .abs ty (substTermWith weakenTerm weakenType replacement (cutoff + 1) body)
  | .app fn arg => .app (substTermWith weakenTerm weakenType replacement cutoff fn)
    (substTermWith weakenTerm weakenType replacement cutoff arg)
  | .typeAbs body =>
    let replacement := if weakenType then transformTypes (shift 1) 0 replacement else replacement
    .typeAbs (substTermWith weakenTerm weakenType replacement cutoff body)
  | .typeApp fn ty => .typeApp (substTermWith weakenTerm weakenType replacement cutoff fn) ty

def substTerm := substTermWith true true

/-- One weak-head step, with both term beta and type beta. -/
def step (weaken : Bool) : Expr → Option Expr
  | .app (.abs _ body) argument => some (substTerm argument 0 body)
  | .app fn argument => (fun next => .app next argument) <$> step weaken fn
  | .typeApp (.typeAbs body) argument =>
    some (transformTypes (substitute weaken argument) 0 body)
  | .typeApp fn argument => (fun next => .typeApp next argument) <$> step weaken fn
  | _ => none


def ambientDepth : Nat := 2

def ambientContext : List FType :=
  [.var 0, .var 1, .arrow (.var 0) (.var 0), .all (.arrow (.var 0) (.var 0))]

def termNodes : Expr → Nat
  | .var _ => 1
  | .abs _ body | .typeAbs body | .typeApp body _ => 1 + termNodes body
  | .app fn arg => 1 + termNodes fn + termNodes arg

def hasUniversal : FType → Bool
  | .var _ => false
  | .arrow left right => hasUniversal left || hasUniversal right
  | .all _ => true

/-- Cache only substantial type-beta bodies. The mutation omits the argument
from the cache key, so the second call can get the first instantiation back. -/
def cachedInstantiation (memo : Option (Expr × Expr)) (term : Expr) :
    Option (Expr × Option (Expr × Expr)) := do
  let .typeApp (.typeAbs body) argument := term | none
  if let some (key, result) := memo then
    if key == body then return (result, memo)
  let result := transformTypes (substitute true argument) 0 body
  return (result, if termNodes body ≥ 4 then some (body, result) else memo)

def cacheFailure (left right : Expr) (expected : FType) : Option Expr := do
  let (_, memo) ← cachedInstantiation none left
  let _ ← memo
  let (actual, _) ← cachedInstantiation memo right
  let type ← infer ambientDepth ambientContext actual
  if type == expected then none else some actual


/-- The pass/fail oracle used by both native fuzzing configurations.
A wrong result must still have a well-formed type. -/
@[export basalt_system_f_check_cache]
def checkCache (left right : Expr) : UInt8 :=
  match infer ambientDepth ambientContext right with
  | none => 2
  | some expected =>
    if (cacheFailure left right expected).isNone then 0
    else if (step true right >>= infer ambientDepth ambientContext) == some expected then 1
    else 2

/-- Try reductions in all contexts, including under type and term abstractions. -/
def contextualSteps (beta : Expr → Option Expr) (term : Expr) : List Expr :=
  (beta term).toList ++ match term with
  | .var _ => []
  | .abs type body => (contextualSteps beta body).map (.abs type)
  | .app fn arg =>
    (contextualSteps beta fn).map (fun fn => .app fn arg) ++
      (contextualSteps beta arg).map (.app fn)
  | .typeAbs body => (contextualSteps beta body).map .typeAbs
  | .typeApp fn type => (contextualSteps beta fn).map fun fn => .typeApp fn type

/-- The beta step at a redex, without any mutation. -/
def referenceBeta : Expr → Option Expr
  | .app (.abs _ body) argument => some (substTerm argument 0 body)
  | .typeApp (.typeAbs body) argument => some (transformTypes (substitute true argument) 0 body)
  | _ => none

/-- Type beta that weakens the argument only under the first two binders, so a polymorphic
argument substituted deeper keeps stale indices. -/
def deepBeta : Expr → Option Expr
  | .typeApp (.typeAbs body) argument =>
    if hasUniversal argument then
      some (transformTypes (substituteUsing (· < 2) true argument) 0 body)
    else none
  | _ => none

/-- Beta steps that each omit one weakening or lowering. -/
inductive Fault where
  | capturedType | staleTypeIndex | capturedTerm | termAcrossType
  deriving BEq

def Fault.label : Fault → String
  | .capturedType => "type beta captures a type variable"
  | .staleTypeIndex => "type beta leaves a stale outer index"
  | .capturedTerm => "term beta captures a term variable"
  | .termAcrossType => "term beta captures a type in its argument"

def faultyBeta (fault : Fault) : Expr → Option Expr
  | .app (.abs _ body) argument =>
    some (substTermWith (fault != .capturedTerm) (fault != .termAcrossType) argument 0 body)
  | .typeApp (.typeAbs body) argument =>
    some (transformTypes
      (substituteWith (fault != .capturedType) (fault != .staleTypeIndex) argument) 0 body)
  | _ => none

/-- A mutant beta step on a closed program, with `checkCache`'s result codes: a failure is a step
where the mutant and the reference differ and the mutant's result has a different, well-formed
type. -/
def checkMutant (beta : Expr → Option Expr) (program : Expr) : UInt8 :=
  match infer 0 [] program with
  | none => 2
  | some expected =>
    let changed := contextualSteps
      (fun redex => (beta redex).filter (fun candidate => some candidate != referenceBeta redex))
      program
    if !changed.any (fun edited => (infer 0 [] edited).any (· != expected)) then 0
    else if (contextualSteps referenceBeta program).all (infer 0 [] · == some expected) then 1
    else 2

/-- `faultyBeta` that fires only on a type redex whose argument has a universal, whose body has a
type abstraction, and whose body is at least three binders deep: the same fault, much rarer. -/
def gatedBeta (fault : Fault) : Expr → Option Expr
  | redex@(.typeApp (.typeAbs body) argument) =>
    if hasUniversal argument && containsTypeAbs body && binderDepth body ≥ 3 then
      faultyBeta fault redex
    else none
  | _ => none
where
  containsTypeAbs : Expr → Bool
    | .typeAbs _ => true
    | .abs _ body => containsTypeAbs body
    | .app fn argument => containsTypeAbs fn || containsTypeAbs argument
    | .typeApp fn _ => containsTypeAbs fn
    | .var _ => false
  binderDepth : Expr → Nat
    | .typeAbs body | .abs _ body => binderDepth body + 1
    | .app fn argument => max (binderDepth fn) (binderDepth argument)
    | .typeApp fn _ => binderDepth fn
    | .var _ => 0

/-- A term's skeleton: its constructors, with every variable index erased. -/
def skeleton : Expr → Expr
  | .var _ => .var 0
  | .abs type body => .abs (eraseType type) (skeleton body)
  | .app fn argument => .app (skeleton fn) (skeleton argument)
  | .typeAbs body => .typeAbs (skeleton body)
  | .typeApp fn type => .typeApp (skeleton fn) (eraseType type)
where
  eraseType : FType → FType
    | .var _ => .var 0
    | .arrow domain codomain => .arrow (eraseType domain) (eraseType codomain)
    | .all body => .all (eraseType body)

/-- A checker that memoises inferred types by skeleton, for terms of at least five nodes, answers
`right` with `left`'s type when their skeletons agree; with `checkCache`'s result codes. -/
def checkShapeCache (left right : Expr) : UInt8 :=
  match infer ambientDepth ambientContext left, infer ambientDepth ambientContext right with
  | some leftType, some rightType =>
    if termNodes left ≥ 5 && skeleton left == skeleton right && leftType != rightType then 1 else 0
  | _, _ => 2

/-- The deep-weakening oracle on a closed program. -/
@[export basalt_system_f_check_deep]
def checkDeep (program : Expr) : UInt8 :=
  checkMutant deepBeta program

end Basalt.Examples.SystemF

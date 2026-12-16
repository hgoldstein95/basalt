import Basalt.Examples.Etna.BST

/-! Etna's simply-typed lambda calculus workload (`alpaylan/etna-haskell-stlc`): the parallel
reduction with its ten mutants in shifting and substitution, the two preservation properties, the
20 tasks with their witnesses, and two generator families as host generators. -/

namespace Basalt.Examples.Etna.STLC
open Basalt.Structured
open Basalt.Examples.Etna.BST (Sexp)

inductive Typ where
  | bool
  | fn (dom cod : Typ)
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable

inductive Expr where
  | var (index : Int)
  | lit (value : Bool)
  | abs (type : Typ) (body : Expr)
  | app (fn arg : Expr)
  deriving BEq, Repr, Inhabited, Hashable

def Typ.size : Typ → Nat
  | .bool => 1
  | .fn a b => a.size + b.size + 1

def Typ.isFn : Typ → Bool
  | .fn .. => true
  | .bool => false

def Typ.dom : Typ → Typ
  | .fn a _ => a
  | .bool => .bool

def Typ.cod : Typ → Typ
  | .fn _ b => b
  | .bool => .bool

/-- The implementation's variants: `base` is correct, the rest are Etna's mutants. -/
inductive Mutant where
  | base | shiftVarNone | shiftVarAll | shiftVarLeq | shiftAbsNoIncr | substVarAll | substVarNone
  | substAbsNoShift | substAbsNoIncr | substTopNoShift | substTopNoShiftBack
  deriving BEq, Repr, Inhabited

def Mutant.ofName : String → Option Mutant
  | "shift_var_none" => some .shiftVarNone | "shift_var_all" => some .shiftVarAll
  | "shift_var_leq" => some .shiftVarLeq | "shift_abs_no_incr" => some .shiftAbsNoIncr
  | "subst_var_all" => some .substVarAll | "subst_var_none" => some .substVarNone
  | "subst_abs_no_shift" => some .substAbsNoShift | "subst_abs_no_incr" => some .substAbsNoIncr
  | "substTop_no_shift" => some .substTopNoShift | "substTop_no_shift_back" => some .substTopNoShiftBack
  | _ => none

open Expr

def getTyp (ctx : List Typ) : Expr → Option Typ
  | var n => if 0 ≤ n && n < ctx.length then ctx[n.toNat]? else none
  | lit _ => some .bool
  | abs t e => (getTyp (t :: ctx) e).map (.fn t)
  | app e1 e2 => do
    let .fn t11 t12 ← getTyp ctx e1 | none
    let t2 ← getTyp ctx e2
    if t11 == t2 then some t12 else none

def typeCheck (ctx : List Typ) (e : Expr) (t : Typ) : Bool := getTyp ctx e == some t

def shiftFrom (m : Mutant) (d : Int) (c : Int) : Expr → Expr
  | var n =>
    match m with
    | .shiftVarNone => var n
    | .shiftVarAll => var (n + d)
    | .shiftVarLeq => if n ≤ c then var n else var (n + d)
    | _ => if n < c then var n else var (n + d)
  | lit b => lit b
  | abs t e => if m == .shiftAbsNoIncr then abs t (shiftFrom m d c e) else abs t (shiftFrom m d (c + 1) e)
  | app e1 e2 => app (shiftFrom m d c e1) (shiftFrom m d c e2)

def shift (m : Mutant) (d : Int) : Expr → Expr := shiftFrom m d 0

def subst (m : Mutant) (n : Int) (s : Expr) : Expr → Expr
  | var k =>
    match m with
    | .substVarAll => s
    | .substVarNone => var k
    | _ => if k == n then s else var k
  | lit b => lit b
  | abs t e =>
    match m with
    | .substAbsNoShift => abs t (subst m (n + 1) s e)
    | .substAbsNoIncr => abs t (subst m n (shift m 1 s) e)
    | _ => abs t (subst m (n + 1) (shift m 1 s) e)
  | app e1 e2 => app (subst m n s e1) (subst m n s e2)

def substTop (m : Mutant) (s e : Expr) : Expr :=
  match m with
  | .substTopNoShift => subst m 0 s e
  | .substTopNoShiftBack => subst m 0 (shift m 1 s) e
  | _ => shift m (-1) (subst m 0 (shift m 1 s) e)

def pstep (m : Mutant) : Expr → Option Expr
  | abs t e => (pstep m e).map (abs t)
  | app (abs _ e1) e2 =>
    some (substTop m ((pstep m e2).getD e2) ((pstep m e1).getD e1))
  | app e1 e2 =>
    match pstep m e1, pstep m e2 with
    | none, none => none
    | me1, me2 => some (app (me1.getD e1) (me2.getD e2))
  | _ => none

def multistep (m : Mutant) : Nat → Expr → Option Expr
  | 0, _ => none
  | fuel + 1, e =>
    match pstep m e with
    | none => some e
    | some e' => multistep m fuel e'

def mtypeCheck : Option Expr → Typ → Bool
  | some e, t => typeCheck [] e t
  | none, _ => true

structure Property where
  name : String
  holds : Mutant → Expr → Option Bool

def properties : List Property :=
  [⟨"SinglePreserve", fun m e => (getTyp [] e).map fun t => mtypeCheck (pstep m e) t⟩,
   ⟨"MultiPreserve", fun m e => (getTyp [] e).map fun t => mtypeCheck (multistep m 40 e) t⟩]

def property? (name : String) : Option Property := properties.find? (·.name == name)

/-! ## Tasks and witnesses, verbatim from the workload's `etna.toml` -/

def witnesses : List (String × String) :=
  [("shift_var_none", "(Abs TBool (App (Abs TBool (Var 1)) (Bool #t)))"),
   ("shift_var_all", "(App (Abs TBool (Abs TBool (Var 0))) (Bool #t))"),
   ("shift_var_leq", "(App (Abs TBool (App (Abs TBool (Abs (TFun TBool TBool) (Var 1))) (Var 0))) (Bool #t))"),
   ("shift_abs_no_incr", "(App (Abs TBool (Abs TBool (Var 0))) (Bool #t))"),
   ("subst_var_all", "(Abs (TFun TBool TBool) (App (Abs TBool (Var 1)) (Bool #t)))"),
   ("subst_var_none", "(App (Abs TBool (Var 0)) (Bool #t))"),
   ("subst_abs_no_shift", "(App (Abs TBool (App (Abs TBool (Abs (TFun TBool TBool) (Var 1))) (Var 0))) (Bool #t))"),
   ("subst_abs_no_incr", "(App (Abs TBool (Abs (TFun TBool TBool) (Var 1))) (Bool #t))"),
   ("substTop_no_shift", "(Abs TBool (App (Abs TBool (Var 1)) (Bool #t)))"),
   ("substTop_no_shift_back", "(Abs TBool (App (Abs TBool (Var 0)) (Var 0)))")]

/-- Each mutant is a task under both properties, with the same witness. -/
def tasks : List (String × String × String) :=
  witnesses.flatMap fun (m, w) => [(m, "SinglePreserve", w), (m, "MultiPreserve", w)]

partial def Sexp.typ : Sexp → Option Typ
  | .atom "TBool" | .list [.atom "TBool"] => some .bool
  | .list [.atom "TFun", a, b] => do return .fn (← Sexp.typ a) (← Sexp.typ b)
  | _ => none

partial def Sexp.expr : Sexp → Option Expr
  | .list [.atom "Var", .atom n] => do return var (← n.toInt?)
  | .list [.atom "Bool", .atom b] => some (lit (b == "#t"))
  | .list [.atom "Abs", t, e] => do return abs (← Sexp.typ t) (← Sexp.expr e)
  | .list [.atom "App", a, b] => do return app (← Sexp.expr a) (← Sexp.expr b)
  | _ => none

def Expr.parse (text : String) : Option Expr := (Sexp.parse text).bind Sexp.expr

/-! ## Generators

`naive` is the Haskell `Quick` strategy: untyped terms of depth 4 with variable indices in
`[-1000, 1000]`, so most are discarded by the precondition. `bespoke` is the Rocq workload's
type-directed `gSized`: a random type, then a term of it at size 5, each step choosing uniformly
among the options that can succeed (the Rocq generator's backtracking only skips a variable when
none has the type). Types are drawn as in the Haskell `genTypQ`, depth 4 for `naive` and 2 for
the type `bespoke` aims at and the argument types it introduces. -/

def boolTyp [HostArrow G LeanFn] : G α Typ := HostArrow.arr fun _ => .bool

def typGen [HostArrow G LeanFn] [HostSizedRecursion G] : G Nat Typ :=
  host_generator[G] rec self depth with (depth + 1, boolTyp) => do
    if depth == 0 then
      host_call(boolTyp, depth)
    else
      let tag ← choose 3
      if tag == 0 then
        host_call(boolTyp, depth)
      else
        let pair ← host_both(self (depth - 1), self (depth - 1))
        return Typ.fn pair.1 pair.2

def litGen [HostArrow G LeanFn] : G α Expr :=
  host_generator[G] fun _input => do
    let b ← choose 1
    return Expr.lit (b == 1)

def wildVar [HostArrow G LeanFn] : G α Expr :=
  host_generator[G] fun _input => do
    let n ← choose 2000
    return Expr.var (Int.ofNat n - 1000)

def naiveLeaf [HostArrow G LeanFn] : G Nat Expr :=
  host_generator[G] fun depth => do
    let tag ← choose 1
    if tag == 0 then
      host_call(wildVar, depth)
    else
      host_call(litGen, depth)

def naiveExpr [HostArrow G LeanFn] [HostSizedRecursion G] : G Nat Expr :=
  host_generator[G] rec self depth with (depth + 1, naiveLeaf) => do
    if depth == 0 then
      host_call(naiveLeaf, depth)
    else
      let tag ← choose 3
      if tag == 0 then
        host_call(wildVar, depth)
      else
        if tag == 1 then
          host_call(litGen, depth)
        else
          if tag == 2 then
            let type ← host_call(typGen, depth - 1)
            let body ← self (depth - 1)
            return Expr.abs type body
          else
            let pair ← host_both(self (depth - 1), self (depth - 1))
            return Expr.app pair.1 pair.2

/-- The indices of `env` that hold `t`. -/
def candidates (env : List Typ) (t : Typ) : List Nat :=
  (List.range env.length).filter fun i => env[i]? == some t

/-- A closed-form inhabitant of `t` in `env`: a literal at `bool`, an abstraction at a function. -/
def zeroGen [HostArrow G LeanFn] [HostSizedRecursion G] : G (List Typ × Typ) Expr :=
  host_generator[G] rec self goal with (goal.2.size + 1, litGen) => do
    if goal.2.isFn then
      let body ← self (goal.2.dom :: goal.1, goal.2.cod)
      return Expr.abs goal.2.dom body
    else
      host_call(litGen, goal)

def varGen [HostArrow G LeanFn] : G (List Typ × Typ) Expr :=
  host_generator[G] fun goal => do
    let index ← choose ((candidates goal.1 goal.2).length - 1)
    return Expr.var (Int.ofNat ((candidates goal.1 goal.2).getD index 0))

def zeroOf [HostArrow G LeanFn] [HostSizedRecursion G] : G (List Typ × Typ × Nat) Expr :=
  HostArrow.seq (HostArrow.arr fun goal => (goal.1, goal.2.1)) zeroGen

/-- The options at `goal`, in order: a variable (when one has the type), then either the zero
term (at size 0) or an application and an introduction. -/
def optionsAt (goal : List Typ × Typ × Nat) : List Nat :=
  (if (candidates goal.1 goal.2.1).isEmpty then [] else [0]) ++
    (if goal.2.2 == 0 then [1] else [2, 3])

def bespokeExpr [HostArrow G LeanFn] [HostSizedRecursion G] : G (List Typ × Typ × Nat) Expr :=
  host_generator[G] rec self goal with (goal.2.2 + 1, zeroOf) => do
    let tag ← choose ((optionsAt goal).length - 1)
    let option := (optionsAt goal).getD tag 1
    if option == 0 then
      host_call(varGen, (goal.1, goal.2.1))
    else
      if option == 1 then
        host_call(zeroOf, goal)
      else
        if option == 2 then
          let argument ← host_call(typGen, 2)
          let pair ← host_both(self (goal.1, Typ.fn argument goal.2.1, goal.2.2 - 1),
            self (goal.1, argument, goal.2.2 - 1))
          return Expr.app pair.1 pair.2
        else
          if goal.2.1.isFn then
            let body ← self (goal.2.1.dom :: goal.1, goal.2.1.cod, goal.2.2 - 1)
            return Expr.abs goal.2.1.dom body
          else
            host_call(litGen, goal)

inductive Family where
  | naive | bespoke
  deriving BEq, Repr, Inhabited

def Family.name : Family → String
  | .naive => "naive" | .bespoke => "bespoke"

def expr [HostArrow G LeanFn] [HostSizedRecursion G] : G Family Expr :=
  host_generator[G] fun family => do
    if family == .naive then
      host_call(naiveExpr, 4)
    else
      let type ← host_call(typGen, 2)
      host_call(bespokeExpr, ([], type, 5))

end Basalt.Examples.Etna.STLC

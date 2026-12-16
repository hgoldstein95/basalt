import Basalt.Structured.HostElab

/-! Etna's System F<: workloads: `alpaylan/etna-haskell-fsub` and `alpaylan/etna-rocq-systemf`,
which are one calculus (bounded quantification over `Top`) with the same 18 mutants and two
preservation properties, differing in two details of the type checker (`Dialect`). Etna ships no
witnesses for either. Generators: a naive one after the Haskell `QuickIndex` strategy, and the
Rocq workload's type-directed `gSized`, and that generator
letting applications appear under binders. -/

namespace Basalt.Examples.Etna.FSub
open Basalt.Structured

inductive Typ where
  | top
  | tvar (index : Int)
  | arr (dom cod : Typ)
  | all (bound body : Typ)
  deriving BEq, Repr, Inhabited, Hashable

inductive Term where
  | var (index : Int)
  | abs (type : Typ) (body : Term)
  | app (fn arg : Term)
  | tabs (bound : Typ) (body : Term)
  | tapp (fn : Term) (arg : Typ)
  deriving BEq, Repr, Inhabited, Hashable

inductive Env where
  | empty
  | evar (rest : Env) (type : Typ)
  | ebound (rest : Env) (bound : Typ)
  deriving BEq, Repr, Inhabited

/-- The Haskell checker shifts a type variable's bound at each binder it is looked up through,
checks well-formedness before promoting a variable, and uses signed indices; the Rocq one does
none of these, and its indices are naturals. -/
inductive Dialect where
  | haskell | rocq
  deriving BEq, Repr, Inhabited

inductive Mutant where
  | base | shiftAbsNoIncr | shiftTypTabsNoIncr | shiftVarAll | shiftVarNoIncr | substAbsNoIncr
  | substAbsNoShift | substTabsNoShift | substTypTabsNoIncr | substTypTabsNoShift | substVarFlip
  | substVarNoDecr | tshiftAllNoIncr | tshiftTvarAll | tshiftTvarNoIncr | tsubstAllNoTshift
  | tsubstTvarFlip | tsubstTvarNoShift | tsubstTvarOverShift
  deriving BEq, Repr, Inhabited

def mutantNames : List (String × Mutant) :=
  [("shift_abs_no_incr", .shiftAbsNoIncr), ("shift_typ_tabs_no_incr", .shiftTypTabsNoIncr),
   ("shift_var_all", .shiftVarAll), ("shift_var_no_incr", .shiftVarNoIncr),
   ("subst_abs_no_incr", .substAbsNoIncr), ("subst_abs_no_shift", .substAbsNoShift),
   ("subst_tabs_no_shift", .substTabsNoShift), ("subst_typ_tabs_no_incr", .substTypTabsNoIncr),
   ("subst_typ_tabs_no_shift", .substTypTabsNoShift), ("subst_var_flip", .substVarFlip),
   ("subst_var_no_decr", .substVarNoDecr), ("tshift_all_no_incr", .tshiftAllNoIncr),
   ("tshift_tvar_all", .tshiftTvarAll), ("tshift_tvar_no_incr", .tshiftTvarNoIncr),
   ("tsubst_all_no_tshift", .tsubstAllNoTshift), ("tsubst_tvar_flip", .tsubstTvarFlip),
   ("tsubst_tvar_no_shift", .tsubstTvarNoShift), ("tsubst_tvar_over_shift", .tsubstTvarOverShift)]

def Mutant.ofName (name : String) : Option Mutant := (mutantNames.find? (·.1 == name)).map (·.2)

/-- An implementation: which checker, and which mutant is compiled in (into the checker too, as
in Etna, since it shares `tshift` and `tsubst`). -/
structure Impl where
  dialect : Dialect
  mutant : Mutant := .base

open Typ Term Env

section
variable (I : Impl)

def Impl.dec (y : Int) : Int := if I.dialect == .rocq then max 0 (y - 1) else y - 1

def tshift (x : Int) : Typ → Typ
  | top => top
  | tvar y =>
    match I.mutant with
    | .tshiftTvarAll => tvar (1 + y)
    | .tshiftTvarNoIncr => tvar y
    | _ => if x ≤ y then tvar (1 + y) else tvar y
  | arr a b => arr (tshift x a) (tshift x b)
  | all a b =>
    if I.mutant == .tshiftAllNoIncr then all (tshift x a) (tshift x b)
    else all (tshift x a) (tshift (1 + x) b)

def shift (x : Int) : Term → Term
  | var y =>
    match I.mutant with
    | .shiftVarAll => var (1 + y)
    | .shiftVarNoIncr => var y
    | _ => if x ≤ y then var (1 + y) else var y
  | abs t b => if I.mutant == .shiftAbsNoIncr then abs t (shift x b) else abs t (shift (1 + x) b)
  | app a b => app (shift x a) (shift x b)
  | tabs t b => tabs t (shift x b)
  | tapp a t => tapp (shift x a) t

def shiftTyp (x : Int) : Term → Term
  | var y => var y
  | abs t b => abs (tshift I x t) (shiftTyp x b)
  | app a b => app (shiftTyp x a) (shiftTyp x b)
  | tabs t b =>
    if I.mutant == .shiftTypTabsNoIncr then tabs (tshift I x t) (shiftTyp x b)
    else tabs (tshift I x t) (shiftTyp (1 + x) b)
  | tapp a t => tapp (shiftTyp x a) (tshift I x t)

def tsubst : Typ → Int → Typ → Typ
  | top, _, _ => top
  | tvar y, x, t' =>
    match I.mutant with
    | .tsubstTvarFlip => if y < x then tvar (I.dec y) else if y == x then t' else tvar y
    | .tsubstTvarNoShift => if y < x then tvar y else if y == x then t' else tvar y
    | .tsubstTvarOverShift => if y < x then tvar (I.dec y) else if y == x then t' else tvar (I.dec y)
    | _ => if y < x then tvar y else if y == x then t' else tvar (I.dec y)
  | arr a b, x, t' => arr (tsubst a x t') (tsubst b x t')
  | all a b, x, t' =>
    if I.mutant == .tsubstAllNoTshift then all (tsubst a x t') (tsubst b (1 + x) t')
    else all (tsubst a x t') (tsubst b (1 + x) (tshift I 0 t'))

def subst : Term → Int → Term → Term
  | var y, x, t' =>
    match I.mutant with
    | .substVarFlip => if y < x then var (I.dec y) else if y == x then t' else var y
    | .substVarNoDecr => if y < x then var y else if y == x then t' else var y
    | _ => if y < x then var y else if y == x then t' else var (I.dec y)
  | abs t b, x, t' =>
    match I.mutant with
    | .substAbsNoShift => abs t (subst b (1 + x) t')
    | .substAbsNoIncr => abs t (subst b x (shift I 0 t'))
    | _ => abs t (subst b (1 + x) (shift I 0 t'))
  | app a b, x, t' => app (subst a x t') (subst b x t')
  | tabs t b, x, t' =>
    if I.mutant == .substTabsNoShift then tabs t (subst b x t') else tabs t (subst b x (shiftTyp I 0 t'))
  | tapp a t, x, t' => tapp (subst a x t') t

def substTyp : Term → Int → Typ → Term
  | var y, _, _ => var y
  | abs t b, x, ty => abs (tsubst I t x ty) (substTyp b x ty)
  | app a b, x, ty => app (substTyp a x ty) (substTyp b x ty)
  | tabs t b, x, ty =>
    match I.mutant with
    | .substTypTabsNoIncr => tabs (tsubst I t x ty) (substTyp b x (tshift I 0 ty))
    | .substTypTabsNoShift => tabs (tsubst I t x ty) (substTyp b (1 + x) ty)
    | _ => tabs (tsubst I t x ty) (substTyp b (1 + x) (tshift I 0 ty))
  | tapp a t, x, ty => tapp (substTyp a x ty) (tsubst I t x ty)

partial def pstep : Term → Option Term
  | abs t b => (pstep b).map (abs t)
  | app (abs _ t1) t2 => some (subst I ((pstep t1).getD t1) 0 ((pstep t2).getD t2))
  | app t1 t2 =>
    match pstep t1, pstep t2 with
    | none, none => none
    | a, b => some (app (a.getD t1) (b.getD t2))
  | tabs t b => (pstep b).map (tabs t)
  | tapp (tabs _ t) ty => some (substTyp I ((pstep t).getD t) 0 ty)
  | tapp t ty => (pstep t).map (tapp · ty)
  | var _ => none

def multistep : Nat → Term → Option Term
  | 0, _ => none
  | fuel + 1, e =>
    match pstep I e with
    | none => some e
    | some e' => multistep fuel e'

def getVar : Env → Int → Option Typ
  | empty, _ => none
  | ebound e _, x => (getVar e x).map (tshift I 0)
  | evar e ty, x => if x == 0 then some ty else getVar e (x - 1)

def getBound : Env → Int → Option Typ
  | empty, _ => none
  | evar e _, x => getBound e x
  | ebound e ty, x =>
    let found := if x == 0 then some ty else getBound e (x - 1)
    if I.dialect == .haskell then found.map (tshift I 0) else found

def wfTyp (e : Env) : Typ → Bool
  | top => true
  | tvar x => (getBound I e x).isSome
  | arr a b => wfTyp e a && wfTyp e b
  | all a b => wfTyp e a && wfTyp (ebound e a) b

def wfEnv : Env → Bool
  | empty => true
  | evar e ty | ebound e ty => wfTyp I e ty && wfEnv e

def promoteTVar : Nat → Env → Typ → Option Typ
  | 0, _, _ => none
  | fuel + 1, e, ty =>
    let wf := wfEnv I e && wfTyp I e ty
    match ty with
    | tvar n =>
      if I.dialect == .haskell && !wf then none else (getBound I e n).bind (promoteTVar fuel e)
    | _ => if wf then some ty else none

def subCheck : Nat → Env → Typ → Typ → Bool
  | 0, _, _, _ => false
  | _ + 1, e, ty1, top => wfEnv I e && wfTyp I e ty1
  | fuel + 1, e, tvar x1, ty2 =>
    if tvar x1 == ty2 then wfEnv I e && wfTyp I e (tvar x1)
    else match getBound I e x1 with
      | some ty1' => subCheck fuel e ty1' ty2
      | none => false
  | fuel + 1, e, arr s1 s2, arr t1 t2 => subCheck fuel e t1 s1 && subCheck fuel e s2 t2
  | fuel + 1, e, all s1 s2, all t1 t2 => subCheck fuel e t1 s1 && subCheck fuel (ebound e t1) s2 t2
  | _ + 1, _, _, _ => false

def getTyp (fuel : Nat) : Env → Term → Option Typ
  | e, var x => if wfEnv I e then getVar I e x else none
  | e, abs t1 b => (getTyp fuel (evar e t1) b).map (arr t1)
  | e, app a b => do
    let ty1 ← getTyp fuel e a
    let .arr t11 t12 ← promoteTVar I fuel e ty1 | none
    let ty2 ← getTyp fuel e b
    if subCheck I fuel e ty2 t11 then some t12 else none
  | e, tabs t1 b => (getTyp fuel (ebound e t1) b).map (all t1)
  | e, tapp a t2 => do
    let ty1 ← getTyp fuel e a
    let .all t11 t12 ← promoteTVar I fuel e ty1 | none
    if subCheck I fuel e t2 t11 then some (tsubst I t12 0 t2) else none

/-- The Rocq checker's fuel; the Haskell one runs unbounded, which loops on `tshift_tvar_no_incr`. -/
def typeCheck (e : Env) (t : Term) (ty : Typ) : Bool :=
  match getTyp I 1000 e t with
  | some ty' => subCheck I 1000 e ty' ty
  | none => false

def mtypeCheck : Option Term → Typ → Bool
  | some t, ty => typeCheck I .empty t ty
  | none, _ => true

end

structure Property where
  name : String
  holds : Impl → Term → Option Bool

/-- Each property steps only under its `fun`, so only a typed term is stepped. Passing the stepped
term as an argument to `.map` evaluates it eagerly: an ill-typed self-application then doubles at
each of the 40 steps, and a run used 12 GB within 30 s. -/
def properties : List Property :=
  [⟨"SinglePreserve", fun I t => (getTyp I 40 .empty t).map fun ty => mtypeCheck I (pstep I t) ty⟩,
   ⟨"MultiPreserve", fun I t =>
      (getTyp I 40 .empty t).map fun ty => mtypeCheck I (multistep I 40 t) ty⟩]

def property? (name : String) : Option Property := properties.find? (·.name == name)

/-- Every mutant under both properties: Etna's task list for both workloads. -/
def tasks : List (String × String) :=
  mutantNames.flatMap fun (m, _) => [(m, "SinglePreserve"), (m, "MultiPreserve")]

/-! ## Generators

`naive` follows the Haskell `QuickIndex` strategy: every constructor equally likely and indices
in `{0, 1, 2}`, at a fixed depth (5 for terms, 2 for types) in place of QuickCheck's size.
`bespoke` is the Rocq `gSized`: a type from `genExactTyp 5`, then a term of it from
`genExactTerm 5`. Rocq's `frequency_` keeps only options of negative weight, so it always takes its
default: the depth-0 type is always `∀ X <: Top. X → X` and the replacement step always keeps
the type; both are reproduced. Where Rocq backtracks to another option on failure, this picks
uniformly among the options that can apply, and a failure yields `none`. -/

def topTyp [HostArrow G LeanFn] : G α Typ := HostArrow.arr fun _ => .top

def noTerm [HostArrow G LeanFn] : G α (Option Term) := HostArrow.arr fun _ => none

def naiveTyp [HostArrow G LeanFn] [HostSizedRecursion G] : G Nat Typ :=
  host_generator[G] rec self depth with (depth + 1, topTyp) => do
    if depth == 0 then
      host_call(topTyp, depth)
    else
      let tag ← choose 3
      if tag == 0 then
        host_call(topTyp, depth)
      else
        if tag == 1 then
          let index ← choose 2
          return Typ.tvar (Int.ofNat index)
        else
          let pair ← host_both(self (depth - 1), self (depth - 1))
          return if tag == 2 then Typ.arr pair.1 pair.2 else Typ.all pair.1 pair.2

def varZero [HostArrow G LeanFn] : G α Term := HostArrow.arr fun _ => .var 0

def naiveTerm [HostArrow G LeanFn] [HostSizedRecursion G] : G Nat Term :=
  host_generator[G] rec self depth with (depth + 1, varZero) => do
    if depth == 0 then
      host_call(varZero, depth)
    else
      let tag ← choose 4
      if tag == 0 then
        let index ← choose 2
        return Term.var (Int.ofNat index)
      else
        if tag == 2 then
          let pair ← host_both(self (depth - 1), self (depth - 1))
          return Term.app pair.1 pair.2
        else
          let type ← host_call(naiveTyp, 2)
          let body ← self (depth - 1)
          return if tag == 1 then Term.abs type body
            else if tag == 3 then Term.tabs type body else Term.tapp body type

def correct : Impl := { dialect := .rocq }

def countTVar : Env → Nat
  | .empty => 0
  | .evar e _ => countTVar e
  | .ebound e _ => countTVar e + 1

/-- Rocq's `genBoundHelper`: the variables whose type, lifted past the type binders between,
is `ty`. -/
def boundVars (e : Env) (ty : Typ) : List Int :=
  go 0 0 e
where
  lift : Nat → Typ → Typ
    | 0, t => t
    | n + 1, t => lift n (tshift correct 0 t)
  go (n m : Nat) : Env → List Int
    | .empty => []
    | .ebound e _ => go n (m + 1) e
    | .evar e t => (if lift m t == ty then [Int.ofNat n] else []) ++ go (n + 1) m e

def Typ.isArr : Typ → Bool | .arr .. => true | _ => false
def Typ.isAll : Typ → Bool | .all .. => true | _ => false
def Typ.left : Typ → Typ | .arr a _ | .all a _ => a | t => t
def Typ.right : Typ → Typ | .arr _ b | .all _ b => b | t => t

def Typ.depth : Typ → Nat
  | .arr a b | .all a b => max a.depth b.depth + 1
  | _ => 1

def baseTyp [HostArrow G LeanFn] : G α Typ :=
  HostArrow.arr fun _ => .all .top (.arr (.tvar 0) (.tvar 0))

/-- `genExactTyp`: weights 2 for a quantifier, 2 for an arrow, 1 for the base type. -/
def exactTyp [HostArrow G LeanFn] [HostSizedRecursion G] : G (Nat × Env) Typ :=
  host_generator[G] rec self request with (request.1 + 1, baseTyp) => do
    if request.1 == 0 then
      host_call(baseTyp, request)
    else
      let tag ← choose 4
      if tag == 4 then
        host_call(baseTyp, request)
      else
        if tag < 2 then
          let pick ← choose 1
          if pick == 0 then
            let body ← self (request.1 - 1, Env.ebound request.2 Typ.top)
            return Typ.all Typ.top body
          else
            let bound ← self (request.1 - 1, request.2)
            let body ← self (request.1 - 1, Env.ebound request.2 bound)
            return Typ.all bound body
        else
          let pick ← choose (if countTVar request.2 == 0 then 0 else 1)
          if pick == 0 then
            let dom ← self (request.1 - 1, request.2)
            let cod ← self (request.1 - 1, Env.evar request.2 dom)
            return Typ.arr dom cod
          else
            let index ← choose (countTVar request.2 - 1)
            let cod ← self (request.1 - 1, Env.evar request.2 (Typ.tvar (Int.ofNat index)))
            return Typ.arr (Typ.tvar (Int.ofNat index)) cod

/-- `genExactTerm0`: an introduction for a function or quantifier type, or a variable of the type. -/
def exactTerm0 [HostArrow G LeanFn] [HostSizedRecursion G] : G (Env × Typ) (Option Term) :=
  host_generator[G] rec self goal with (goal.2.depth + 1, noTerm) => do
    let intro := goal.2.isArr || goal.2.isAll
    let vars := boundVars goal.1 goal.2
    if !intro && vars.isEmpty then
      host_call(noTerm, goal)
    else
      let tag ← choose (if intro && !vars.isEmpty then 1 else 0)
      if !intro || tag == 1 then
        let index ← choose (vars.length - 1)
        return some (Term.var (vars.getD index 0))
      else
        if goal.2.isArr then
          let body ← self (Env.evar goal.1 goal.2.left, goal.2.right)
          return body.map (Term.abs goal.2.left)
        else
          let body ← self (Env.ebound goal.1 goal.2.left, goal.2.right)
          return body.map (Term.tabs goal.2.left)

def both : Option Term → Option Term → Option Term
  | some a, some b => some (.app a b)
  | _, _ => none

def exactTerm0Of [HostArrow G LeanFn] [HostSizedRecursion G] : G (Nat × Env × Typ) (Option Term) :=
  HostArrow.seq (HostArrow.arr Prod.snd) exactTerm0

/-- `genExactTerm`: the depth-0 term, an introduction, an application, a type application, or
the replacement (a type application at `Top`). -/
def exactTerm [HostArrow G LeanFn] [HostSizedRecursion G] : G (Nat × Env × Typ) (Option Term) :=
  host_generator[G] rec self goal with (goal.1 + 1, exactTerm0Of) => do
    if goal.1 == 0 then
      host_call(exactTerm0Of, goal)
    else
      let intro := goal.2.2.isArr || goal.2.2.isAll
      let tag ← choose (if intro then 4 else 3)
      if tag == 0 then
        host_call(exactTerm0Of, goal)
      else
        if tag == 1 then
          let argument ← host_call(exactTyp, (goal.1 - 1, goal.2.1))
          let pair ← host_both(self (goal.1 - 1, goal.2.1, Typ.arr argument goal.2.2),
            self (goal.1 - 1, goal.2.1, argument))
          return both pair.1 pair.2
        else
          if tag == 2 then
            let argument ← host_call(exactTyp, (goal.1 - 1, goal.2.1))
            let fn ← self (goal.1 - 1, goal.2.1, Typ.all argument (tshift correct 0 goal.2.2))
            return fn.map (Term.tapp · argument)
          else
            if tag == 3 then
              let fn ← self (goal.1 - 1, goal.2.1, Typ.all Typ.top (tshift correct 0 goal.2.2))
              return fn.map (Term.tapp · Typ.top)
            else
              if goal.2.2.isArr then
                let body ← host_call(exactTerm0, (Env.evar goal.2.1 goal.2.2.left, goal.2.2.right))
                return body.map (Term.abs goal.2.2.left)
              else
                let body ← host_call(exactTerm0, (Env.ebound goal.2.1 goal.2.2.left, goal.2.2.right))
                return body.map (Term.tabs goal.2.2.left)

/-- `exactTerm` with its introduction case recursing into itself rather than into `exactTerm0`.
`exactTerm` builds applications only outside every binder, so each redex it makes is closed and the
mutants that mishandle a free variable (in shifting, or past the substituted index) never fire. -/
def bindersTerm [HostArrow G LeanFn] [HostSizedRecursion G] : G (Nat × Env × Typ) (Option Term) :=
  host_generator[G] rec self goal with (goal.1 + 1, exactTerm0Of) => do
    if goal.1 == 0 then
      host_call(exactTerm0Of, goal)
    else
      let intro := goal.2.2.isArr || goal.2.2.isAll
      let tag ← choose (if intro then 4 else 3)
      if tag == 0 then
        host_call(exactTerm0Of, goal)
      else
        if tag == 1 then
          let argument ← host_call(exactTyp, (goal.1 - 1, goal.2.1))
          let pair ← host_both(self (goal.1 - 1, goal.2.1, Typ.arr argument goal.2.2),
            self (goal.1 - 1, goal.2.1, argument))
          return both pair.1 pair.2
        else
          if tag == 2 then
            let argument ← host_call(exactTyp, (goal.1 - 1, goal.2.1))
            let fn ← self (goal.1 - 1, goal.2.1, Typ.all argument (tshift correct 0 goal.2.2))
            return fn.map (Term.tapp · argument)
          else
            if tag == 3 then
              let fn ← self (goal.1 - 1, goal.2.1, Typ.all Typ.top (tshift correct 0 goal.2.2))
              return fn.map (Term.tapp · Typ.top)
            else
              if goal.2.2.isArr then
                let body ← self (goal.1 - 1, Env.evar goal.2.1 goal.2.2.left, goal.2.2.right)
                return body.map (Term.abs goal.2.2.left)
              else
                let body ← self (goal.1 - 1, Env.ebound goal.2.1 goal.2.2.left, goal.2.2.right)
                return body.map (Term.tabs goal.2.2.left)

inductive Family where
  | naive | bespoke | binders
  deriving BEq, Repr, Inhabited

def Family.name : Family → String
  | .naive => "naive" | .bespoke => "bespoke" | .binders => "binders"

def term [HostArrow G LeanFn] [HostSizedRecursion G] : G Family (Option Term) :=
  host_generator[G] fun family => do
    if family == .naive then
      let t ← host_call(naiveTerm, 5)
      return some t
    else
      let type ← host_call(exactTyp, (5, Env.empty))
      if family == .bespoke then
        host_call(exactTerm, (5, Env.empty, type))
      else
        host_call(bindersTerm, (5, Env.empty, type))

end Basalt.Examples.Etna.FSub

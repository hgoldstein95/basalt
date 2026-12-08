import Basalt.Structured.Objects

namespace Basalt.Structured

/-- Contextual STLC elimination: handlers receive the unchanged ambient input. -/
def caseSTLC {A R : Type} (literal : A × Bool → R) (varCase : A × Nat → R)
    (abs : A × (STLC.Ty × STLC.Term) → R) (app : A × (STLC.Term × STLC.Term) → R)
    (input : A × STLC.Term) : R :=
  match _h : input.2 with
  | .Bool b => literal (input.1, b)
  | .Var n => varCase (input.1, n)
  | .Abs t body => abs (input.1, (t, body))
  | .App f x => app (input.1, (f, x))

/-- A structural fold; recursive calls are supplied by datatype structure, not a fixed point. -/
def foldSTLC {A R : Type} (literal : A × Bool → R) (varCase : A × Nat → R)
    (abs : A × (STLC.Ty × R) → R) (app : A × (R × R) → R)
    (input : A × STLC.Term) : R :=
  match _h : input.2 with
  | .Bool b => literal (input.1, b)
  | .Var n => varCase (input.1, n)
  | .Abs t body => abs (input.1, (t, foldSTLC literal varCase abs app (input.1, body)))
  | .App f x => app (input.1, (foldSTLC literal varCase abs app (input.1, f),
      foldSTLC literal varCase abs app (input.1, x)))

termination_by sizeOf input.2
decreasing_by all_goals simp_all; omega

def caseContext {A R : Type} (empty : A × Unit → R)
    (cons : A × (STLC.Ty × STLC.Ctx) → R) (input : A × STLC.Ctx) : R :=
  match input.2 with
  | [] => empty (input.1, ())
  | t :: g => cons (input.1, (t, g))

def foldContextCore {A R : Type} (empty : A × Unit → R)
    (cons : A × (STLC.Ty × R) → R) (ambient : A) : STLC.Ctx → R
  | [] => empty (ambient, ())
  | t :: g => cons (ambient, (t, foldContextCore empty cons ambient g))

def foldContext {A R : Type} (empty : A × Unit → R)
    (cons : A × (STLC.Ty × R) → R) (input : A × STLC.Ctx) : R :=
  foldContextCore empty cons input.1 input.2

def caseOptionType {A R : Type} (empty : A × Unit → R)
    (some : A × STLC.Ty → R) (input : A × Option STLC.Ty) : R :=
  match input.2 with
  | none => empty (input.1, ())
  | .some t => some (input.1, t)

end Basalt.Structured

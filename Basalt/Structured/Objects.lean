import BasaltExamples.STLC.TypeCheck

namespace Basalt.Structured

inductive Ty where
  | unit | nat | bool | tree | stlcTy | stlcTerm | stlcCtx
  | optionTy
  | arr : Ty → Ty → Ty
  | prod : Ty → Ty → Ty
  deriving DecidableEq, BEq, Repr

inductive Tree where
  | leaf
  | node : Nat → Tree → Tree → Tree
  deriving BEq, Repr

abbrev Ty.denote : Ty → Type
  | .unit => Unit
  | .nat => Nat
  | .bool => Bool
  | .tree => Tree
  | .stlcTy => STLC.Ty
  | .stlcTerm => STLC.Term
  | .stlcCtx => STLC.Ctx
  | .optionTy => Option STLC.Ty
  | .arr a b => a.denote → b.denote
  | .prod a b => a.denote × b.denote


end Basalt.Structured

namespace STLC

def isArrow : Ty → Bool
  | .Bool => false
  | .Fun _ _ => true

def domain : Ty → Ty
  | .Bool => .Bool
  | .Fun a _ => a

def codomain : Ty → Ty
  | .Bool => .Bool
  | .Fun _ b => b

def equalType (a b : Ty) : Bool := a == b

def hasType (context : Ctx) (term : Term) (target : Ty) : Bool :=
  typeCheck context term == some target

def emptyCtx : Ctx := []
def extend (ctx : Ctx) (ty : Ty) : Ctx := ty :: ctx

def variableIndices (ctx : Ctx) (ty : Ty) : List Nat :=
  ctx.zipIdx.filterMap fun (candidate, index) => if candidate == ty then some index else none

def varsCount (ctx : Ctx) (ty : Ty) : Nat := (variableIndices ctx ty).length

/-- Total runtime primitive. The generator guards the index with `varsCount` before using it. -/
def varAt (ctx : Ctx) (ty : Ty) (index : Nat) : Term :=
  match (variableIndices ctx ty)[index]? with
  | some index => .Var index
  | none => .Bool false

end STLC

namespace Basalt.Structured

/-- Explicit domain primitives, retained in syntax rather than lifted as opaque functions. -/
inductive Primitive : Ty → Ty → Type where
  | noType : Primitive a .optionTy
  | someType : Primitive .stlcTy .optionTy
  | typeEq : Primitive (.prod .stlcTy .stlcTy) .bool
  | base : Primitive a .stlcTy
  | arrow : Primitive (.prod .stlcTy .stlcTy) .stlcTy
  | isArrow : Primitive .stlcTy .bool
  | domain : Primitive .stlcTy .stlcTy
  | codomain : Primitive .stlcTy .stlcTy
  | emptyCtx : Primitive a .stlcCtx
  | extend : Primitive (.prod .stlcCtx .stlcTy) .stlcCtx
  | varsCount : Primitive (.prod .stlcCtx .stlcTy) .nat
  | varAt : Primitive (.prod .stlcCtx (.prod .stlcTy .nat)) .stlcTerm
  | literal : Primitive .bool .stlcTerm
  | abs : Primitive (.prod .stlcTy .stlcTerm) .stlcTerm
  | app : Primitive (.prod .stlcTerm .stlcTerm) .stlcTerm

def Primitive.eval : Primitive a b → a.denote → b.denote
  | .noType => fun _ => none
  | .someType => some
  | .typeEq => fun (a, b) => a == b
  | .base => fun _ => .Bool
  | .arrow => fun (a, b) => .Fun a b
  | .isArrow => STLC.isArrow
  | .domain => STLC.domain
  | .codomain => STLC.codomain
  | .emptyCtx => fun _ => []
  | .extend => fun (ctx, ty) => STLC.extend ctx ty
  | .varsCount => fun (ctx, ty) => STLC.varsCount ctx ty
  | .varAt => fun (ctx, ty, index) => STLC.varAt ctx ty index
  | .literal => STLC.Term.Bool
  | .abs => fun (ty, body) => .Abs ty body
  | .app => fun (f, x) => .App f x

end Basalt.Structured

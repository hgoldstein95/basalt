import Basalt.IO
import Basalt.Structured.Folds

/-! A first-order experiment in interpreting generator structure.
Pure arrows are distinct from effectful arrows. No arbitrary Lean-function lifting is provided.
The object language is deliberately small; it is independent of the representation of its values.
-/

namespace Basalt.Structured

/-- Operations only: categorical and interpretation laws are a separate future interface.
`pair` combines pure arrows; sequencing two effects requires `seq` explicitly. -/
class ArrowLanguage (P G : Ty → Ty → Type) where
  primitive : Primitive a b → P a b
  bool : Bool → P a .bool
  boolNot : P .bool .bool
  boolAnd : P (.prod .bool .bool) .bool
  boolOr : P (.prod .bool .bool) .bool
  natLE : P (.prod .nat .nat) .bool
  pureIf : P a .bool → P a r → P a r → P a r
  caseTerm : P (.prod a .bool) r → P (.prod a .nat) r →
    P (.prod a (.prod .stlcTy .stlcTerm)) r → P (.prod a (.prod .stlcTerm .stlcTerm)) r →
    P (.prod a .stlcTerm) r
  foldTerm : P (.prod a .bool) r → P (.prod a .nat) r →
    P (.prod a (.prod .stlcTy r)) r → P (.prod a (.prod r r)) r → P (.prod a .stlcTerm) r

  curry : P (.prod a b) c → P a (.arr b c)
  applyFn : P (.prod (.arr a b) a) b
  caseCtx : P (.prod a .unit) r → P (.prod a (.prod .stlcTy .stlcCtx)) r → P (.prod a .stlcCtx) r
  foldCtx : P (.prod a .unit) r → P (.prod a (.prod .stlcTy r)) r → P (.prod a .stlcCtx) r
  caseOption : P (.prod a .unit) r → P (.prod a .stlcTy) r → P (.prod a .optionTy) r

  id : P a a
  comp : P a b → P b c → P a c
  fst : P (.prod a b) a
  snd : P (.prod a b) b
  pair : P a b → P a c → P a (.prod b c)
  nat : Nat → P a .nat
  add : P (.prod .nat .nat) .nat
  sub : P (.prod .nat .nat) .nat
  eq : P (.prod .nat .nat) .bool
  leaf : P a .tree
  node : P (.prod .nat (.prod .tree .tree)) .tree
  pure : P a b → G a b
  seq : G a b → G b c → G a c
  /-- Run both computations on the same input, in left-to-right order. -/
  both : G a b → G a c → G a (.prod b c)
  branch : P a .bool → G a b → G a b → G a b
  /-- Uniform choice in the inclusive range `[0, input]`. -/
  choose : G .nat .nat
  /-- Keep this execution only when the input is true; do not resample or normalize. -/
  observe : G .bool .unit
/-- The original recursion interface for backends that accept unrestricted builders. -/
class Language (P G : Ty → Ty → Type) extends ArrowLanguage P G where
  /-- Bind a recursive arrow. Each interpreter supplies its recursion semantics. -/
  fix : (G a b → G a b) → G a b

namespace Language

export ArrowLanguage (primitive bool boolNot boolAnd boolOr natLE pureIf caseTerm foldTerm
  curry applyFn caseCtx foldCtx caseOption id comp fst snd pair nat add sub eq leaf node
  pure seq both branch choose observe)

end Language

/-- Simultaneous recursion over a finite family, whose arrows may have different types. -/
class MutualRecursion (G : Ty → Ty → Type) where
  fixMany {n : Nat} {a b : Fin n → Ty} :
    (((i : Fin n) → G (a i) (b i)) → (i : Fin n) → G (a i) (b i)) →
    (i : Fin n) → G (a i) (b i)

open Language

/-- Size zero produces a leaf; otherwise sample one label and generate two smaller trees.
All arithmetic, construction, branching, and recursive calls go through the language. -/
def treeGen [Language P G] : G .nat .tree :=
  Language.fix (P := P) (G := G) fun self =>
    Language.branch (P := P) (G := G)
      (Language.comp (P := P) (G := G)
        (Language.pair (P := P) (G := G) (Language.id (P := P) (G := G)) (Language.nat (P := P) (G := G) 0))
        (Language.eq (P := P) (G := G)))
      (Language.pure (P := P) (G := G) (Language.leaf (P := P) (G := G)))
      (Language.seq (P := P) (G := G)
        (Language.both (P := P) (G := G) (Language.choose (P := P) (G := G))
          (Language.seq (P := P) (G := G)
            (Language.pure (P := P) (G := G) (Language.comp (P := P) (G := G)
              (Language.pair (P := P) (G := G) (Language.id (P := P) (G := G)) (Language.nat (P := P) (G := G) 1))
              (Language.sub (P := P) (G := G))))
            (Language.both (P := P) (G := G) self self)))
        (Language.pure (P := P) (G := G) (Language.node (P := P) (G := G))))

abbrev Function (a b : Ty) := a.denote → b.denote
/-- Fuel bounds recursive depth, not random draws or the number of generated nodes. -/
abbrev Run (a b : Ty) := Nat → a.denote → IO b.denote

def runFix (body : Run a b → Run a b) : Run a b
  | 0, _ => throw (IO.userError "structured generator: recursion fuel exhausted")
  | n + 1, x => body (fun _ y => runFix body n y) n x

def runFixMany {n : Nat} {a b : Fin n → Ty}
    (body : ((i : Fin n) → Run (a i) (b i)) → (i : Fin n) → Run (a i) (b i))
    (i : Fin n) : Run (a i) (b i)
  | 0, _ => throw (IO.userError "structured generator: recursion fuel exhausted")
  | fuel + 1, x => body (fun j _ y => runFixMany body j fuel y) i fuel x

instance : MutualRecursion Run := ⟨runFixMany⟩

instance : Language Function Run where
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
  pure f := fun _ x => return f x
  seq f g := fun fuel x => do g fuel (← f fuel x)
  both f g := fun fuel x => do return (← f fuel x, ← g fuel x)
  branch p t e := fun fuel x => if p x then t fuel x else e fuel x
  choose := fun _ hi => do
    return (← RandomChoice.choose (m := IO) 0 hi (Nat.zero_le hi)).down.val
  observe := fun _ accepted =>
    if accepted then pure () else throw (IO.userError "structured generator: observation rejected")
  fix := runFix

/-- Intrinsically typed pure syntax: effects cannot occur inside pure pairing. -/
inductive Pure : Ty → Ty → Type where
  | curry : Pure (.prod a b) c → Pure a (.arr b c)
  | applyFn : Pure (.prod (.arr a b) a) b
  | caseCtx : Pure (.prod a .unit) r → Pure (.prod a (.prod .stlcTy .stlcCtx)) r → Pure (.prod a .stlcCtx) r
  | foldCtx : Pure (.prod a .unit) r → Pure (.prod a (.prod .stlcTy r)) r → Pure (.prod a .stlcCtx) r
  | caseOption : Pure (.prod a .unit) r → Pure (.prod a .stlcTy) r → Pure (.prod a .optionTy) r

  | bool : Bool → Pure a .bool
  | boolNot : Pure .bool .bool
  | boolAnd : Pure (.prod .bool .bool) .bool
  | boolOr : Pure (.prod .bool .bool) .bool
  | natLE : Pure (.prod .nat .nat) .bool
  | pureIf : Pure a .bool → Pure a r → Pure a r → Pure a r
  | caseTerm : Pure (.prod a .bool) r → Pure (.prod a .nat) r →
      Pure (.prod a (.prod .stlcTy .stlcTerm)) r → Pure (.prod a (.prod .stlcTerm .stlcTerm)) r →
      Pure (.prod a .stlcTerm) r
  | foldTerm : Pure (.prod a .bool) r → Pure (.prod a .nat) r →
      Pure (.prod a (.prod .stlcTy r)) r → Pure (.prod a (.prod r r)) r → Pure (.prod a .stlcTerm) r

  | primitive : Primitive a b → Pure a b
  | id : Pure a a
  | comp : Pure a b → Pure b c → Pure a c
  | fst : Pure (.prod a b) a
  | snd : Pure (.prod a b) b
  | pair : Pure a b → Pure a c → Pure a (.prod b c)
  | nat : Nat → Pure a .nat
  | add : Pure (.prod .nat .nat) .nat
  | sub : Pure (.prod .nat .nat) .nat
  | eq : Pure (.prod .nat .nat) .bool
  | leaf : Pure a .tree
  | node : Pure (.prod .nat (.prod .tree .tree)) .tree

/-- Arrow types are enforced by constructors. Reference scope is checked during compilation. -/
inductive Term : Ty → Ty → Type where
  | pure : Pure a b → Term a b
  | seq : Term a b → Term b c → Term a c
  | both : Term a b → Term a c → Term a (.prod b c)
  | branch : Pure a .bool → Term a b → Term a b → Term a b
  | choose : Term .nat .nat
  | observe : Term .bool .unit
  | ref : Nat → Term a b
  | mu : Nat → Term a b → Term a b
  | group {n : Nat} (a b : Fin n → Ty) (names : Fin n → Nat)
      (bodies : (i : Fin n) → Term (a i) (b i)) (entry : Fin n) : Term (a entry) (b entry)


/-- Depth supplies fresh names while building recursive syntax. -/
structure Code (a b : Ty) where
  build : Nat → Term a b

instance : Language Pure Code where
  curry := .curry
  applyFn := .applyFn
  caseCtx := .caseCtx
  foldCtx := .foldCtx
  caseOption := .caseOption

  bool := .bool
  boolNot := .boolNot
  boolAnd := .boolAnd
  boolOr := .boolOr
  natLE := .natLE
  pureIf := .pureIf
  caseTerm := .caseTerm
  foldTerm := .foldTerm

  primitive := .primitive
  id := .id
  comp := .comp
  fst := .fst
  snd := .snd
  pair := .pair
  nat := .nat
  add := .add
  sub := .sub
  eq := .eq
  leaf := .leaf
  node := .node
  pure p := ⟨fun _ => .pure p⟩
  seq f g := ⟨fun n => .seq (f.build n) (g.build n)⟩
  both f g := ⟨fun n => .both (f.build n) (g.build n)⟩
  branch p t e := ⟨fun n => .branch p (t.build n) (e.build n)⟩
  choose := ⟨fun _ => .choose⟩
  observe := ⟨fun _ => .observe⟩
  fix body := ⟨fun n => .mu n ((body ⟨fun _ => .ref n⟩).build (n + 1))⟩

instance : MutualRecursion Code where
  fixMany {n} {a} {b} body := fun entry => ⟨fun depth =>
    let refs : (i : Fin n) → Code (a i) (b i) :=
      fun i => ⟨fun _ => .ref (depth + i.val)⟩
    .group a b (fun i => depth + i.val)
      (fun i => (body refs i).build (depth + n)) entry⟩

def treeCode : Term .nat .tree := (treeGen (P := Pure) (G := Code)).build 0

/-- Fold pure syntax through the same operations used to author a generator. -/
def Pure.fold [Language P G] : Pure a b → P a b
  | .curry body => Language.curry (P := P) (G := G) (body.fold (P := P) (G := G))
  | .applyFn => Language.applyFn (P := P) (G := G)
  | .caseCtx empty cons => Language.caseCtx (P := P) (G := G)
      (empty.fold (P := P) (G := G)) (cons.fold (P := P) (G := G))
  | .foldCtx empty cons => Language.foldCtx (P := P) (G := G)
      (empty.fold (P := P) (G := G)) (cons.fold (P := P) (G := G))
  | .caseOption empty present => Language.caseOption (P := P) (G := G)
      (empty.fold (P := P) (G := G)) (present.fold (P := P) (G := G))

  | .bool b => Language.bool (P := P) (G := G) b
  | .boolNot => Language.boolNot (P := P) (G := G)
  | .boolAnd => Language.boolAnd (P := P) (G := G)
  | .boolOr => Language.boolOr (P := P) (G := G)
  | .natLE => Language.natLE (P := P) (G := G)
  | .pureIf p t e => Language.pureIf (P := P) (G := G)
      (p.fold (P := P) (G := G)) (t.fold (P := P) (G := G)) (e.fold (P := P) (G := G))
  | .caseTerm l v f x => Language.caseTerm (P := P) (G := G)
      (l.fold (P := P) (G := G)) (v.fold (P := P) (G := G))
      (f.fold (P := P) (G := G)) (x.fold (P := P) (G := G))
  | .foldTerm l v f x => Language.foldTerm (P := P) (G := G)
      (l.fold (P := P) (G := G)) (v.fold (P := P) (G := G))
      (f.fold (P := P) (G := G)) (x.fold (P := P) (G := G))

  | .primitive op => Language.primitive (P := P) (G := G) op
  | .id => Language.id (P := P) (G := G)
  | .comp f g => Language.comp (P := P) (G := G) (f.fold (P := P) (G := G)) (g.fold (P := P) (G := G))
  | .fst => Language.fst (P := P) (G := G)
  | .snd => Language.snd (P := P) (G := G)
  | .pair f g => Language.pair (P := P) (G := G) (f.fold (P := P) (G := G)) (g.fold (P := P) (G := G))
  | .nat n => Language.nat (P := P) (G := G) n
  | .add => Language.add (P := P) (G := G)
  | .sub => Language.sub (P := P) (G := G)
  | .eq => Language.eq (P := P) (G := G)
  | .leaf => Language.leaf (P := P) (G := G)
  | .node => Language.node (P := P) (G := G)

/-- A typed interpretation of recursive arrow variables. -/
abbrev Environment (G : Ty → Ty → Type) := (a b : Ty) → Nat → G a b

private def extend (env : Environment G) (binder : Nat) (value : G a b) : Environment G :=
  fun c d name =>
    if name == binder then
      if ha : c = a then
        if hb : d = b then ha ▸ hb ▸ value else env c d name
      else env c d name
    else env c d name

/-- Interpret captured syntax into any language backend. Closed programs must be scope-checked
before using this fold; the initial environment defines the treatment of free references. -/
def Term.fold [Language P G] [MutualRecursion G] (term : Term a b) (env : Environment G) : G a b :=
  match term with
  | .pure p => Language.pure (p.fold (P := P) (G := G))
  | .seq f g => Language.seq (P := P) (f.fold (P := P) env) (g.fold (P := P) env)
  | .both f g => Language.both (P := P) (f.fold (P := P) env) (g.fold (P := P) env)
  | .branch p t e => Language.branch (p.fold (P := P) (G := G))
      (t.fold (P := P) env) (e.fold (P := P) env)
  | .choose => Language.choose (P := P)
  | .observe => Language.observe (P := P)
  | .ref name => env _ _ name
  | .mu binder body => Language.fix (P := P) fun self =>
      body.fold (P := P) (extend env binder self)
  | .group a b names bodies entry =>
    MutualRecursion.fixMany (G := G) (a := a) (b := b) (fun self =>
      let groupEnv := (List.ofFn (fun i => i)).foldl
        (fun current i => extend current (names i) (self i)) env
      fun i => (bodies i).fold (P := P) groupEnv) entry


end Basalt.Structured

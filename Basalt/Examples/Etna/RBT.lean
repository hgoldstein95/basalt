import Basalt.Examples.Etna.BST

/-! Etna's red-black tree workload (`alpaylan/etna-haskell-rbt`): Okasaki insertion and Kahrs
deletion with their 15 mutants, the ten properties, the 58 tasks with their witnesses, and three
generator families as host generators. -/

namespace Basalt.Examples.Etna.RBT
open Basalt.Structured
open Basalt.Examples.Etna.BST (Sexp Kind Family implies deleteKey insertSorted range pairs familyScalar)

inductive Color where
  | R | B
  deriving BEq, Repr, Inhabited, Hashable

inductive Tree where
  | E
  | T (c : Color) (l : Tree) (k v : Int) (r : Tree)
  deriving BEq, Repr, Inhabited, Hashable

/-- The implementation's variants: `base` is correct, the rest are Etna's mutants. -/
inductive Mutant where
  | base | delete4 | insert1 | insert2 | insert3 | delete5 | miscolorInsert | miscolorDelete
  | miscolorBalLeft | miscolorBalRight | miscolorJoin1 | miscolorJoin2 | noBalanceInsert1
  | noBalanceInsert2 | swapBC | swapCD
  deriving BEq, Repr, Inhabited

def Mutant.ofName : String → Option Mutant
  | "delete_4" => some .delete4 | "insert_1" => some .insert1 | "insert_2" => some .insert2
  | "insert_3" => some .insert3 | "delete_5" => some .delete5
  | "miscolor_insert" => some .miscolorInsert | "miscolor_delete" => some .miscolorDelete
  | "miscolor_balLeft" => some .miscolorBalLeft | "miscolor_balRight" => some .miscolorBalRight
  | "miscolor_join_1" => some .miscolorJoin1 | "miscolor_join_2" => some .miscolorJoin2
  | "no_balance_insert_1" => some .noBalanceInsert1 | "no_balance_insert_2" => some .noBalanceInsert2
  | "swap_bc" => some .swapBC | "swap_cd" => some .swapCD
  | _ => none

open Tree Color

def balance (m : Mutant) : Color → Tree → Int → Int → Tree → Tree
  | B, T R (T R a x vx b) y vy c, z, vz, d =>
    if m == .swapCD then T R (T B a x vx b) y vy (T B d z vz c)
    else T R (T B a x vx b) y vy (T B c z vz d)
  | B, T R a x vx (T R b y vy c), z, vz, d => T R (T B a x vx b) y vy (T B c z vz d)
  | B, a, x, vx, T R (T R b y vy c) z vz d =>
    if m == .swapBC then T R (T B a x vx c) y vy (T B b z vz d)
    else T R (T B a x vx b) y vy (T B c z vz d)
  | B, a, x, vx, T R b y vy (T R c z vz d) => T R (T B a x vx b) y vy (T B c z vz d)
  | rb, a, x, vx, b => T rb a x vx b

def blacken : Tree → Tree
  | E => E
  | T _ a x vx b => T B a x vx b

def redden : Tree → Option Tree
  | T B a x vx b => some (T R a x vx b)
  | _ => none

def ins (m : Mutant) (x vx : Int) : Tree → Tree
  | E => if m == .miscolorInsert then T B E x vx E else T R E x vx E
  | T rb a y vy b =>
    match m with
    | .insert1 => T R E x vx E
    | .insert2 => if x < y then balance m rb (ins m x vx a) y vy b else T rb a y vx b
    | .insert3 =>
      if x < y then balance m rb (ins m x vx a) y vy b
      else if x > y then balance m rb a y vy (ins m x vx b) else T rb a y vy b
    | .noBalanceInsert1 =>
      if x < y then T rb (ins m x vx a) y vy b
      else if x > y then balance m rb a y vy (ins m x vx b) else T rb a y vx b
    | .noBalanceInsert2 =>
      if x < y then balance m rb (ins m x vx a) y vy b
      else if x > y then T rb a y vy (ins m x vx b) else T rb a y vx b
    | _ =>
      if x < y then balance m rb (ins m x vx a) y vy b
      else if x > y then balance m rb a y vy (ins m x vx b) else T rb a y vx b

def insert (m : Mutant) (x vx : Int) (t : Tree) : Tree := blacken (ins m x vx t)

def balLeft (m : Mutant) : Tree → Int → Int → Tree → Option Tree
  | T R a x vx b, y, vy, c => some (T R (T B a x vx b) y vy c)
  | bl, x, vx, T B a y vy b => some (balance m B bl x vx (T R a y vy b))
  | bl, x, vx, T R (T B a y vy b) z vz c =>
    if m == .miscolorBalLeft then some (T R (T B bl x vx a) y vy (balance m B b z vz c))
    else do return T R (T B bl x vx a) y vy (balance m B b z vz (← redden c))
  | _, _, _, _ => none

def balRight (m : Mutant) : Tree → Int → Int → Tree → Option Tree
  | a, x, vx, T R b y vy c => some (T R a x vx (T B b y vy c))
  | T B a x vx b, y, vy, bl => some (balance m B (T R a x vx b) y vy bl)
  | T R a x vx (T B b y vy c), z, vz, bl =>
    if m == .miscolorBalRight then some (T R (balance m B a x vx b) y vy (T B c z vz bl))
    else do return T R (balance m B (← redden a) x vx b) y vy (T B c z vz bl)
  | _, _, _, _ => none

partial def join (m : Mutant) : Tree → Tree → Option Tree
  | E, a => some a
  | a, E => some a
  | T R a x vx b, T R c y vy d => do
    match ← join m b c with
    | T R b' z vz c' =>
      if m == .miscolorJoin1 then return T R (T B a x vx b') z vz (T B c' y vy d)
      else return T R (T R a x vx b') z vz (T R c' y vy d)
    | bc => return T R a x vx (T R bc y vy d)
  | T B a x vx b, T B c y vy d => do
    match ← join m b c with
    | T R b' z vz c' =>
      if m == .miscolorJoin2 then return T R (T R a x vx b') z vz (T R c' y vy d)
      else return T R (T B a x vx b') z vz (T B c' y vy d)
    | bc => balLeft m a x vx (T B bc y vy d)
  | a, T R b x vx c => do return T R (← join m a b) x vx c
  | T R a x vx b, c => do return T R a x vx (← join m b c)

def isBlackNode : Tree → Bool
  | T B .. => true
  | _ => false

partial def del (m : Mutant) (x : Int) : Tree → Option Tree
  | E => some E
  | T _ a y vy b =>
    let left : Unit → Option Tree := fun _ => do
      let a' ← del m x a
      if isBlackNode a then balLeft m a' y vy b else return T R a' y vy b
    let right : Unit → Option Tree := fun _ => do
      let b' ← del m x b
      if isBlackNode b then balRight m a y vy b' else return T R a y vy b'
    match m with
    | .delete4 => if x < y then del m x a else if x > y then del m x b else join m a b
    | .delete5 => if x > y then left () else if x < y then right () else join m a b
    | _ => if x < y then left () else if x > y then right () else join m a b

def delete (m : Mutant) (x : Int) (t : Tree) : Option Tree :=
  if m == .miscolorDelete then del m x t else (del m x t).map blacken

/-! ## Specification -/

def toList : Tree → List (Int × Int)
  | E => []
  | T _ l k v r => toList l ++ [(k, v)] ++ toList r

def every (p : Int → Bool) : Tree → Bool
  | E => true
  | T _ a x _ b => p x && every p a && every p b

def isBST : Tree → Bool
  | E => true
  | T _ a x _ b => every (· < x) a && every (· > x) b && isBST a && isBST b

def blackRoot : Tree → Bool
  | T R .. => false
  | _ => true

def noRedRed : Tree → Bool
  | E => true
  | T B a _ _ b => noRedRed a && noRedRed b
  | T R a _ _ b => blackRoot a && blackRoot b && noRedRed a && noRedRed b

def blackHeight : Tree → Bool × Nat
  | E => (true, 1)
  | T rb a _ _ b =>
    let (okA, hA) := blackHeight a
    let (okB, hB) := blackHeight b
    (okA && okB && hA == hB, hA + if rb == B then 1 else 0)

def isRBT (t : Tree) : Bool := isBST t && (blackHeight t).1 && noRedRed t && blackRoot t

def find (x : Int) : Tree → Option Int
  | E => none
  | T _ l y vy r => if x < y then find x l else if x > y then find x r else some vy

/-- Equal as lists, and both deletions defined. -/
def sameList : Option Tree → Option Tree → Bool
  | some a, some b => toList a == toList b
  | _, _ => false

/-- A property's arguments, each kind in the order the property takes them. -/
structure Args where
  trees : List Tree := []
  keys : List Int := []
  vals : List Int := []
  deriving Repr, Inhabited, Hashable

def Args.tree (a : Args) (i : Nat) : Tree := a.trees.getD i E
def Args.key (a : Args) (i : Nat) : Int := a.keys.getD i 0
def Args.val (a : Args) (i : Nat) : Int := a.vals.getD i 0

def Args.consTree (t : Tree) (a : Args) : Args := { a with trees := t :: a.trees }
def Args.consKey (k : Int) (a : Args) : Args := { a with keys := k :: a.keys }
def Args.consVal (v : Int) (a : Args) : Args := { a with vals := v :: a.vals }

structure Property where
  name : String
  signature : List Kind
  holds : Mutant → Args → Option Bool

open Basalt.Examples.Etna.BST.Kind in
def properties : List Property :=
  [⟨"InsertValid", [tree, key, val], fun m a =>
      implies (isRBT (a.tree 0)) (isRBT (insert m (a.key 0) (a.val 0) (a.tree 0)))⟩,
   ⟨"DeleteValid", [tree, key], fun m a =>
      implies (isRBT (a.tree 0)) (((delete m (a.key 0) (a.tree 0)).map isRBT).getD false)⟩,
   ⟨"InsertPost", [tree, key, key, val], fun m a =>
      let (t, k, k', v) := (a.tree 0, a.key 0, a.key 1, a.val 0)
      implies (isRBT t) (find k' (insert m k v t) == if k == k' then some v else find k' t)⟩,
   ⟨"DeletePost", [tree, key, key], fun m a =>
      let (t, k, k') := (a.tree 0, a.key 0, a.key 1)
      implies (isRBT t)
        ((delete m k t).map (find k') == some (if k == k' then none else find k' t))⟩,
   ⟨"InsertModel", [tree, key, val], fun m a =>
      let (t, k, v) := (a.tree 0, a.key 0, a.val 0)
      implies (isRBT t) (toList (insert m k v t) == insertSorted (k, v) (deleteKey k (toList t)))⟩,
   ⟨"DeleteModel", [tree, key], fun m a =>
      let (t, k) := (a.tree 0, a.key 0)
      implies (isRBT t) ((delete m k t).map toList == some (deleteKey k (toList t)))⟩,
   ⟨"InsertInsert", [tree, key, key, val, val], fun m a =>
      let (t, k, k', v, v') := (a.tree 0, a.key 0, a.key 1, a.val 0, a.val 1)
      implies (isRBT t)
        (toList (insert m k v (insert m k' v' t)) ==
          toList (if k == k' then insert m k v t else insert m k' v' (insert m k v t)))⟩,
   ⟨"InsertDelete", [tree, key, key, val], fun m a =>
      let (t, k, k', v) := (a.tree 0, a.key 0, a.key 1, a.val 0)
      implies (isRBT t) <| match delete m k' t, delete m k' (insert m k v t) with
        | some t', some t'' => toList (insert m k v t') == toList (if k == k' then insert m k v t else t'')
        | _, _ => false⟩,
   ⟨"DeleteInsert", [tree, key, key, val], fun m a =>
      let (t, k, k', v') := (a.tree 0, a.key 0, a.key 1, a.val 0)
      implies (isRBT t) <| match delete m k (insert m k' v' t), delete m k t with
        | some t', some t'' => toList t' == toList (if k == k' then t'' else insert m k' v' t'')
        | _, _ => false⟩,
   ⟨"DeleteDelete", [tree, key, key], fun m a =>
      let (t, k, k') := (a.tree 0, a.key 0, a.key 1)
      implies (isRBT t) (sameList ((delete m k' t).bind (delete m k)) ((delete m k t).bind (delete m k')))⟩]

def property? (name : String) : Option Property := properties.find? (·.name == name)

/-! ## Tasks and witnesses, verbatim from the workload's `etna.toml`

`swap_bc` and `swap_cd` come with placeholder witnesses, which the workload marks as metadata. -/

structure Task where
  mutant : String
  property : String
  witness : String

def placeholders : List (String × String) :=
  [("InsertValid", "(E 0 0)"), ("InsertModel", "(E 0 0)"), ("InsertPost", "(E 0 0 0)"),
   ("DeleteValid", "(E 0)"), ("DeletePost", "(E 0 0)"), ("DeleteModel", "(E 0)"),
   ("DeleteDelete", "(E 0 0)"), ("DeleteInsert", "(E 0 0 0)"), ("InsertDelete", "(E 0 0 0)"),
   ("InsertInsert", "(E 0 0 0 0)")]

def tasks : List Task :=
  let group (mutant : String) (rows : List (String × String)) : List Task :=
    rows.map fun (p, w) => ⟨mutant, p, w⟩
  group "delete_4" [
    ("DeleteDelete", "((T B (T B E -1 0 E) 0 3 (T B E 3 0 E)) -1 0)"),
    ("DeleteModel", "((T B E 1 0 E) 0)"), ("DeletePost", "((T B E 0 0 E) 1 0)"),
    ("DeleteInsert", "(E 0 1 0)"), ("InsertDelete", "(E 0 0 0)")] ++
  group "insert_1" [
    ("InsertPost", "((T B E -1 1 E) 0 -1 0)"), ("InsertModel", "((T B E 1 0 E) 0 0)"),
    ("DeleteInsert", "((T B E 0 0 E) -3 -3 0)"), ("InsertInsert", "(E 0 1 0 0)")] ++
  group "insert_2" [
    ("InsertPost", "((T B E -1 1 E) 0 0 0)"), ("InsertModel", "((T B E 0 0 E) 1 0)"),
    ("InsertDelete", "(E 0 0 0)"), ("DeleteInsert", "((T B E -1 0 E) 0 0 1)"),
    ("InsertInsert", "(E 1 0 1 0)")] ++
  group "insert_3" [
    ("InsertPost", "((T B E 0 1 E) 0 0 0)"), ("InsertModel", "((T B E -1 1 E) -1 0)"),
    ("InsertDelete", "(E 0 0 0)"), ("InsertInsert", "(E 3 3 0 1)")] ++
  group "delete_5" [
    ("DeleteModel", "((T B (T B E -2 1 E) 0 0 (T B E 1 4 E)) 1)"),
    ("DeletePost", "((T B E 3 0 (T R E 4 0 E)) 4 4)"),
    ("DeleteDelete", "((T B E -4 6 (T R E 9 0 E)) 9 -4)"),
    ("DeleteInsert", "((T B E 0 0 E) 1 1 0)")] ++
  group "miscolor_insert" [
    ("InsertValid", "((T B E 0 0 E) 1 0)"), ("DeleteInsert", "((T B E 1 0 E) 0 0 0)")] ++
  group "miscolor_delete" [("DeleteValid", "((T B E 0 0 (T R E 1 1 E)) 2)")] ++
  group "miscolor_balLeft" [
    ("DeleteValid", "((T B (T B E -5 0 E) 0 0 (T R (T B E 2 2 E) 5 6 (T B E 6 1 E))) -5)"),
    ("DeleteDelete", "((T B (T B E -2 6 E) -1 0 (T R (T B E 0 0 E) 3 0 (T B E 5 8 E))) 5 -2)")] ++
  group "miscolor_balRight" [
    ("DeleteValid", "((T B (T R (T B E -8 0 E) -2 0 (T B E 0 0 E)) 6 0 (T B E 7 6 E)) 7)"),
    ("DeleteDelete", "((T B (T R (T B E -9 1 E) -8 0 (T B E 0 0 E)) 3 0 (T B E 6 5 E)) -9 6)")] ++
  group "miscolor_join_1" [
    ("DeleteValid", "((T B (T B (T R (T B E -12 2 E) -6 0 (T B E -3 0 E)) -2 0 (T R (T B (T R E 0 0 E) 3 0 E) 4 0 (T B E 5 4 E))) 6 3 (T B (T B E 8 8 E) 9 0 (T B E 10 0 E))) -2)")] ++
  group "miscolor_join_2" [
    ("DeleteValid", "((T B (T B E -5 0 (T R E -4 1 E)) -1 0 (T B (T R E 2 0 E) 4 0 E)) -1)"),
    ("DeleteDelete", "((T (B) (T (B) (E) 0 0 (E)) 1 0 (T (R) (T (B) (E) 2 0 (T (R) (E) 3 0 (E))) 4 0 (T (B) (E) 5 0 (E)))) 4 0)")] ++
  group "no_balance_insert_1" [
    ("InsertValid", "((T B (T R E 1 1 E) 2 2 E) 0 0)"),
    ("DeleteInsert", "((T B (T R (T B E -8 0 E) 0 0 (T B E 1 0 (T R E 4 2 E))) 5 3 (T B E 7 4 E)) 7 2 0)"),
    ("InsertDelete", "(E 0 0 0)")] ++
  group "no_balance_insert_2" [
    ("InsertValid", "((T B E -1 0 E) 0 0)"), ("DeleteInsert", "((T B E 0 0 E) 3 3 0)"),
    ("InsertDelete", "(E 0 0 0)")] ++
  group "swap_bc" placeholders ++ group "swap_cd" placeholders

/-! ## Reading a witness -/

partial def Sexp.color : Sexp → Option Color
  | .atom "R" | .list [.atom "R"] => some R
  | .atom "B" | .list [.atom "B"] => some B
  | _ => none

partial def Sexp.tree : Sexp → Option Tree
  | .atom "E" | .list [.atom "E"] => some E
  | .list [.atom "T", c, l, .atom k, .atom v, r] => do
    return T (← Sexp.color c) (← Sexp.tree l) (← k.toInt?) (← v.toInt?) (← Sexp.tree r)
  | _ => none

/-- A witness's arguments, read by the property's signature. -/
def Args.parse (signature : List Kind) (text : String) : Option Args := do
  let .list items ← Sexp.parse text | none
  if items.length != signature.length then none
  let mut args : Args := {}
  for (kind, item) in (signature.zip items).reverse do
    match kind, item with
    | .tree, _ => args := args.consTree (← Sexp.tree item)
    | .key, .atom n => args := args.consKey (← n.toInt?)
    | .val, .atom n => args := args.consVal (← n.toInt?)
    | _, _ => none
  return args

/-! ## Generators

`naive` is the Haskell `Quick` strategy: random coloured trees of depth 5, invalid ones discarded
by the precondition. `inserts` folds the correct `insert` over a random list of pairs, as BST's
does. `bespoke` builds a red-black tree directly: a black height of 1 or 2, then at each node a colour the
invariant allows and a key between its ancestors'; it is invalid only when keys run out. Keys and
values come from `BST.familyScalar`. -/

def emptyTree [HostArrow G LeanFn] : G α Tree := HostArrow.arr fun _ => Tree.E

def noArgs [HostArrow G LeanFn] : G (List Kind) Args := HostArrow.arr fun _ => {}

def naiveTree [HostArrow G LeanFn] [HostSizedRecursion G] : G Nat Tree :=
  host_generator[G] rec self depth with (depth + 1, emptyTree) => do
    if depth == 0 then
      host_call(emptyTree, depth)
    else
      let tag ← choose 3
      if tag == 0 then
        host_call(emptyTree, depth)
      else
        let red ← choose 1
        let key ← host_call(range, (-1000, 2000))
        let value ← host_call(range, (-1000, 2000))
        let pair ← host_both(self (depth - 1), self (depth - 1))
        return Tree.T (if red == 0 then Color.R else Color.B) pair.1 key value pair.2

def insertTree [HostArrow G LeanFn] [HostSizedRecursion G] : G Nat Tree :=
  host_generator[G] fun size => do
    let count ← choose size
    let kvs ← host_call(pairs, count)
    return kvs.foldr (fun kv t => insert .base kv.1 kv.2 t) Tree.E

/-- A red-black subtree of black height `request.1`, red-rooted only when `request.2.1`, with keys
strictly between `request.2.2.1` and `request.2.2.2`. -/
def bespokeTree [HostArrow G LeanFn] [HostSizedRecursion G] : G (Nat × Bool × Nat × Nat) Tree :=
  host_generator[G] rec self request with (2 * request.1 + 2, emptyTree) => do
    if request.2.2.2 < request.2.2.1 + 2 then
      host_call(emptyTree, request)
    else
      let red ← choose (if request.2.1 then 1 else 0)
      if request.1 == 0 && red == 0 then
        host_call(emptyTree, request)
      else
        let offset ← choose (request.2.2.2 - request.2.2.1 - 2)
        let value ← choose 40
        let key := request.2.2.1 + 1 + offset
        let height := if red == 1 then request.1 else request.1 - 1
        let lo := request.2.2.1
        let hi := request.2.2.2
        let pair ← host_both(self (height, red == 0, lo, key), self (height, red == 0, key, hi))
        return Tree.T (if red == 1 then Color.R else Color.B) pair.1 key value pair.2

def bespokeRoot [HostArrow G LeanFn] [HostSizedRecursion G] : G Unit Tree :=
  host_generator[G] fun _request => do
    let height ← choose 1
    host_call(bespokeTree, (height + 1, false, 0, 40))

def familyTree [HostArrow G LeanFn] [HostSizedRecursion G] : G Family Tree :=
  host_generator[G] fun family => do
    if family == .naive then
      host_call(naiveTree, 5)
    else
      if family == .inserts then
        host_call(insertTree, 20)
      else
        host_call(bespokeRoot, ())

/-- A property's arguments, drawn left to right by its signature. -/
def args [HostArrow G LeanFn] [HostSizedRecursion G] : G (Family × List Kind) Args :=
  host_generator[G] rec self request with (request.2.length + 1, keepFamily noArgs) => do
    if request.2.isEmpty then
      host_call(keepFamily noArgs, request)
    else
      if request.2.head! == .tree then
        let t ← host_call(familyTree, request.1)
        let rest ← self (request.1, request.2.tail)
        return rest.consTree t
      else
        let n ← host_call(familyScalar, request.1)
        let rest ← self (request.1, request.2.tail)
        return if request.2.head! == .key then rest.consKey n else rest.consVal n
where
  keepFamily (g : G (List Kind) Args) : G (Family × List Kind) Args :=
    HostArrow.seq (HostArrow.arr Prod.snd) g

end Basalt.Examples.Etna.RBT

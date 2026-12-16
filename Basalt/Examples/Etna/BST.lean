import Basalt.Structured.HostElab

/-! Etna's binary-search-tree workload (`alpaylan/etna-haskell-bst`, after "How to Specify It"):
the implementation with its eight mutants, the eighteen properties, the 52 tasks with their
witnesses, and the workload's three generator families written as host generators. -/

namespace Basalt.Examples.Etna.BST
open Basalt.Structured

inductive Tree where
  | E
  | T (left : Tree) (key : Int) (value : Int) (right : Tree)
  deriving BEq, Repr, Inhabited, Hashable

/-- The implementation's variants: `base` is correct, the rest are Etna's mutants. -/
inductive Mutant where
  | base | insert1 | insert2 | insert3 | delete4 | delete5 | union6 | union7 | union8
  deriving BEq, Repr, Inhabited

def Mutant.ofName : String → Option Mutant
  | "insert_1" => some .insert1 | "insert_2" => some .insert2 | "insert_3" => some .insert3
  | "delete_4" => some .delete4 | "delete_5" => some .delete5 | "union_6" => some .union6
  | "union_7" => some .union7 | "union_8" => some .union8 | _ => none

open Tree

def insert (m : Mutant) (k v : Int) : Tree → Tree
  | E => T E k v E
  | T l k' v' r =>
    match m with
    | .insert1 => T E k v E
    | .insert2 => if k < k' then T (insert m k v l) k' v' r else T l k' v r
    | .insert3 =>
      if k < k' then T (insert m k v l) k' v' r
      else if k > k' then T l k' v' (insert m k v r)
      else T l k' v' r
    | _ =>
      if k < k' then T (insert m k v l) k' v' r
      else if k > k' then T l k' v' (insert m k v r)
      else T l k' v r

def join : Tree → Tree → Tree
  | E, r => r
  | l, E => l
  | T l k v r, T l' k' v' r' => T l k v (T (join r l') k' v' r')

def delete (m : Mutant) (k : Int) : Tree → Tree
  | E => E
  | T l k' v' r =>
    match m with
    | .delete4 => if k < k' then delete m k l else if k > k' then delete m k r else join l r
    | .delete5 =>
      if k > k' then T (delete m k l) k' v' r
      else if k < k' then T l k' v' (delete m k r)
      else join l r
    | _ =>
      if k < k' then T (delete m k l) k' v' r
      else if k > k' then T l k' v' (delete m k r)
      else join l r

def below (k : Int) : Tree → Tree
  | E => E
  | T l k' v r => if k ≤ k' then below k l else T l k' v (below k r)

def above (k : Int) : Tree → Tree
  | E => E
  | T l k' v r => if k ≥ k' then above k r else T (above k l) k' v r

/-- `partial`: the `union_7` and `union_8` mutants recurse on swapped arguments. -/
partial def union (m : Mutant) : Tree → Tree → Tree
  | E, r => r
  | l, E => l
  | T l k v r, T l' k' v' r' =>
    match m with
    | .union6 => T l k v (T (union m r l') k' v' r')
    | .union7 =>
      if k == k' then T (union m l l') k v (union m r r')
      else if k < k' then T l k v (T (union m r l') k' v' r')
      else union m (T l' k' v' r') (T l k v r)
    | .union8 =>
      if k == k' then T (union m l l') k v (union m r r')
      else if k < k' then
        T (union m l (below k l')) k v (union m r (T (above k l') k' v' r'))
      else union m (T l' k' v' r') (T l k v r)
    | _ =>
      let t := T l' k' v' r'
      T (union m l (below k t)) k v (union m r (above k t))

/-! ## Specification -/

def toList : Tree → List (Int × Int)
  | E => []
  | T l k v r => toList l ++ [(k, v)] ++ toList r

def keys (t : Tree) : List Int := (toList t).map (·.1)

def isBST : Tree → Bool
  | E => true
  | T l k _ r => isBST l && isBST r && (keys l).all (· < k) && (keys r).all (· > k)

def find (k : Int) : Tree → Option Int
  | E => none
  | T l k' v' r => if k < k' then find k l else if k > k' then find k r else some v'

def deleteKey (k : Int) (kvs : List (Int × Int)) : List (Int × Int) := kvs.filter (·.1 != k)

def pairLe (a b : Int × Int) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

/-- Haskell's `Data.List.insert` on pairs. -/
def insertSorted (p : Int × Int) : List (Int × Int) → List (Int × Int)
  | [] => [p]
  | q :: rest => if pairLe p q then p :: q :: rest else q :: insertSorted p rest

/-- `sort (unionBy ((==) `on` fst) xs ys)`. -/
def unionModel (xs ys : List (Int × Int)) : List (Int × Int) :=
  let fromYs := ys.foldl (fun acc y => if acc.any (·.1 == y.1) then acc else acc ++ [y]) []
  (xs ++ fromYs.filter fun y => !xs.any (·.1 == y.1)).mergeSort pairLe

def equiv (a b : Tree) : Bool := toList a == toList b

/-- The kinds of argument a property takes, in order. -/
inductive Kind where
  | tree | key | val
  deriving BEq, Repr, Inhabited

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

/-- `none` when a precondition fails and the input is discarded. -/
def implies (pre : Bool) (post : Bool) : Option Bool := if pre then some post else none

structure Property where
  name : String
  signature : List Kind
  holds : Mutant → Args → Option Bool

open Kind in
def properties : List Property :=
  [⟨"InsertValid", [tree, key, val], fun m a =>
      implies (isBST (a.tree 0)) (isBST (insert m (a.key 0) (a.val 0) (a.tree 0)))⟩,
   ⟨"DeleteValid", [tree, key], fun m a =>
      implies (isBST (a.tree 0)) (isBST (delete m (a.key 0) (a.tree 0)))⟩,
   ⟨"UnionValid", [tree, tree], fun m a =>
      implies (isBST (a.tree 0) && isBST (a.tree 1)) (isBST (union m (a.tree 0) (a.tree 1)))⟩,
   ⟨"InsertPost", [tree, key, key, val], fun m a =>
      let (t, k, k', v) := (a.tree 0, a.key 0, a.key 1, a.val 0)
      implies (isBST t) (find k' (insert m k v t) == if k == k' then some v else find k' t)⟩,
   ⟨"DeletePost", [tree, key, key], fun m a =>
      let (t, k, k') := (a.tree 0, a.key 0, a.key 1)
      implies (isBST t) (find k' (delete m k t) == if k == k' then none else find k' t)⟩,
   ⟨"UnionPost", [tree, tree, key], fun m a =>
      let (t, t', k) := (a.tree 0, a.tree 1, a.key 0)
      implies (isBST t) (find k (union m t t') == (find k t <|> find k t'))⟩,
   ⟨"InsertModel", [tree, key, val], fun m a =>
      let (t, k, v) := (a.tree 0, a.key 0, a.val 0)
      implies (isBST t) (toList (insert m k v t) == insertSorted (k, v) (deleteKey k (toList t)))⟩,
   ⟨"DeleteModel", [tree, key], fun m a =>
      let (t, k) := (a.tree 0, a.key 0)
      implies (isBST t) (toList (delete m k t) == deleteKey k (toList t))⟩,
   ⟨"UnionModel", [tree, tree], fun m a =>
      let (t, t') := (a.tree 0, a.tree 1)
      implies (isBST t && isBST t') (toList (union m t t') == unionModel (toList t) (toList t'))⟩,
   ⟨"InsertInsert", [tree, key, key, val, val], fun m a =>
      let (t, k, k', v, v') := (a.tree 0, a.key 0, a.key 1, a.val 0, a.val 1)
      implies (isBST t) (equiv (insert m k v (insert m k' v' t))
        (if k == k' then insert m k v t else insert m k' v' (insert m k v t)))⟩,
   ⟨"InsertDelete", [tree, key, key, val], fun m a =>
      let (t, k, k', v) := (a.tree 0, a.key 0, a.key 1, a.val 0)
      implies (isBST t) (equiv (insert m k v (delete m k' t))
        (if k == k' then insert m k v t else delete m k' (insert m k v t)))⟩,
   ⟨"InsertUnion", [tree, tree, key, val], fun m a =>
      let (t, t', k, v) := (a.tree 0, a.tree 1, a.key 0, a.val 0)
      implies (isBST t && isBST t')
        (equiv (insert m k v (union m t t')) (union m (insert m k v t) t'))⟩,
   ⟨"DeleteInsert", [tree, key, key, val], fun m a =>
      let (t, k, k', v') := (a.tree 0, a.key 0, a.key 1, a.val 0)
      implies (isBST t) (equiv (delete m k (insert m k' v' t))
        (if k == k' then delete m k t else insert m k' v' (delete m k t)))⟩,
   ⟨"DeleteDelete", [tree, key, key], fun m a =>
      let (t, k, k') := (a.tree 0, a.key 0, a.key 1)
      implies (isBST t) (equiv (delete m k (delete m k' t)) (delete m k' (delete m k t)))⟩,
   ⟨"DeleteUnion", [tree, tree, key], fun m a =>
      let (t, t', k) := (a.tree 0, a.tree 1, a.key 0)
      implies (isBST t && isBST t')
        (equiv (delete m k (union m t t')) (union m (delete m k t) (delete m k t')))⟩,
   ⟨"UnionDeleteInsert", [tree, tree, key, val], fun m a =>
      let (t, t', k, v) := (a.tree 0, a.tree 1, a.key 0, a.val 0)
      implies (isBST t && isBST t')
        (equiv (union m (delete m k t) (insert m k v t')) (insert m k v (union m t t')))⟩,
   ⟨"UnionUnionIdem", [tree], fun m a =>
      let t := a.tree 0
      implies (isBST t) (equiv (union m t t) t)⟩,
   ⟨"UnionUnionAssoc", [tree, tree, tree], fun m a =>
      let (t1, t2, t3) := (a.tree 0, a.tree 1, a.tree 2)
      implies (isBST t1 && isBST t2 && isBST t3)
        (union m (union m t1 t2) t3 == union m t1 (union m t2 t3))⟩]

def property? (name : String) : Option Property := properties.find? (·.name == name)

/-! ## Tasks and witnesses, verbatim from the workload's `etna.toml` -/

structure Task where
  mutant : String
  property : String
  witness : String

def tasks : List Task :=
  let group (mutant : String) (rows : List (String × String)) : List Task :=
    rows.map fun (p, w) => ⟨mutant, p, w⟩
  group "insert_1" [
    ("InsertPost", "((T E 2 1 E) 0 2 0)"), ("InsertModel", "((T E 1 0 E) 0 0)"),
    ("DeleteInsert", "((T E 1 0 E) 0 0 0)"), ("InsertInsert", "(E 1 0 0 0)"),
    ("InsertUnion", "(E (T E 1 1 E) 0 0)"), ("UnionDeleteInsert", "((T E 2 0 E) E 0 0)")] ++
  group "insert_2" [
    ("InsertPost", "((T E 0 1 E) 1 0 0)"), ("InsertModel", "((T E -2 0 E) 0 0)"),
    ("InsertDelete", "((T E 0 2 (T E 1 0 E)) 0 0 0)"), ("DeleteInsert", "((T E 0 0 E) 0 1 0)"),
    ("InsertInsert", "(E 0 1 0 0)"), ("InsertUnion", "(E (T E 0 0 E) 1 0)"),
    ("UnionDeleteInsert", "((T E -2 0 E) E 0 0)")] ++
  group "insert_3" [
    ("InsertPost", "((T E 3 0 E) 3 3 1)"), ("InsertModel", "((T E 0 1 E) 0 0)"),
    ("InsertDelete", "((T (T E 0 0 E) 2 0 E) 2 2 0)"), ("InsertInsert", "(E 0 0 1 0)"),
    ("InsertUnion", "(E (T E 0 0 E) 1 0)"), ("UnionDeleteInsert", "((T E -2 2 E) E -2 0)")] ++
  group "delete_4" [
    ("DeleteModel", "((T E 0 0 E) 1)"), ("DeletePost", "((T E 0 0 E) 1 0)"),
    ("DeleteDelete", "((T (T (T E 0 0 E) 3 5 E) 5 0 E) 5 3)"), ("DeleteInsert", "(E 0 1 0)"),
    ("DeleteUnion", "((T E -1 0 E) (T E 0 1 E) -1)"), ("InsertDelete", "(E 0 1 0)"),
    ("UnionDeleteInsert", "((T E 0 1 E) (T E 1 0 E) 0 0)")] ++
  group "delete_5" [
    ("DeleteModel", "((T (T E 1 0 E) 3 0 E) 1)"), ("DeletePost", "((T (T E 2 0 E) 4 1 E) 2 2)"),
    ("DeleteDelete", "((T E -4 0 (T E 4 4 E)) 4 -4)"), ("DeleteInsert", "((T E 2 0 E) -2 -2 0)"),
    ("DeleteUnion", "((T E -1 0 (T E 0 0 E)) (T E -2 2 E) -1)"),
    ("UnionDeleteInsert", "((T (T E -1 0 E) 0 0 E) E 0 0)")] ++
  group "union_6" [
    ("UnionValid", "((T E 0 0 E) (T E 0 0 E))"), ("UnionPost", "((T E 0 0 (T E 1 1 E)) (T E 0 0 E) 1)"),
    ("UnionModel", "((T E 0 0 E) (T E 0 0 E))"), ("DeleteUnion", "((T E 2 2 E) (T E -1 0 E) -1)"),
    ("InsertUnion", "(E (T E 0 0 E) 1 0)"), ("UnionDeleteInsert", "((T E 0 0 E) (T E 0 0 E) 0 0)"),
    ("UnionUnionAssoc", "((T E 0 1 E) (T E 0 1 E) (T E 0 0 E))")] ++
  group "union_7" [
    ("UnionValid", "(E (T E 0 2 (T E 0 0 E)))"),
    ("UnionPost", "((T (T E -2 0 E) 2 0 E) (T E 0 0 E) -2)"),
    ("UnionModel", "((T E -1 0 E) (T (T E -2 1 E) 0 0 E))"),
    ("DeleteUnion", "((T E 0 0 E) (T (T E 0 0 E) 2 0 E) 2)"),
    ("InsertUnion", "((T E 0 0 E) (T E 1 1 E) 1 0)"),
    ("UnionDeleteInsert", "((T (T E -1 0 E) 0 0 E) E 0 0)"),
    ("UnionUnionAssoc", "((T E 0 0 E) (T E 1 0 E) (T E 1 1 E))")] ++
  group "union_8" [
    ("UnionPost", "((T (T E 4 4 E) 2147483647 0 E) (T E 4 0 E) 4)"),
    ("UnionModel", "((T (T E -2 0 E) 2 0 E) (T E -2 1 E))"),
    ("DeleteUnion", "((T (T E -2 0 E) 1 0 E) (T E 0 0 E) 1)"),
    ("InsertUnion", "((T E 2 2 E) (T E -1 1 E) -1 0)"),
    ("UnionDeleteInsert", "((T E -1 3 E) (T E 3 1 E) -1 0)"),
    ("UnionUnionAssoc", "((T E 2 1 E) (T E 2 0 E) (T E 0 0 E))")]

/-! ## Reading a witness -/

inductive Sexp where
  | atom (text : String)
  | list (items : List Sexp)
  deriving Inhabited

partial def Sexp.parseMany (tokens : List String) : List Sexp × List String :=
  match tokens with
  | [] | ")" :: _ => ([], tokens)
  | "(" :: rest =>
    let (items, rest) := Sexp.parseMany rest
    let (more, rest) := Sexp.parseMany (rest.drop 1)
    (.list items :: more, rest)
  | text :: rest =>
    let (more, rest) := Sexp.parseMany rest
    (.atom text :: more, rest)

def Sexp.parse (text : String) : Option Sexp :=
  let spaced := (text.replace "(" " ( ").replace ")" " ) "
  match (Sexp.parseMany (spaced.splitOn " " |>.filter (· ≠ ""))).1 with
  | [sexp] => some sexp
  | _ => none

partial def Sexp.tree : Sexp → Option Tree
  | .atom "E" => some E
  | .list [.atom "E"] => some E
  | .list [.atom "T", l, .atom k, .atom v, r] => do
    return T (← l.tree) (← k.toInt?) (← v.toInt?) (← r.tree)
  | _ => none

/-- A witness's arguments, read by the property's signature. -/
def Args.parse (signature : List Kind) (text : String) : Option Args := do
  let .list items ← Sexp.parse text | none
  if items.length != signature.length then none
  let mut args : Args := {}
  for (kind, item) in (signature.zip items).reverse do
    match kind, item with
    | .tree, _ => args := args.consTree (← item.tree)
    | .key, .atom n => args := args.consKey (← n.toInt?)
    | .val, .atom n => args := args.consVal (← n.toInt?)
    | _, _ => none
  return args

/-! ## Generators

Each family gives a property's arguments their workload distribution: `naive` is the Haskell
`Quick` strategy (random trees, invalid ones discarded by the precondition), `inserts` its
`QuickGbE` (inserts folded over a random list, at a fixed QuickCheck size of 20), and `bespoke` the
Rocq workload's valid-by-construction `gen_bst 5 0 40`. -/

def emptyTree [HostArrow G LeanFn] : G α Tree :=
  HostArrow.arr fun _ => Tree.E

def noPairs [HostArrow G LeanFn] : G Nat (List (Int × Int)) :=
  HostArrow.arr fun _ => []

def noArgs [HostArrow G LeanFn] : G (List Kind) Args :=
  HostArrow.arr fun _ => {}

/-- An integer in `[lo, lo + width]`. -/
def range [HostArrow G LeanFn] : G (Int × Nat) Int :=
  host_generator[G] fun bounds => do
    let offset ← choose bounds.2
    return bounds.1 + offset

def naiveTree [HostArrow G LeanFn] [HostSizedRecursion G] : G Nat Tree :=
  host_generator[G] rec self depth with (depth + 1, emptyTree) => do
    if depth == 0 then
      host_call(emptyTree, depth)
    else
      let tag ← choose 3
      if tag == 0 then
        host_call(emptyTree, depth)
      else
        let key ← host_call(range, (-1000, 2000))
        let value ← host_call(range, (-1000, 2000))
        let pair ← host_both(self (depth - 1), self (depth - 1))
        return Tree.T pair.1 key value pair.2

def bespokeTree [HostArrow G LeanFn] [HostSizedRecursion G] : G (Nat × Nat × Nat) Tree :=
  host_generator[G] rec self request with (request.1 + 1, emptyTree) => do
    if request.1 == 0 || request.2.2 < request.2.1 + 2 then
      host_call(emptyTree, request)
    else
      let tag ← choose request.1
      if tag == 0 then
        host_call(emptyTree, request)
      else
        let offset ← choose (request.2.2 - request.2.1 - 2)
        let value ← choose 40
        let key := request.2.1 + 1 + offset
        let pair ← host_both(self (request.1 - 1, request.2.1, key),
          self (request.1 - 1, key, request.2.2))
        return Tree.T pair.1 key value pair.2

def pairs [HostArrow G LeanFn] [HostSizedRecursion G] : G Nat (List (Int × Int)) :=
  host_generator[G] rec self count with (count + 1, noPairs) => do
    if count == 0 then
      host_call(noPairs, count)
    else
      let key ← host_call(range, (-20, 40))
      let value ← host_call(range, (-20, 40))
      let rest ← self (count - 1)
      return (key, value) :: rest

def insertTree [HostArrow G LeanFn] [HostSizedRecursion G] : G Nat Tree :=
  host_generator[G] fun size => do
    let count ← choose size
    let kvs ← host_call(pairs, count)
    return kvs.foldr (fun kv t => insert .base kv.1 kv.2 t) Tree.E

/-- A generator family: how it draws a tree, a key, and a value. -/
inductive Family where
  | naive | inserts | bespoke
  deriving BEq, Repr, Inhabited

def Family.name : Family → String
  | .naive => "naive" | .inserts => "inserts" | .bespoke => "bespoke"

def familyTree [HostArrow G LeanFn] [HostSizedRecursion G] : G Family Tree :=
  host_generator[G] fun family => do
    if family == .naive then
      host_call(naiveTree, 5)
    else
      if family == .inserts then
        host_call(insertTree, 20)
      else
        host_call(bespokeTree, (5, 0, 40))

/-- A key or value: `[-1000, 1000]` for `naive`, `[-20, 20]` for `inserts`, `[0, 40]` for
`bespoke`. -/
def familyScalar [HostArrow G LeanFn] : G Family Int :=
  host_generator[G] fun family => do
    if family == .naive then
      host_call(range, (-1000, 2000))
    else
      if family == .inserts then
        host_call(range, (-20, 40))
      else
        host_call(range, (0, 40))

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

end Basalt.Examples.Etna.BST

import Basalt.Structured.Incremental

namespace Basalt.Structured.Incremental

/-- A persistent map of draw overrides. Each child table holds one entry per
edge, so lookup depends on address depth and fanout, not edit history. -/
inductive DrawTrie where
  | empty
  | node (value : Option Nat) (children : List (Nat × DrawTrie))

namespace DrawTrie

private def child (side : Nat) : List (Nat × DrawTrie) → DrawTrie
  | [] => .empty
  | (key, value) :: rest => if side = key then value else child side rest

private def putChild (side : Nat) (value : DrawTrie) :
    List (Nat × DrawTrie) → List (Nat × DrawTrie)
  | [] => [(side, value)]
  | (key, old) :: rest =>
    if side = key then (side, value) :: rest else (key, old) :: putChild side value rest

private theorem child_putChild (children : List (Nat × DrawTrie))
    (side query : Nat) (value : DrawTrie) :
    child query (putChild side value children) =
      if query = side then value else child query children := by
  induction children with
  | nil => simp [putChild, child]
  | cons entry rest ih =>
    obtain ⟨key, old⟩ := entry
    by_cases hs : side = key
    · subst key
      by_cases h : query = side <;> simp [putChild, child, h]
    · by_cases hq : query = key
      · subst query
        simp [putChild, child, hs, Ne.symm hs]
      · simpa [putChild, child, hs, hq] using ih

def lookup : Path → DrawTrie → Option Nat
  | _, .empty => none
  | [], .node value _ => value
  | side :: rest, .node _ children => lookup rest (child side children)

def set (value : Nat) : Path → DrawTrie → DrawTrie
  | [], .empty => .node (some value) []
  | [], .node _ children => .node (some value) children
  | side :: rest, .empty => .node none [(side, set value rest .empty)]
  | side :: rest, .node old children =>
    .node old (putChild side (set value rest (child side children)) children)

@[simp] theorem lookup_set (trie : DrawTrie) (target query : Path) (value : Nat) :
    lookup query (set value target trie) =
      if query = target then some value else lookup query trie := by
  induction target generalizing trie query with
  | nil =>
    cases trie <;> cases query <;> simp [lookup, set, child]
  | cons side rest ih =>
    cases query with
    | nil => cases trie <;> simp [lookup, set]
    | cons key tail =>
      cases trie with
      | empty =>
        by_cases h : key = side
        · subst key
          simp [lookup, set, child, ih]
        · cases tail <;> simp [lookup, set, child, h]
      | node old children =>
        by_cases h : key = side
        · subst key
          simp [lookup, set, child_putChild, ih]
        · simp [lookup, set, child_putChild, h]

def draws (trie : DrawTrie) (base : Draws) : Draws :=
  fun path bound => match trie.lookup path with
    | some value => value
    | none => base path bound

/-- Apply the tail first so the first occurrence of an address wins,
matching `Patch.apply`. -/
def edit (trie : DrawTrie) : Patch → DrawTrie
  | [] => trie
  | (path, value) :: rest => (trie.edit rest).set value path

theorem draws_edit (trie : DrawTrie) (patch : Patch) (base : Draws) :
    (trie.edit patch).draws base = patch.apply (trie.draws base) := by
  induction patch with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨target, value⟩ := entry
    funext query bound
    by_cases h : query = target
    · simp [edit, draws, Patch.apply, h]
    · have point := congrFun (congrFun ih query) bound
      simpa [edit, draws, Patch.apply, h] using point

end DrawTrie

namespace Replay

/-- A cached run paired with a persistent snapshot of its draw overrides. -/
structure Snapshot (arrow : Replay α β) (base : Draws) (input : α) where
  overrides : DrawTrie
  cache : arrow.Cache (overrides.draws base) input

def snapshot (arrow : Replay α β) (base : Draws) (input : α) :
    arrow.Snapshot base input :=
  ⟨.empty, arrow.start (DrawTrie.empty.draws base) input⟩

def Snapshot.read {arrow : Replay α β} (state : arrow.Snapshot base input) : Result β :=
  (arrow.read state.cache).val

def Snapshot.updateSameInput {arrow : Replay α β} (state : arrow.Snapshot base input)
    (patch : Patch) : arrow.Snapshot base input × List Path :=
  let (cache, reused) := arrow.updateSameInput state.cache patch
  (⟨state.overrides.edit patch, (DrawTrie.draws_edit state.overrides patch base).symm ▸ cache⟩, reused)

theorem Snapshot.updateSameInput_correct {arrow : Replay α β}
    (state : arrow.Snapshot base input) (patch : Patch) :
    (state.updateSameInput patch).1.read =
      arrow.eval (patch.apply (state.overrides.draws base)) input := by
  rw [← DrawTrie.draws_edit]
  exact (arrow.read (state.updateSameInput patch).1.cache).property

end Replay
end Basalt.Structured.Incremental

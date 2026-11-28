/-
Copyright (c) 2026 Harrison Goldstein. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Dibri Nsofor
-/
import Basalt.Fuzz.Basic
import Basalt.GenRel

/-!
# Zero-choice generators

`ZeroChoice` executes a generator by taking the first value from every choice range.  It is the
abstract counterpart of `FuzzGen` on a zero-filled input: a zero byte reduces to the lower endpoint
of each range.
-/

namespace Basalt.Fuzz

def zeroByteArray (n : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate n (0 : UInt8))

abbrev ZeroChoice (α : Type) := Option α

/-- A zero choice should select the first member of the inclusive range. -/
instance : RandomChoice ZeroChoice where
  choose lo _ h := some (ULift.up ⟨lo, Nat.le_refl lo, h⟩)

example : Gen ZeroChoice := inferInstance

/-- A `ZeroChoice` computation and a fuzz computation agree when every all-zero input produces
the zero-choice value. -/
def ZeroFuzzRel {α : Type} (zero : ZeroChoice α) (fuzz : FuzzGen α) : Prop :=
  ∀ {a}, zero = some a → ∀ n cursor, ∃ finalCursor,
    fuzz.run { buffer := zeroByteArray n, cursor } =
      some (a, { buffer := zeroByteArray n, cursor := finalCursor })

/-- Every in-bounds byte of a zero buffer is 0. -/
theorem zeroBytesYieldsZero {n i : Nat} (h : i < (zeroByteArray n).size) :
    (zeroByteArray n).get! i = 0 := by
    show (Array.replicate n (0 : UInt8))[i]! = 0
    rw [getElem!_pos (Array.replicate n (0 : UInt8)) i h]
    exact Array.getElem_replicate ..

theorem readByte_zero (n cursor : Nat) :
  readByte { buffer := zeroByteArray n, cursor } =
    (0, { buffer := zeroByteArray n, cursor := cursor + 1 }) := by
  unfold readByte
  split
  next canAdvance =>
    rw [zeroBytesYieldsZero canAdvance]
  next atEnd => rfl
  -- rfl

/-- Reading k bytes gives 0 and advances the cursor by k -/
theorem readNat_zero (n cursor k : Nat) :
  readNat { buffer := zeroByteArray n, cursor } k =
    (0, { buffer := zeroByteArray n, cursor := cursor + k }) := by
  unfold readNat
  simp
  have key : ∀ (l : List Nat) (c : Nat),
      List.foldl (fun b _ => (b.fst * 256 + (readByte b.snd).fst.toNat, (readByte b.snd).snd))
        (0, { buffer := zeroByteArray n, cursor := c }) l =
      (0, { buffer := zeroByteArray n, cursor := c + l.length }) := by
    intro l
    induction l with
    | nil => intro c; rfl
    | cons _ t ih =>
      intro c
      simp only [List.foldl_cons, readByte_zero]
      simpa [Nat.add_assoc, Nat.add_comm 1] using ih (c + 1)
  simp [key]

theorem zeroFuzz_pure {α : Type} (a : α) : ZeroFuzzRel (pure a) (pure a) := by
  intro result zeroGave n start
  cases zeroGave
  exact ⟨start, rfl⟩

theorem zeroFuzz_bind {α β : Type} {y : ZeroChoice α} {x : FuzzGen α}
    {k' : α → ZeroChoice β} {k : α → FuzzGen β}
    (hk : ∀ a, ZeroFuzzRel (k' a) (k a)) (hx : ZeroFuzzRel y x) :
    ZeroFuzzRel (y >>= k') (x >>= k) := by
  intro result zeroGave n start
  obtain ⟨a, yGave, k'Gave⟩ := Option.bind_eq_some_iff.mp zeroGave
  obtain ⟨middle, xRun⟩ := hx yGave n start
  obtain ⟨finish, kRun⟩ := hk a k'Gave n middle
  refine ⟨finish, ?_⟩
  rw [StateT.run_bind, xRun]
  exact kRun

theorem zeroFuzz_map {α β : Type} {y : ZeroChoice α} {x : FuzzGen α} (f : α → β)
    (hx : ZeroFuzzRel y x) : ZeroFuzzRel (f <$> y) (f <$> x) := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  exact zeroFuzz_bind (fun a => zeroFuzz_pure (f a)) hx

theorem zeroFuzz_default {α : Type} (x : FuzzGen α) : ZeroFuzzRel default x :=
  fun zeroGave => nomatch zeroGave

theorem zeroFuzz_choose (lo hi : Nat) (h : lo ≤ hi) :
    ZeroFuzzRel (RandomChoice.choose (m := ZeroChoice) lo hi h)
      (RandomChoice.choose (m := FuzzGen) lo hi h) := by
  intro result zeroGave n start
  cases zeroGave
  refine ⟨start + bytesFor (hi - lo + 1), ?_⟩
  simp [RandomChoice.choose, readNat_zero]

theorem ZeroFuzzRel.admissible {α : Type} (x : FuzzGen α) :
    Lean.Order.admissible fun y : ZeroChoice α => ZeroFuzzRel y x :=
  Lean.Order.admissible_flatOrder _ (fun zeroGave => nomatch zeroGave)

theorem genRel : GenRel ZeroChoice FuzzGen @ZeroFuzzRel where
  pure := zeroFuzz_pure
  bind := zeroFuzz_bind
  map := zeroFuzz_map
  default := zeroFuzz_default
  choose := zeroFuzz_choose
  admissible := ZeroFuzzRel.admissible

end Basalt.Fuzz

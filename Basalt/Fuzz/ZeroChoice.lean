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

end Basalt.Fuzz

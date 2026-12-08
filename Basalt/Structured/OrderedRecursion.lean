import Basalt.Structured.Prototype

namespace Basalt.Structured
open Lean.Order

/-- Optional adversarial choice over the inclusive range `[0, input]`. -/
class AdversarialChoice (G : Ty → Ty → Type) where
  challenge : G .nat .nat

/-- Arrow backends can interpret monotone recursive bodies directly. -/
class OrderedRecursion (P G : Ty → Ty → Type) [ArrowLanguage P G]
    [∀ a b, PartialOrder (G a b)] where
  fix : (body : G a b → G a b) → monotone body → G a b
  seq_mono : ∀ {a b c : Ty} {f f' : G a b} {g g' : G b c}, f ⊑ f' → g ⊑ g' →
    ArrowLanguage.seq (P := P) f g ⊑ ArrowLanguage.seq (P := P) f' g'
  both_mono : ∀ {a b c : Ty} {f f' : G a b} {g g' : G a c}, f ⊑ f' → g ⊑ g' →
    ArrowLanguage.both (P := P) f g ⊑ ArrowLanguage.both (P := P) f' g'
  branch_mono : ∀ {a b : Ty} (p : P a .bool) {t t' e e' : G a b}, t ⊑ t' → e ⊑ e' →
    ArrowLanguage.branch p t e ⊑ ArrowLanguage.branch p t' e'

variable {P G : Ty → Ty → Type} [ArrowLanguage P G]
  [∀ a b, PartialOrder (G a b)] [OrderedRecursion P G]
  {X : Sort u} [PartialOrder X]

@[partial_fixpoint_monotone]
theorem monotone_arrow_seq (f : X → G a b) (g : X → G b c)
    (hf : monotone f) (hg : monotone g) :
    monotone (fun x => ArrowLanguage.seq (P := P) (f x) (g x)) :=
  fun _ _ h => OrderedRecursion.seq_mono (P := P) (hf _ _ h) (hg _ _ h)

@[partial_fixpoint_monotone]
theorem monotone_arrow_both (f : X → G a b) (g : X → G a c)
    (hf : monotone f) (hg : monotone g) :
    monotone (fun x => ArrowLanguage.both (P := P) (f x) (g x)) :=
  fun _ _ h => OrderedRecursion.both_mono (P := P) (hf _ _ h) (hg _ _ h)

@[partial_fixpoint_monotone]
theorem monotone_arrow_branch (p : P a .bool) (t e : X → G a b)
    (ht : monotone t) (he : monotone e) :
    monotone (fun x => ArrowLanguage.branch p (t x) (e x)) :=
  fun _ _ h => OrderedRecursion.branch_mono p (ht _ _ h) (he _ _ h)

end Basalt.Structured

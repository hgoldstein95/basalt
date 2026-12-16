import Basalt.Structured.HostArrow

/-! Individual capabilities used by host generator syntax. Applications can
implement any subset, and can supply additional capabilities in their own modules. -/

namespace Basalt.Structured
open Incremental

class HostLift (G : Type → Type → Type u) where
  lift : (α → β) → G α β

class HostSeq (G : Type → Type → Type u) where
  seq : [CompareInput α] → [CompareInput β] → G α β → G β γ → G α γ

class HostBoth (G : Type → Type → Type u) where
  both : [CompareInput α] → G α β → G α γ → G α (β × γ)

class HostBranch (G : Type → Type → Type u) where
  branch : [CompareInput α] → (α → Bool) → G α β → G α β → G α β

class HostChoose (G : Type → Type → Type u) where
  choose : G Nat Nat
  chooseAs : ChoiceKind → G Nat Nat := fun _ => choose

instance (priority := low) [HostArrow G LeanFn] : HostLift G where
  lift := HostArrow.arr

instance (priority := low) [HostArrow G LeanFn] : HostSeq G where
  seq f g := HostArrow.seq f g

instance (priority := low) [HostArrow G LeanFn] : HostBoth G where
  both f g := HostArrow.both f g

instance (priority := low) [HostArrow G LeanFn] : HostBranch G where
  branch p yes no := HostArrow.branch p yes no

instance (priority := low) [HostArrow G LeanFn] : HostChoose G where
  choose := HostArrow.choose
  chooseAs := HostArrow.chooseAs

end Basalt.Structured

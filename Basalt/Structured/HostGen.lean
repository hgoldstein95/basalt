import Basalt.AddressHints
import Basalt.Gen
import Basalt.Structured.HostArrow

namespace Basalt.Structured

abbrev HostGenArrow (M : Type → Type u) (α β : Type) := α → M β

instance [Gen M] : HostArrow (HostGenArrow M) LeanFn where
  pure f := fun x => pure (f x)
  seq f g := fun x => do g (← f x)
  both f g := fun x => do return (← f x, ← g x)
  branch p yes no := fun x =>
    if p x then AddressHints.arm 1 (yes x) else AddressHints.arm 0 (no x)
  choose := fun hi => do
    return (← RandomChoice.choose (m := M) 0 hi (Nat.zero_le hi)).down.val

instance [Gen M] : HostCalls (HostGenArrow M) where
  dispatch program := fun x => program x ()
  call := id

instance [Gen M] : HostSizedRecursion (HostGenArrow M) where
  fixSized budget fallback body input :=
    ((budget input).fold (fun _ _ self => body self) fallback) input
  fixSizedNamed name budget fallback body input :=
    ((budget input).fold (fun _ _ self x => AddressHints.label name (body self x)) fallback) input

open Lean.Order in
/-- General least-fixed-point recursion for a monotone Basalt generator body. -/
def HostGenArrow.fix [Gen M] (body : HostGenArrow M α β → HostGenArrow M α β)
    (h : monotone body) : HostGenArrow M α β :=
  body (HostGenArrow.fix body h)
partial_fixpoint monotonicity by exact h

end Basalt.Structured

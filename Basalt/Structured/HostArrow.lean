import Basalt.Structured.Incremental
import Basalt.Structured.Replay

namespace Basalt.Structured

abbrev LeanFn (α β : Type) := α → β

/-- The operations shared by tracing and incremental replay on Lean types.
A backend selects its pure arrow representation. Recursion can be provided
separately by backends that agree on its contract. -/
class HostArrow (G : Type → Type → Type u) (P : outParam (Type → Type → Type v)) where
  pure : P α β → G α β
  seq : [Incremental.CompareInput α] → [Incremental.CompareInput β] →
    G α β → G β γ → G α γ
  both : [Incremental.CompareInput α] → G α β → G α γ → G α (β × γ)
  branch : [Incremental.CompareInput α] → P α Bool → G α β → G α β → G α β
  choose : G Nat Nat

instance : HostArrow TraceArrow LeanFn where
  pure f := TraceArrow.arr f
  seq f g := TraceArrow.seq f g
  both f g := TraceArrow.both f g
  branch p yes no := TraceArrow.branch p yes no
  choose := TraceArrow.choose

instance : HostArrow Incremental.Replay LeanFn where
  pure f := Incremental.Replay.arr f
  seq f g := Incremental.Replay.seq f g
  both f g := Incremental.Replay.both f g
  branch p yes no := Incremental.Replay.branch p yes no
  choose := Incremental.Replay.choose

namespace HostArrow

def arr [HostArrow G LeanFn] (f : α → β) : G α β := HostArrow.pure f

end HostArrow

/-- Recursion for a body whose maximum call depth is known from its input.
The replay backend uses the supplied bound and fallback. Tracing keeps its
runner-supplied fuel. For agreement, the body must stay within its declared
depth and the tracing runner must supply enough fuel. -/
class HostSizedRecursion (G : Type → Type → Type u) where
  fixSized : [Incremental.CompareInput α] →
    (α → Nat) → G α β → (G α β → G α β) → G α β
  /-- `fixSized` with a name for the fixpoint. A backend that pairs one fixpoint's unfoldings, as
  `ArrowFuzz` does for transplants, needs the name; the rest ignore it. -/
  fixSizedNamed : [Incremental.CompareInput α] →
    String → (α → Nat) → G α β → (G α β → G α β) → G α β :=
    fun _ budget fallback body => fixSized budget fallback body

instance : HostSizedRecursion TraceArrow where
  fixSized _ _ body := TraceArrow.fix body

instance : HostSizedRecursion Incremental.Replay where
  fixSized budget fallback body :=
    Incremental.Replay.dispatch fun input =>
      (Incremental.Replay.iterate fallback (fun self => (body self).call) (budget input)).withInput input

/-- Select a continuation by its input and scope recursive calls. -/
class HostCalls (G : Type → Type → Type u) where
  dispatch : [Incremental.CompareInput α] → (α → G Unit β) → G α β
  call : G Unit β → G Unit β

instance : HostCalls TraceArrow where
  dispatch program := fun fuel path input => program input fuel path ()
  call := TraceArrow.call

instance : HostCalls Incremental.Replay where
  dispatch program := Incremental.Replay.dispatch program
  call body := Incremental.Replay.call body

namespace HostCalls

private def unfold [HostCalls G] [order : WellFoundedRelation α]
    (body : (input : α) → ((next : α) → order.rel next input → G Unit β) → G Unit β)
    (input : α) : G Unit β :=
  call (body input fun next _ => unfold body next)
termination_by input
decreasing_by assumption

/-- Recursive calls can depend on draws or use any well-founded relation.
The proof attached to each call replaces a caller-supplied depth bound. -/
def fixWellFounded [HostCalls G] [Incremental.CompareInput α]
    [order : WellFoundedRelation α]
    (body : (input : α) → ((next : α) → order.rel next input → G Unit β) → G Unit β) :
    G α β :=
  dispatch (unfold body)

end HostCalls

end Basalt.Structured

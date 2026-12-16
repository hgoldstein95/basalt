/-
Copyright (c) 2026 Harrison Goldstein. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Segev Elazar Mittelman
-/
module

/-!
# Address hints

Marks a generator can carry for an interpretation that addresses its choices: which recursion a
scope belongs to, and which arm of a choice it is. Every other interpretation ignores them.
-/

@[expose] public section

namespace Basalt

class AddressHints (G : Type → Type) where
  /-- `x` is one unfolding of the recursion named `name`. -/
  label : String → G α → G α
  /-- `x` is arm `arm` of a choice. -/
  arm : Nat → G α → G α

instance (priority := low) : AddressHints G where
  label _ x := x
  arm _ x := x

end Basalt

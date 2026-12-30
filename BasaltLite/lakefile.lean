import Lake
open Lake DSL

/-- The part of Basalt that needs no Mathlib, as a package of its own: a Lake dependency is a
package's, not a library's. It has no sources but its root module; the rest are Basalt's.

It must be named `basalt` and set the options Basalt does. Lake builds the package name and the
options into every module, and a project that reaches both packages otherwise fails with "could not
disambiguate the module". Dependents still require it as `BasaltLite`. -/
package basalt where
  version := v!"0.1.0"
  leanOptions := #[⟨`backward.proofsInPublic, true⟩]

require plausible from git "https://github.com/leanprover-community/plausible" @ "v4.35.0"

require splitmix from git "https://github.com/hgoldstein95/splitmix" @ "splitmix-0.3.0"

@[default_target]
lean_lib BasaltLite

/-- Basalt's own sources. Not a default target: only what `BasaltLite` imports is built. -/
lean_lib Basalt where
  srcDir := ".."

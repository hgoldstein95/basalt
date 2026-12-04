import Lake
open Lake DSL

/-- Whether this is a fuzz build. A fuzz build lives in its own build directory, so its instrumented
objects and an ordinary build's never overwrite each other, and switching between them rebuilds
neither. -/
def fuzz : Bool := (get_config? fuzz).isSome

package basalt where
  version := v!"0.1.0"
  -- TODO: Remove this if/when the Lean folks fix the way arguments get abstracted in
  -- `partial_fixpoint`s with modules.
  leanOptions := #[⟨`backward.proofsInPublic, true⟩]
  buildDir := if fuzz then ".lake" / "build-fuzz" else defaultBuildDir

require "leanprover-community" / mathlib @ git "v4.36.0"

require splitmix from git "https://github.com/hgoldstein95/splitmix" @ "splitmix-0.3.0"

/-- `FUZZ_SANCOV_IGNORELIST` (set by `fuzz-run/build.sh` to a copy named by its contents): functions
left uninstrumented, so that generator code is not libFuzzer's signal (fuzz-run/README.md, "Keeping
generator code out of the signal"). A downstream lakefile passes it on the same way. -/
def ignorelistArgs : Array String :=
  match run_io (IO.getEnv "FUZZ_SANCOV_IGNORELIST") with
  | some f => #[s!"-fsanitize-coverage-ignorelist={f}"]
  | none => #[]

/-- SanitizerCoverage for `basalt-fuzz`: on only under `lake -R -Kfuzz=1`, which
`fuzz-run/build.sh` passes, and off otherwise.

It cannot be on unconditionally. Lake compiles a library's C with that library's `moreLeancArgs`
whenever an executable links its modules, and every executable that imports `Basalt` links some of
them. An instrumented `Basalt` therefore reaches every downstream executable, which then fails to
link: nothing but `basalt-fuzz` supplies the libFuzzer runtime that defines `__sanitizer_cov_*`.
`-K` options are the root package's alone, so a package that requires Basalt gets `fuzz` only by
asking for it: ``require basalt … with NameMap.empty.insert `fuzz "true"``. -/
def fuzzLeancArgs : Array String :=
  if fuzz then #["-O1", "-fsanitize=fuzzer-no-link"] ++ ignorelistArgs else #[]

/-- `Basalt`'s own flags, without `trace-cmp`: its comparisons (cursors, ranges) are never a target's,
and only crowd the tables of compared values that `--cmp` and libFuzzer plant from (measured,
fuzz-run/README.md, "Planting compared values"). -/
def basaltLeancArgs : Array String :=
  if fuzzLeancArgs.isEmpty then #[] else fuzzLeancArgs.push "-fno-sanitize-coverage=trace-cmp"

/-- The fuzz targets' and the executable root's flags: `-include` makes their Lean `Nat` comparisons
visible to `--cmp` (`Basalt/Fuzz/nat_hook.h`, by its absolute path: the compiler runs in the root
package's directory, which is not this one when Basalt is a dependency). Not in `Basalt`: its own
comparisons (cursors, loop bounds) only crowd `--cmp`'s table, and leaving them out is 9% faster with
the needles found no later. -/
def targetLeancArgs : Array String :=
  if fuzzLeancArgs.isEmpty then #[]
  else fuzzLeancArgs ++ #["-include", (__dir__ / "Basalt" / "Fuzz" / "nat_hook.h").toString]

/-
Under `-Kfuzz`, `-fsanitize=fuzzer-no-link` here is *not* about fuzzing Basalt: it is about what
libFuzzer can see of a generator's progress. Where a staged benchmark writes its guards itself
(`chain-n`), coverage of this library adds nothing; where progress means "the generator's loop ran
one more iteration" (`long-n`), the edges that distinguish iteration depth are in `Fuzz/` and
`Combinators.lean`, and dropping the flag here costs `long-16` a third of its success rate at a
fixed budget and `long-64` nearly two thirds of its own (measured, fuzz-run/README.md). The cost is
25% throughput, paid only by `basalt-fuzz`.
-/
@[default_target]
lean_lib Basalt where
  globs := #[.andSubmodules `Basalt]
  moreLeancArgs := basaltLeancArgs

@[default_target]
lean_lib BasaltExamples where
  globs := #[.submodules `BasaltExamples]

@[default_target]
lean_lib BasaltTest where
  globs := #[.submodules `BasaltTest]

/-
The code `basalt-fuzz` fuzzes: generators, properties, and the buggy operations under test.
Together with `Basalt` above and the executable root below, this is the instrumented set — every
first-party module in the link closure; `fuzz-run/build.sh` asserts each object carries the sancov
section.

These modules must not be matched by any other library's globs. Lake resolves a module claimed by
two libraries to one of their configurations silently, and an uninstrumented `BasaltFuzz` still
builds a fuzzer that runs and finds shallow bugs.

A default target, which costs `lake build` only elaboration: `moreLeancArgs` applies when something
asks for these modules' C objects, and only the executable does. Dropping it from the default
targets would stop type-checking `Staged`, which nothing else imports.
-/
@[default_target]
lean_lib BasaltFuzz where
  globs := #[.submodules `BasaltFuzz]
  moreLeancArgs := targetLeancArgs

/-
The opt-in fuzzing executable, never built by `lake build` and reached only through
`fuzz-run/build.sh`, which writes the `link.rsp` naming this platform's libFuzzer runtime and builds
with `-Kfuzz`. The root is instrumented for a reason of its own: Lean specializes each generator and
property into the module that registers them, so `BasaltFuzzMain` holds their live code and the
generic copies left in `Basalt/Combinators.lean` are dead. `-O1` matches the libraries so the whole
instrumented set is compiled alike — edge granularity is an artifact of inlining, so a split
optimization level would make its halves incomparable.
-/
lean_exe «basalt-fuzz» where
  root := `BasaltFuzzMain
  moreLeancArgs := targetLeancArgs
  moreLinkArgs := #["@fuzz-run/obj/link.rsp"]

#!/usr/bin/env bash
# Copyright (c) 2026 Harrison Goldstein. All rights reserved.
# Released under MIT license as described in the file LICENSE.
# Authors: Michael Hicks

# Build the opt-in `basalt-fuzz` executable. Lake owns the module closure, the SanitizerCoverage
# scope (`fuzzLeancArgs` in lakefile.lean, on under `-Kfuzz`), and the link; this
# script owns what Lake's declarative config cannot express — detecting this platform's libFuzzer
# runtime and C++ runtime, compiling the C bridge, and asserting the properties a wrong answer would
# otherwise degrade silently. Lean owns `main`, which calls Fuzz.go -> libFuzzer's driver. See
# fuzz-run/README.md.
#
# Portable across macOS (arm64) and Linux; everything platform-specific is detected below, and each
# detection can be overridden by the environment variable named in its block. `fuzz-run/env.sh`, if
# present, is sourced first — that is the place for per-machine overrides (it is git-ignored).
#
# This is NOT part of `lake build`. Usage:  fuzz-run/build.sh   then   ./fuzz-run/basalt-fuzz <prop>
#
# Another package's fuzz executable (one that requires Basalt and has its own `lean_exe`, linking
# `@fuzz-run/obj/link.rsp` as Basalt's does) is built by running this script with
#   FUZZ_PKG       that package's root (default: this repository);
#   FUZZ_EXE       its executable's name (default: basalt-fuzz);
#   FUZZ_EXTRA_C   C sources of its own to link, relative to FUZZ_PKG;
#   FUZZ_UNDER_TEST  the dependency packages that are code under test and so must be instrumented
#                  (each a package name, or a path dependency's directory, e.g. `..`),
#                  by flags in their own lakefiles. Basalt is never one (its code is the
#                  generators'); a package depending on it requires it with the option on, for its
#                  `-O1` and the `nat_hook.h` path: `with NameMap.empty.insert `fuzz "1"`.
#   FUZZ_ROOT      its executable's root module, when the script cannot read it off lakefile.lean.
#   FUZZ_SANCOV_IGNORELIST  a SanitizerCoverage ignore list (`fun:` globs, one per line) of more
#                  code to leave uninstrumented, beside the generator code fuzz-run/ignorelist.lean
#                  finds, so that libFuzzer's feedback comes from the code under test. Lakefiles pass
#                  it to clang (`lakefile.lean`, and see fuzz-run/README.md, "Keeping generator code
#                  out of the signal"). The functions left out are listed in fuzz-run/obj/ignored.txt.
#   FUZZ_ALLOW_MATHLIB=1  lets another package's executable link Mathlib (uninstrumented, as any
#                  dependency), for generators that bring their proofs' imports with them.
set -euo pipefail
# `-P` resolves symlinks so the roots match the physical paths Lake writes into the link response file
# (e.g. a `/home` → `/local/home` symlink would otherwise misclassify every object in the scope check).
BASALT=$(cd "$(dirname "$0")/.." && pwd -P)
ROOT=$(cd "${FUZZ_PKG:-$BASALT}" && pwd -P)
FUZZ_EXE=${FUZZ_EXE:-basalt-fuzz}
FUZZ_UNDER_TEST=${FUZZ_UNDER_TEST:-}
cd "$ROOT"
# Basalt's targets force-include `nat_hook.h` (lakefile.lean), which makes Lean `Nat` comparisons reach
# `--cmp`; another package's targets or code under test can add `-include "$BASALT_NAT_HOOK"` to their
# own flags when the variable is set.
export BASALT_NAT_HOOK="$BASALT/Basalt/Fuzz/nat_hook.h"

# shellcheck source=/dev/null   # optional and git-ignored; nothing to follow
if [ -f "$ROOT/fuzz-run/env.sh" ]; then . "$ROOT/fuzz-run/env.sh"
elif [ -f "$BASALT/fuzz-run/env.sh" ]; then . "$BASALT/fuzz-run/env.sh"; fi

OUT="$ROOT/fuzz-run/obj"; mkdir -p "$OUT"

# Where the build lands: `.lake/build-fuzz` for Basalt's own (its lakefile moves a fuzz build there),
# or the root package's build directory, which is its own lakefile's to choose. Found after the build.
BUILD_DIRS=("$ROOT/.lake/build-fuzz" "$ROOT/.lake/build")

die() { echo "== $* ==" >&2; exit 1; }

# Generator code is always left out: fuzz-run/ignorelist.lean lists it, function by function, from
# the compiled declarations of the executable's root module and its imports, so those are built
# (oleans only) first. The root is the `root :=` of the executable's `lean_exe` in lakefile.lean,
# Lake's default (its name) when there is none, or `FUZZ_ROOT`.
exe_root() {
  [ -f lakefile.lean ] || return 0
  awk -v exe="$FUZZ_EXE" '
    /^lean_exe[[:space:]]/ { n = $2; gsub(/«|»|"/, "", n); cur = (n == exe); next }
    /^[^[:space:]-]/ { cur = 0 }
    cur && /^[[:space:]]+root[[:space:]]*:=/ { sub(/^[^`]*`/, ""); sub(/[[:space:]].*$/, ""); print; exit }
  ' lakefile.lean
}
FUZZ_ROOT=${FUZZ_ROOT:-$(exe_root)}
FUZZ_ROOT=${FUZZ_ROOT:-$FUZZ_EXE}
trap 'lake -R env true >/dev/null 2>&1 || true' EXIT   # see `lake build` below
echo "== generator ignore list (from $FUZZ_ROOT) =="
lake -R -Kfuzz=1 build "+$FUZZ_ROOT" > "$OUT/ignorelist.log" 2>&1 || {
  tail -n 20 "$OUT/ignorelist.log" >&2; die "lake build +$FUZZ_ROOT FAILED"; }
# Lean's search path resolves a module by the first entry holding its root, so a root that two
# packages share (a library's `Foo` and its client's `Foo.Client`) hides one package's modules; such
# roots are given to `lean` as one tree of links, ahead of the rest.
FARM="$OUT/leanpath"; rm -rf "$FARM"; mkdir -p "$FARM"
link_tree() {            # link every file under $1 into the same place under $2, keeping existing ones
  (cd "$1" && find . -type d) | while IFS= read -r x; do mkdir -p "$2/$x"; done
  (cd "$1" && find . ! -type d) | while IFS= read -r x; do [ -e "$2/$x" ] || ln -s "$1/${x#./}" "$2/$x"; done
}
IFS=: read -r -a LPS <<< "$(lake -R -Kfuzz=1 env printenv LEAN_PATH)"
for r in $(for d in "${LPS[@]}"; do [ -d "$d" ] && for e in "$d"/*/; do basename "$e"; done; done |
           sort | uniq -d); do
  for d in "${LPS[@]}"; do
    [ -d "$d/$r" ] && link_tree "$d/$r" "$FARM/$r"
    for f in "$d/$r".*; do [ -e "$f" ] && [ ! -e "$FARM/${f##*/}" ] && ln -s "$f" "$FARM/"; done
  done
done
# shellcheck disable=SC2016   # the inner `sh` expands them, after `lake env` sets LEAN_PATH
FARM="$FARM" lake -R -Kfuzz=1 env sh -c 'LEAN_PATH="$FARM:$LEAN_PATH" exec lean --run "$@"' lean \
    "$BASALT/fuzz-run/ignorelist.lean" "$FUZZ_ROOT" \
    > "$OUT/generators.ignore" 2>> "$OUT/ignorelist.log" || {   # `lean` reports on stdout
  tail -n 20 "$OUT/ignorelist.log" >&2; tail -n 20 "$OUT/generators.ignore" >&2
  die "fuzz-run/ignorelist.lean FAILED"; }

# The caller's list, if any, is checked and added. Only `fun:` entries are accepted, since the scope
# check below verifies by function name; and LLVM reads them as globs, in which `?`, `[...]`, `{...}`
# and `\` are also special, so only `*` is accepted as a wildcard, for the check to match exactly
# what the compiler excluded. `on_list <list>` keeps the names on stdin that the list matches.
on_list() {
  local names re; names=$(cat)
  re=$(sed -n 's/^fun:\(.*\*.*\)$/\1/p' "$1" | sed 's/[.^$+()|]/\\&/g; s/\*/.*/g' | paste -sd'|' -)
  { printf '%s\n' "$names" | grep -Fx -f <(sed -n 's/^fun:\([^*]*\)$/\1/p' "$1") || true
    [ -z "$re" ] || printf '%s\n' "$names" | grep -E "^($re)$" || true; } | sort -u
}
USER_IGNORELIST=${FUZZ_SANCOV_IGNORELIST:-}
if [ -n "$USER_IGNORELIST" ]; then
  [ -f "$USER_IGNORELIST" ] || die "FUZZ_SANCOV_IGNORELIST: no file $USER_IGNORELIST"
  if grep -vE '^[[:space:]]*(#|$)|^fun:' "$USER_IGNORELIST" >/dev/null; then
    die "FUZZ_SANCOV_IGNORELIST: only fun: entries are supported (got: $(grep -vE '^[[:space:]]*(#|$)|^fun:' "$USER_IGNORELIST" | head -1))"
  fi
  if sed -n 's/^fun://p' "$USER_IGNORELIST" | grep -q '[][?{}\\]'; then
    die "FUZZ_SANCOV_IGNORELIST: only * is supported as a wildcard (got: $(sed -n 's/^fun://p' "$USER_IGNORELIST" | grep '[][?{}\\]' | head -1))"
  fi
fi
# Compiled from a copy named by its contents: Lake's trace records the flag, not the file it names,
# so an edited list under the same path would leave objects compiled against the old one.
cat "$OUT/generators.ignore" ${USER_IGNORELIST:+"$USER_IGNORELIST"} > "$OUT/ignorelist-merged.txt"
sum=$(sha256sum "$OUT/ignorelist-merged.txt" | cut -c1-16)
mv "$OUT/ignorelist-merged.txt" "$OUT/ignorelist-$sum.txt"
export FUZZ_SANCOV_IGNORELIST="$OUT/ignorelist-$sum.txt"

# ---------------------------------------------------------------------------------------------
# Platform detection
# ---------------------------------------------------------------------------------------------
# `leanc` is the C compile/link driver throughout: it already knows the Lean toolchain's include
# path, clang resource headers, sysroot, and library rpaths, so using it in place of a raw `clang`
# invocation is what removes the hand-supplied paths this script used to carry. Override with CC.
: "${CC:=leanc}"
TC=$(lean --print-prefix)
UNAME=$(uname -s)

# Extra include flags for compiling `native.c`. Lean's emitted IR needs only Lean's own sysroot,
# but the bridge includes <string.h>/<stdlib.h>, and `leanc`'s vendored clang sets `-isysroot` to
# the Lean toolchain (which has no libc headers) and suppresses the platform default, so those
# headers are not found unless fed in: the SDK's include dir on macOS, `/usr/include` on Linux.
# (The Amazon Linux 2 box did not need this because its LEAN_CC wrapper drove the *system* clang,
# whose default sysroot already carries /usr/include; a modern distro's leanc uses the vendored
# clang and does need it.) Override with BRIDGE_INCLUDES.
if [ -z "${BRIDGE_INCLUDES+x}" ]; then
  if [ "$UNAME" = "Darwin" ]; then
    BRIDGE_INCLUDES="-isystem $(xcrun --show-sdk-path)/usr/include"
  else
    BRIDGE_INCLUDES="-isystem /usr/include"
    # Debian/Ubuntu multiarch puts the arch-specific libc headers (e.g. `bits/libc-header-start.h`,
    # which `<stdint.h>` pulls in) under `/usr/include/<triple>`, not `/usr/include/bits`. So on
    # Ubuntu `-isystem /usr/include` alone fails with "bits/libc-header-start.h file not found".
    # `gcc -print-multiarch` names that triple (empty on Fedora/Amazon Linux, whose /usr/include is
    # self-contained), making this a no-op there. Override the whole thing with BRIDGE_INCLUDES.
    ma=$(gcc -print-multiarch 2>/dev/null || true)
    [ -n "$ma" ] && [ -d "/usr/include/$ma" ] && BRIDGE_INCLUDES="$BRIDGE_INCLUDES -isystem /usr/include/$ma"
  fi
fi
: "${BRIDGE_INCLUDES:=}"

# The libFuzzer runtime to link. Preference order:
#   1. FUZZER_LIB_FLAGS from the environment / env.sh (an explicit choice wins).
#   2. A toolchain `libclang_rt.fuzzer_no_main*.a` whose clang major MATCHES the instrumenting clang.
#   3. fuzz-run/vendor/libFuzzerNoMain.a, built from compiler-rt source by ./get-libfuzzer.sh, pinned
#      to Lean's clang major — so it is version-matched too (macOS; and any Linux whose only system
#      runtime is a different clang, e.g. `ubuntu-latest`).
#   4. Last resort: a version-*mismatched* system runtime, with a warning (see below).
# `fuzzer_no_main` (not `fuzzer`) is required: we provide LLVMFuzzerTestOneInput and call the driver
# ourselves from Lean's `main`.
#
# Why the major must match: the runtime implements the SanitizerCoverage ABI that the instrumenting
# clang emits calls against. That ABI is broadly stable, but a large skew can leave an
# instrumented-but-uninstrumented-feeling binary — it links and runs, and shallow bugs still fail,
# yet coverage never reaches the runtime (fuzz-run/README.md, "Platforms"). Matching the major closes
# that gap by construction rather than by trusting cross-version stability.
if [ -z "${FUZZER_LIB_FLAGS+x}" ]; then
  arch=$(uname -m)
  # The major of the clang `leanc` actually drives — via `$CC`, so it honors LEAN_CC (on the Amazon
  # Linux 2 box this is the system clang 11, not Lean's vendored one). $CC emits __clang_major__.
  instr_major=$(echo | $CC -dM -E - 2>/dev/null | sed -n 's/^#define __clang_major__ \([0-9][0-9]*\).*/\1/p')

  # Two runtime-dir layouts coexist: the legacy `.../lib/linux/libclang_rt.fuzzer_no_main-<arch>.a`
  # (clang <= 13, the Amazon Linux 2 box) and the per-target-triple
  # `.../lib/<triple>/libclang_rt.fuzzer_no_main.a` (clang >= 14, e.g. Amazon Linux 2023's
  # `/usr/lib/clang/22/lib/x86_64-amazon-linux-gnu/`). Search both under every prefix; the `-d`
  # guard below skips the non-directory expansions. `matched` takes the first archive whose clang
  # major equals the instrumenting one; `any_host` remembers the first host-arch archive of any
  # version, used only as a last resort.
  matched=""; any_host=""
  for d in ${FUZZER_LIB_SEARCH:-} \
           "$TC"/lib/clang/*/lib/linux "$TC"/lib/clang/*/lib/* \
           /usr/lib64/clang/*/lib/linux /usr/lib/clang/*/lib/linux \
           /usr/lib64/clang/*/lib/* /usr/lib/clang/*/lib/* \
           /usr/lib/llvm-*/lib/clang/*/lib/linux /usr/lib/llvm-*/lib/clang/*/lib/*; do
    [ -d "$d" ] || continue
    # Only the *host-arch* archive: the unsuffixed name (per-triple dirs encode the arch in the dir)
    # or the `-<arch>` legacy name. A bare `*.a` glob would also match the 32-bit `-i386` sibling
    # that ships alongside on Debian/Ubuntu and pick it by enumeration order — a 32-bit runtime then
    # fails to link into the 64-bit executable.
    for a in "$d/libclang_rt.fuzzer_no_main.a" "$d/libclang_rt.fuzzer_no_main-$arch.a"; do
      [ -f "$a" ] || continue
      [ -n "$any_host" ] || any_host="$a"
      amaj=$(printf '%s' "$a" | sed -n 's#.*/clang/\([0-9][0-9]*\).*#\1#p')
      if [ -n "$instr_major" ] && [ "$amaj" = "$instr_major" ]; then matched="$a"; break 2; fi
    done
  done

  if [ -n "$matched" ]; then
    FUZZER_LIB_FLAGS="$matched"
  elif [ -f "$BASALT/fuzz-run/vendor/libFuzzerNoMain.a" ] || FUZZ_LLVM_MAJOR="$instr_major" "$BASALT/fuzz-run/get-libfuzzer.sh"; then
    # No version-matched system runtime — build one from source (get-libfuzzer.sh targets Lean's clang
    # major, so the archive is matched and skew-free). Preferred over the mismatched `any_host`.
    FUZZER_LIB_FLAGS="$BASALT/fuzz-run/vendor/libFuzzerNoMain.a"
  elif [ -n "$any_host" ]; then
    echo "== WARNING: no libFuzzer runtime matches the instrumenting clang ${instr_major:-?} and none"
    echo "==          could be built from source; falling back to $any_host. If chain-n coverage is"
    echo "==          degraded, this skew is why — install a matching compiler-rt or set FUZZER_LIB_FLAGS. =="
    FUZZER_LIB_FLAGS="$any_host"
  else
    echo "no libFuzzer runtime found and none could be built" >&2; exit 1
  fi
fi

# The C++ runtime libFuzzer itself needs: libc++ on macOS, GNU libstdc++ with a toolchain-provided
# runtime on Linux (its symbols are the `__cxx11` GNU ABI). Two Linux wrinkles, both worked around
# by naming the newest libstdc++.so by *full path*:
#   - A bare `-lstdc++` is silently dropped: leanc's vendored clang already appends `-lc++`, so lld
#     never links a second C++ runtime by `-l`, and the archive's std:: symbols stay undefined.
#     A `.so` given by path is an unconditional input and always contributes its symbols.
#   - The runtime is built by a recent clang against a recent libstdc++, so an older one leaves
#     undefined symbols (gcc 11's lacks `std::__glibcxx_assert_fail`, added in gcc 12). Newer
#     libstdc++ is ABI-forward-compatible, so the newest installed is always the safe choice — the
#     same one the system clang that built the runtime would pick.
# Override with CXXLIB_FLAGS (Appendix A's Amazon Linux 2 box pins its own -L/-lstdc++).
if [ -z "${CXXLIB_FLAGS+x}" ]; then
  if [ "$UNAME" = "Darwin" ]; then
    CXXLIB_FLAGS="-lc++"
  else
    newest_libstdcxx=$(for so in /usr/lib/gcc/*/*/libstdc++.so; do
                         [ -f "$so" ] || continue
                         [[ $so == */32/* ]] || printf '%s\n' "$so"
                       done | sort -V | tail -1)
    CXXLIB_FLAGS="${newest_libstdcxx:--lstdc++}"
  fi
fi

# libFuzzer looks the custom mutator up by name at startup — `dlsym(RTLD_DEFAULT, …)` on Darwin, a
# weak reference on Linux — so nothing in the link *references* it and it must be kept and exported
# explicitly. The check after the link is what catches a spelling that stops doing that.
if [ "$UNAME" = "Darwin" ]; then
  EXPORT_FLAGS="-Wl,-exported_symbol,_LLVMFuzzerCustomMutator"
else
  EXPORT_FLAGS="-Wl,--export-dynamic"
fi

# `--cmp` reads the instrumented code's comparison operands by wrapping the runtime's `trace-cmp` hooks
# (Basalt/Fuzz/native.c), which needs GNU ld's `--wrap`; without it (macOS) only the harvested
# literals are planted.
if [ "$UNAME" = "Darwin" ]; then
  CMP_WRAP_DEFINE=""; WRAP_FLAGS=""
else
  CMP_WRAP_DEFINE="-DBASALT_CMP_WRAP"
  WRAP_FLAGS=""
  for h in cmp8 const_cmp8 cmp4 const_cmp4; do
    WRAP_FLAGS="$WRAP_FLAGS -Wl,--wrap=__sanitizer_cov_trace_$h"
  done
fi

# Which driver symbol the bridge calls. LLVM >= 12 has the stable C entry `LLVMFuzzerRunDriver`;
# clang 11 and earlier expose only the mangled `fuzzer::FuzzerDriver`. Probe the archive rather
# than parsing a version, since the archive is the thing that must contain the symbol.
if [ -z "${DRIVER_DEFINE+x}" ]; then
  DRIVER_DEFINE=""
  # shellcheck disable=SC2086   # a flag string: the split into words is the point
  probe=$(printf '%s\n' $FUZZER_LIB_FLAGS | grep -E '\.a$' | head -1 || true)
  if [ -n "$probe" ] && [ -f "$probe" ]; then
    # `grep -c`, not `grep -q`: `-q` exits at the first match, so `nm` dies of SIGPIPE and
    # `set -o pipefail` reports 141 for a *successful* probe — which selected the legacy driver on
    # a toolchain that has the modern entry.
    hits=$(nm "$probe" 2>/dev/null | grep -c 'LLVMFuzzerRunDriver' || true)
    if [ "${hits:-0}" -eq 0 ]; then DRIVER_DEFINE="-DBASALT_FUZZ_LEGACY_DRIVER"; fi
  fi
fi

echo "== platform: $UNAME; cc: $CC; runtime: $FUZZER_LIB_FLAGS ${DRIVER_DEFINE:+(legacy driver)} =="

# ---------------------------------------------------------------------------------------------
echo "== compile the C bridge =="
# shellcheck disable=SC2086   # flag strings: the split into words is the point
$CC -O1 $BRIDGE_INCLUDES $DRIVER_DEFINE $CMP_WRAP_DEFINE -c "$BASALT/Basalt/Fuzz/native.c" -o "$OUT/native.o"
EXTRA_OBJS=("$OUT/native.o")
for c in ${FUZZ_EXTRA_C:-}; do
  o="$OUT/$(basename "${c%.c}").o"
  # shellcheck disable=SC2086   # a flag string: the split into words is the point
  $CC -O1 $BRIDGE_INCLUDES -c "$c" -o "$o"
  EXTRA_OBJS+=("$o")
done

# On glibc >= 2.38 (Ubuntu 24.04, etc.) the runtime references `__isoc23_strtol`/`_strtoul` that
# leanc's older-baseline libc does not export; this shim supplies them (fuzz-run/isoc23_compat.c).
# Linux-only: its `__asm__` symbol labels assume no leading underscore, and glibc's redirect is what
# it targets. Inert where those symbols already resolve (its defs are weak).
if [ "$UNAME" != "Darwin" ]; then
  $CC -O1 -c "$BASALT/fuzz-run/isoc23_compat.c" -o "$OUT/isoc23_compat.o"
  EXTRA_OBJS+=("$OUT/isoc23_compat.o")
fi

# Everything the link needs beyond the Lean closure, handed to Lake through the one static
# `moreLinkArgs` entry in lakefile.lean. A clang response file is one argument per line; the quoting
# is what survives a path containing a space.
#
# `-fsanitize=fuzzer-no-link` is deliberately absent: it is a *compile-time* instrumentation flag,
# and at link time it also pulls in a ubsan dylib that Lean's vendored clang does not ship (the link
# fails with "cannot open ... libclang_rt.ubsan_osx_dynamic.dylib"). The runtime archive supplies
# every symbol the link actually needs.
echo "== write link.rsp =="
: > "$OUT/link.rsp"
# shellcheck disable=SC2086   # flag strings: the split into words is the point
for a in "${EXTRA_OBJS[@]}" $FUZZER_LIB_FLAGS $CXXLIB_FLAGS $EXPORT_FLAGS $WRAP_FLAGS; do
  printf '"%s"\n' "$a" >> "$OUT/link.rsp"
done

# Lake hashes `moreLinkArgs` as the literal string `@fuzz-run/obj/link.rsp`, not the file's contents,
# so editing the response file alone leaves the previous binary reported as up to date. Deleting the
# output is what forces the relink; a rebuild after switching `FUZZER_LIB_FLAGS` otherwise silently
# keeps the old runtime.
#
# `-Kfuzz=1` turns the instrumentation on, and for Basalt's own build moves it to `.lake/build-fuzz`
# (lakefile.lean, `fuzz`). Lake reads `-K` options only when it elaborates the lakefile, and otherwise
# reuses the configuration it cached, so `-R` is what makes the option take effect, and the trap
# reconfigures back out on exit: left in the cache, it would make every later `lake` command here,
# the editor's included, a fuzz build. `-K` options are the root package's alone, so another package's
# executable (`FUZZ_PKG`) turns the option on for Basalt in its `require`.
echo "== lake build $FUZZ_EXE =="
for d in "${BUILD_DIRS[@]}"; do rm -f "$d/bin/$FUZZ_EXE"; done
rm -f "fuzz-run/$FUZZ_EXE"
# shellcheck disable=SC2086   # a target list: the split into words is the point
lake -R -Kfuzz=1 build "$FUZZ_EXE" ${EXTRA_LAKE_TARGETS:-} > "$OUT/link.log" 2>&1 || {
  grep -viE 'unused|-Wl' "$OUT/link.log" >&2 || true
  die "lake build FAILED (runtime: $FUZZER_LIB_FLAGS; cxxlib: $CXXLIB_FLAGS)"
}
grep -viE 'unused|-Wl|^✔|^info:' "$OUT/link.log" || true
BUILD=
for d in "${BUILD_DIRS[@]}"; do [ -x "$d/bin/$FUZZ_EXE" ] && { BUILD=$d; break; }; done
[ -n "$BUILD" ] || die "lake reported success but produced no binary"
EXE="$BUILD/bin/$FUZZ_EXE"
IR="$BUILD/ir"

# ---------------------------------------------------------------------------------------------
# Post-conditions. Each of these three is a property whose violation leaves a *working* fuzzer that
# searches badly, so none of them shows up as a build error on its own.
# ---------------------------------------------------------------------------------------------

# The response file Lake writes for its own link names every object it linked, dependency packages
# included, so it is the ground truth for what got in — both checks below read it rather than the
# `ir/` tree, which also holds objects left behind by renamed modules that are in no link at all.
LAKE_RSP="$BUILD/bin/$FUZZ_EXE.rsp"
[ -f "$LAKE_RSP" ] || die "lake wrote no link response file: cannot verify the closure"

# Mathlib in the link closure. Previously an accidental umbrella import failed the link and so
# fenced itself; now that Lake derives the closure it would simply build Mathlib into the fuzzer.
if grep -qi 'packages/mathlib' "$LAKE_RSP"; then
  if [ -z "${FUZZ_ALLOW_MATHLIB:-}" ]; then
    die "Mathlib entered the fuzz link closure: import the narrowest module, not an umbrella"
  elif [ "$ROOT" = "$BASALT" ]; then
    die "FUZZ_ALLOW_MATHLIB is for another package's executable: basalt-fuzz must stay Mathlib-free"
  fi
  echo "== Mathlib linked (FUZZ_ALLOW_MATHLIB): uninstrumented, as any dependency =="
fi

# The instrumentation scope, asserted in both directions: every first-party object carries
# SanitizerCoverage (the `Basalt` and `BasaltFuzz` libraries and the executable root, per
# `fuzzLeancArgs` in lakefile.lean), and no dependency object does — Plausible's and SplitMix's code
# is the `--backend=plausible`/`io` PRNG rather than code under test, and coverage over a PRNG's
# mixing steps is noise in the feedback. A module claimed by two libraries' globs, or a
# `moreLeancArgs` dropped from one of them, yields a fuzzer that still runs and still finds the
# shallow `bst-buggy-*` bugs; what it loses is measured in fuzz-run/README.md, and only a staged
# benchmark would reveal it.
instrumented() { [ "$(nm -u "$1" 2>/dev/null | grep -c __sanitizer_cov_8bit_counters_init || true)" -gt 0 ]; }
# An entry of FUZZ_UNDER_TEST that is a directory (relative to FUZZ_PKG, or absolute) names a path
# dependency by where it is, whatever its directory is called; the root's own objects stay first-party.
UNDER_TEST_DIRS=()
for p in $FUZZ_UNDER_TEST; do
  case $p in /*) d=$p ;; *) d=$ROOT/$p ;; esac
  [ -d "$d" ] && UNDER_TEST_DIRS+=("$(cd "$d" && pwd -P)")
done
under_test() {           # a dependency that is code under test: its lakefile carries the coverage flags
  local p
  # A package dependency by its packages directory, a path dependency by its own directory's name.
  for p in $FUZZ_UNDER_TEST; do case $1 in */.lake/packages/"$p"/*|*/"$p"/.lake/*) return 0 ;; esac; done
  case $1 in "$ROOT"/*) return 1 ;; esac
  for p in ${UNDER_TEST_DIRS[@]+"${UNDER_TEST_DIRS[@]}"}; do case $1 in "$p"/*) return 0 ;; esac; done
  return 1
}
functions() {            # the text symbols an object defines, as clang names them
  # Mach-O prefixes every C symbol with `_`; ELF does not, so there a leading `_` is the name's own.
  if [ "$UNAME" = "Darwin" ]; then
    nm --defined-only "$1" 2>/dev/null | awk '$2 ~ /^[tTwW]$/ {print $3}' | sed 's/^_//'
  else
    nm --defined-only "$1" 2>/dev/null | awk '$2 ~ /^[tTwW]$/ {print $3}'
  fi
}
first_party=0
ignored_party=0
user_fns=0
: > "$OUT/ignored.txt"
while IFS= read -r o; do
  # Basalt's own code — the generators' and the interpretation's — is never a target's (lakefile.lean,
  # `basaltLeancArgs`), as a dependency or as the root.
  case $o in
    */ir/Basalt/*|*/ir/Basalt.c.o.export)
      ! instrumented "$o" || die "${o##*/ir/} is instrumented: Basalt's code is not a target's"
      continue ;;
  esac
  if under_test "$o"; then
    instrumented "$o" || die "${o##*/ir/} is not instrumented: it is code under test"
    continue
  fi
  # A dependency: in a packages directory (wherever that physically is), or outside the root (a path
  # dependency). Everything else is first-party.
  case $o in
    */.lake/packages/*) dep=1 ;;
    "$ROOT"/*)          dep=0 ;;
    *)                  dep=1 ;;
  esac
  if [ "$dep" = 1 ]; then
    ! instrumented "$o" || die "${o##*/ir/} is instrumented: coverage over a dependency's PRNG is noise"
    continue
  fi
  fns=$(functions "$o")
  left=$(printf '%s\n' "$fns" | on_list "$FUZZ_SANCOV_IGNORELIST")
  [ -z "$left" ] || printf '%s\n' "$left" >> "$OUT/ignored.txt"
  [ -z "$USER_IGNORELIST" ] || user_fns=$((user_fns + $(printf '%s\n' "$fns" | on_list "$USER_IGNORELIST" | grep -c . || true)))
  if ! instrumented "$o"; then
    # Uninstrumented first-party code is allowed only when the ignore list accounts for all of it.
    [ "$(printf '%s\n' "$fns" | grep -c .)" = "$(printf '%s\n' "$left" | grep -c .)" ] \
      || die "${o#"$IR"/} is not instrumented: check for overlapping library globs"
    ignored_party=$((ignored_party + 1)); continue
  fi
  first_party=$((first_party + 1))
done < <(grep -o '"[^"]*\.c\.o\.export"' "$LAKE_RSP" | tr -d '"')
# A list that names nothing in the link is a typo, and would leave its functions instrumented.
[ -z "$USER_IGNORELIST" ] || [ "$user_fns" -gt 0 ] || die "FUZZ_SANCOV_IGNORELIST matches no first-party function"
echo "== ignore list: $(grep -c . "$OUT/ignored.txt" || true) first-party functions left out ($ignored_party objects wholly; fuzz-run/obj/ignored.txt) =="
[ "$first_party" -gt 1 ] || die "only $first_party first-party object(s) linked: has the closure changed shape?"

# libFuzzer finds the custom mutator with `dlsym(RTLD_DEFAULT, ...)`, and a lookup that fails is
# silent: the campaign runs the default mutators and `--truncate` does nothing. Lake's link adds
# `-Wl,-dead_strip` on macOS, and nothing in the program references this symbol, so the export flag
# in link.rsp is the only thing keeping it. (`nm -g` lists dynamic externals; a hidden symbol shows
# as `private external`, which `grep` then misses.)
# `grep -q` would stop at the first match and SIGPIPE `nm`, which `pipefail` reports as a failure.
nm -g "$EXE" 2>/dev/null | grep 'T _\?LLVMFuzzerCustomMutator$' >/dev/null \
  || die "LLVMFuzzerCustomMutator is not exported: --truncate would silently do nothing"

# The committed entry point stays `fuzz-run/<exe>`, which every caller (CI, compare-*.sh) uses.
cp "$EXE" "fuzz-run/$FUZZ_EXE"

echo "== built: fuzz-run/$FUZZ_EXE =="

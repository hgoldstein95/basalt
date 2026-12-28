/-
Copyright (c) 2026 Harrison Goldstein. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Michael Hicks
-/
module

public import Basalt.Combinators
public import Basalt.PBT.Property

/-!
# A microbenchmark that separates the backends

A bug behind a chain of guards, synthetic so the depth is a knob, where `BasaltFuzz/BuggyBST.lean`'s
bugs are all shallow and every backend finds them quickly. A stage costs a specific byte value in
`propChain` and merely a byte in `propLong`, so one measures search and the other buffer length;
`fuzz-run/README.md` records both comparisons.
-/

@[expose] public section

namespace Staged

open Basalt.PBT RandomChoice

/-- The needle each stage must draw. Any fixed value in `[0, 255]` does; the point is that one draw
in 256 advances a stage. -/
abbrev needle : Nat := 7

/-- `n` guards in series: draw a byte, and stop early unless it is `needle`. Fails only when all `n`
draws hit, so a blind sampler needs them at once (`256⁻ⁿ`), while a coverage-guided one banks each
newly-reached guard as coverage and mutates onward from that input, paying roughly `n · 256`.

Do not drop the `break`: it nests the guards. Without it every input reaches every stage, so no
coverage distinguishes a partial match and the benchmark silently degrades to blind search. -/
def propChain [Gen G] (n : Nat) : PropM G Unit := do
  let mut ok := 0
  for _ in [0:n] do
    if (← generate (chooseNat 0 255)) == needle then ok := ok + 1 else break
  check (ok < n) s!"stages={ok} of {n}"

/-- The second value that ends `propLong`'s run at position `i`: a golden-ratio multiplicative hash
(`40503 ≈ 2¹⁶/φ`) scaled from its 16 bits into `[1, 3]`, which is aperiodic over the lengths we run.

It has to *vary* with the position, or one mutation ends the benchmark. A constant terminator leaves
every other byte value acceptable everywhere, so a single `InsertRepeatedBytes` of any acceptable byte
satisfies 128 positions at once — measured: `long-16` then failed in 4 runs. A terminator periodic in
`i` falls the same way to `CopyPart` of an aligned block. -/
def stopAt (i : Nat) : Nat := i * 40503 % 65536 * 3 / 65536 + 1

/-- A branch of its own for each position below 65, which `propLong` passes as it goes: where a
loop's progress is only how often its body ran, libFuzzer sees it in coarse buckets of hit counts
(1, 2, 3, 4–7, 8–15, …), so each length needs code of its own to be new coverage. The values are
arbitrary and distinct, so that no branch can be merged with another. -/
def reach : Nat → Nat
  | 0 => 12346
  | 1 => 440145
  | 2 => 867944
  | 3 => 295740
  | 4 => 723539
  | 5 => 151335
  | 6 => 579134
  | 7 => 6930
  | 8 => 434729
  | 9 => 862528
  | 10 => 290324
  | 11 => 718123
  | 12 => 145919
  | 13 => 573718
  | 14 => 1514
  | 15 => 429313
  | 16 => 857112
  | 17 => 284908
  | 18 => 712707
  | 19 => 140503
  | 20 => 568302
  | 21 => 996101
  | 22 => 423897
  | 23 => 851696
  | 24 => 279492
  | 25 => 707291
  | 26 => 135087
  | 27 => 562886
  | 28 => 990685
  | 29 => 418481
  | 30 => 846280
  | 31 => 274076
  | 32 => 701875
  | 33 => 129671
  | 34 => 557470
  | 35 => 985269
  | 36 => 413065
  | 37 => 840864
  | 38 => 268660
  | 39 => 696459
  | 40 => 124255
  | 41 => 552054
  | 42 => 979853
  | 43 => 407649
  | 44 => 835448
  | 45 => 263244
  | 46 => 691043
  | 47 => 118839
  | 48 => 546638
  | 49 => 974437
  | 50 => 402233
  | 51 => 830032
  | 52 => 257828
  | 53 => 685627
  | 54 => 113423
  | 55 => 541222
  | 56 => 969021
  | 57 => 396817
  | 58 => 824616
  | 59 => 252412
  | 60 => 680211
  | 61 => 108007
  | 62 => 535806
  | 63 => 963605
  | 64 => 391401
  | _ => 0

/-- Build a run of elements, ending it at a terminator (`0` or `stopAt i`, so half the draws), and
fail on reaching `n` of them. The mirror image of `propChain`: there a position needs one *specific*
byte value out of 256, here it needs one of two out of four, so per-byte correctness is cheap and the
cost that remains is *having* `n` bytes to draw from.

Zero-extension is what makes it a clean measurement of length, and why `0` terminates at every
position rather than only where the hash says so. Past the end of the buffer every draw is `0`, so a
starved run ends exactly at the end of its buffer and reports a deficit of precisely one byte: "one
more element would have been possible". `len` is therefore bounded by the buffer size, and a blind
sampler needs `2⁻ⁿ` on top of a buffer that long. -/
def propLong [Gen G] (n : Nat) : PropM G Unit := do
  let mut len := 0
  let mut seen := 0
  for i in [0:n] do
    let d ← generate (chooseNat 0 3)
    if d == 0 || d == stopAt i then break else
      len := len + 1
      seen := seen + reach i
  check (len < n) s!"length={len} of {n} ({seen})"

/-- A 32-bit magic value behind an equality, `n` of them in series: a blind sampler needs `2⁻³²` per
stage, and coverage alone cannot help within one, since no branch separates a near miss. Only a
fuzzer that plants the compared constant in a draw finds it (`--cmp`, `fuzz-run/README.md`). -/
def propNeedle [Gen G] (n : Nat) : PropM G Unit := do
  let mut ok := 0
  for i in [0:n] do
    if (← generate (chooseNat 0 4294967295)) == 0xDEADBEEF + i then ok := ok + 1 else break
  check (ok < n) s!"stages={ok} of {n}"

end Staged

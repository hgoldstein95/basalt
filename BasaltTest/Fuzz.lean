/-
Copyright (c) 2026 Harrison Goldstein. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Michael Hicks
-/
module

public import Basalt.Combinators
public import Basalt.Fuzz.Runner
public import Basalt.Fuzz.SampleLog
meta import Basalt.Fuzz.Runner
public import BasaltExamples.BST
meta import BasaltExamples.BST
public import Basalt.Fuzz.Literals
public import BasaltFuzz.BuggyBST
public import BasaltFuzz.Staged

/-!
# `FuzzGen` regression tests

Deterministic checks of the byte → choice mapping, run purely (no fuzzer): `runOne` on fixed byte
arrays must produce fixed outcomes. Pins the contract that a corpus byte maps to a specific choice.
-/

@[expose] public section

open Basalt.Fuzz Basalt.PBT RandomChoice

/-- Build an input buffer from a byte list. -/
private def bytes (l : List UInt8) : ByteArray := ⟨l.toArray⟩

private def renderOutcome : TestOutcome → String
  | .ok () => "pass"
  | .error (.fail r) => s!"fail: {r}"
  | .error .discard => "discard"

/- Most pins care only about the verdict; `renderRead` below adds the bytes read and the deficit where
those are the point. -/
private def render (r : FuzzResult) : String := renderOutcome r.outcome

/- A single choice in `[0,9]` consumes one byte and reduces mod 10; the property is `· < 9`. -/
private def propLt9 : PropM FuzzGen Unit := forAll (chooseNat 0 9) (· < 9)

/- Byte `9` → value `9`, so `9 < 9` fails and renders the drawn value. -/
/-- info: fail: 9 -/
#guard_msgs in #eval IO.println (render (runOne propLt9 (bytes [9])))

/- Byte `3` → value `3`. -/
/-- info: pass -/
#guard_msgs in #eval IO.println (render (runOne propLt9 (bytes [3])))

/- Empty buffer takes the zero-extension path → value `0`. -/
/-- info: pass -/
#guard_msgs in #eval IO.println (render (runOne propLt9 (bytes [])))

/- A two-branch `oneOf` reads one byte and takes bit 0: even → first branch, odd → second. -/
private def propPick : PropM FuzzGen Unit :=
  forAll (oneOf [fun _ => pure 100, fun _ => pure 200]) (fun n => n == 100)

/- Even byte → first branch. -/
/-- info: pass -/
#guard_msgs in #eval IO.println (render (runOne propPick (bytes [8])))

/- Odd byte → second branch. -/
/-- info: fail: 200 -/
#guard_msgs in #eval IO.println (render (runOne propPick (bytes [9])))

/- `oneOf!` makes `oneOf`'s draw, so a byte picks the same branch. -/
private def propPickCompiled : PropM FuzzGen Unit :=
  forAll (oneOf! [fun _ => pure 100, fun _ => pure 200]) (fun n => n == 100)

/-- info: pass -/
#guard_msgs in #eval IO.println (render (runOne propPickCompiled (bytes [8])))

/-- info: fail: 200 -/
#guard_msgs in #eval IO.println (render (runOne propPickCompiled (bytes [9])))

/- A recursive polymorphic generator from `BasaltExamples/` runs at `FuzzGen` and terminates on a
fixed buffer. -/
private def propBSTsizeNonneg : PropM FuzzGen Unit :=
  forAll (BST.Tree.genBST 0 20) (fun t => t.size ≥ 0)

/-- info: pass -/
#guard_msgs in #eval IO.println (render (runOne propBSTsizeNonneg (bytes [1,5,1,3,0,0,0,0])))

/- Two draws (one byte each), a precondition, then `check` — plain monadic `do`. -/
private def propTwo : PropM FuzzGen Unit := do
  let x ← generate (chooseNat 0 9)
  let y ← generate (chooseNat 0 9)
  assume (x != y)
  check (x < y) s!"x={x}, y={y}"

/- Ordered: `x=3, y=7`. -/
/-- info: pass -/
#guard_msgs in #eval IO.println (render (runOne propTwo (bytes [3, 7])))

/- Mis-ordered: `x=7, y=3`, rendering both drawn inputs. -/
/-- info: fail: x=7, y=3 -/
#guard_msgs in #eval IO.println (render (runOne propTwo (bytes [7, 3])))

/- Equal: the precondition rejects the input. -/
/-- info: discard -/
#guard_msgs in #eval IO.println (render (runOne propTwo (bytes [5, 5])))

/-! ### The cursor and the deficit

How many bytes a run read is what `--truncate` cuts an input to before mutating it, and how many of
those it was not given is the run's deficit. These pin the facts truncation rests on: both counts are
exact, and cutting an input to its cursor does not change its outcome. -/

private def renderRead (T : PropM FuzzGen Unit) (input : ByteArray) : String :=
  let r := runOne T input
  s!"{render r} (read {r.cursor}, short {r.deficit input.size})"

/- One byte for two draws: the second reads past the end and gets `0`, so the property fails on
`7 < 0`, having read two bytes and gone without one. -/
/-- info: fail: x=7, y=0 (read 2, short 1) -/
#guard_msgs in #eval IO.println (renderRead propTwo (bytes [7]))

/- A run that fits inside its buffer reads only what it draws: the tail is dead. -/
/-- info: fail: x=7, y=3 (read 2, short 0) -/
#guard_msgs in #eval IO.println (renderRead propTwo (bytes [7, 3, 9, 9, 9]))

/- Cut to its cursor, the same input runs the same: what `--truncate` does before a mutation. -/
/-- info: fail: x=7, y=3 (read 2, short 0) -/
#guard_msgs in #eval IO.println (renderRead propTwo (bytes [7, 3]))

/- The deficit counts every byte the run went without, not just the first: after `[1, 5]` builds a
node, `genBST` recurses on both subtrees and each reads a `frequency` byte past the end. -/
/-- info: pass (read 4, short 2) -/
#guard_msgs in #eval IO.println (renderRead propBSTsizeNonneg (bytes [1, 5]))

/-! ### Traced draws

Under `--cmp` a run records its draws' ranges, and the bridge writes a value `v` into a draw by
overwriting the draw's bytes with `v - lo`, big-endian. These pin the trace — `lo` and `hi - lo` as
varints, the draw's offset and value left for `decode` to recover from the input — and that such a
write decodes back to `v`. -/

/- `[7, 3]`: two one-byte draws in `[0, 9]`. -/
/-- info: [0, 9, 0, 9] -/
#guard_msgs in #eval IO.println (runOne propTwo (bytes [7, 3]) (traced := true)).trace.toList

/- `decode` recovers the two draws from that trace and the input: their ranges, offsets and
values. -/
#guard decode (runOne propTwo (bytes [7, 3]) (traced := true)).trace (bytes [7, 3]) ==
  [⟨0, 9, 0, 7⟩, ⟨0, 9, 1, 3⟩]

/- `plant` writes `5` into the second draw, and the first is untouched. -/
#guard (plant (bytes [7, 3]) 0 9 1 5 64).map (·.toList) == some [7, 5]

/- A draw of one outcome reads nothing and is not recorded; `300 - 2` takes two varint bytes. -/
/-- info: [2, 170, 2] -/
#guard_msgs in #eval IO.println
  (runOne (do let _ ← generate (chooseNat 5 5); let _ ← generate (chooseNat 2 300)) (bytes [1])
    (traced := true)).trace.toList

/- A draw past `2^64` is recorded too, so that the offsets of the draws after it still add up; the
bridge does not plant into it. -/
/-- info: [0, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 1] -/
#guard_msgs in #eval IO.println
  (runOne (forAll (chooseNat 0 (2 ^ 70)) (fun _ => true)) (bytes [1]) (traced := true)).trace.toList

/- A draw in `[3, 70000]` reads three bytes; `0xDEAD` written there as `0xDEAD - 3` decodes to it. -/
private def propWide : PropM FuzzGen Unit := do
  let x ← generate (chooseNat 3 70000)
  check false s!"{x}"

/-- info: fail: 57005 -/
#guard_msgs in #eval IO.println (render (runOne propWide (bytes [0x00, 0xDE, 0xAA])))

/- …and `plant` writes exactly those bytes, extending an empty input with them; a value outside the
range, or bytes past `maxSize`, is refused. -/
#guard (plant .empty 3 70000 0 0xDEAD 64).map (·.toList) == some [0x00, 0xDE, 0xAA]
#guard (plant .empty 3 70000 0 70001 64).isNone
#guard (plant .empty 3 70000 0 0xDEAD 2).isNone

namespace LiteralPins
theorem named : (40503 : Nat) * 1 = 40503 := Nat.mul_one 40503
theorem proved : True := by have : (77777 : Nat) = 77777 := rfl; trivial
end LiteralPins

/- A theorem's statement contributes its literals; its proof, which never runs, does not. -/
/-- info: (true, false) -/
#guard_msgs in #eval IO.println
  (((harvested_literals% LiteralPins).contains 40503, (harvested_literals% LiteralPins).contains 77777))

/- The needle's constant is among `Staged`'s harvested literals. -/
/-- info: true -/
#guard_msgs in #eval IO.println ((harvested_literals% Staged).contains 0xDEADBEEF)

/-! ### One property, every backend

`basalt-fuzz --backend=` rests on one registry entry (a `Basalt.PBT.Property`) running at `FuzzGen`,
`IO`, and `Plausible.Gen`. These pin that, so a monomorphic property or a missing `Gen` instance is a
build failure here rather than a link error in the opt-in executable. -/

private def propAnyBackend : Property := fun _ => do
  let x ← generate (chooseNat 0 9)
  check (x ≤ 9) s!"x={x}"

/- `x ≤ 9` holds for every draw, so the outcome is `pass` whatever the backend chooses. -/
/-- info: pass -/
#guard_msgs in #eval IO.println (render (runOne (propAnyBackend FuzzGen) (bytes [4])))

/-- info: pass -/
#guard_msgs in #eval do IO.println (renderOutcome (← runProp (propAnyBackend IO)))

/-- info: pass -/
#guard_msgs in
#eval do IO.println (renderOutcome (← Plausible.Gen.run (runProp (propAnyBackend Plausible.Gen)) 0))

/-! ### The fuzz target's `genBST` is the proved one

`BasaltFuzz/BuggyBST.lean` restates `BasaltExamples/BST`'s `Tree.genBST` rather than importing it, because
that import would pull Mathlib into the executable's link closure (`fuzz-run/README.md`). The copy's
claim — that the fuzzed generator is the one proved sound, complete, terminating, and cost-bounded —
holds only while the two agree, so these pins make a drift a build failure: both are
`[Gen G]` terms, so at `FuzzGen` on the same bytes they must build the same tree. -/

/- A compact `(left key right)` s-expression rather than `Repr`, so a pin is one line. It preserves
structure, unlike `toList`, which is not injective on trees and would pass two differently-shaped
trees with the same keys. -/
private def showOrig : BST.Tree Int → String
  | .leaf => "."
  | .node l x r => s!"({showOrig l} {x} {showOrig r})"

private def showCopy : BuggyBST.Tree → String
  | .leaf => "."
  | .node l x r => s!"({showCopy l} {x} {showCopy r})"

/- Runs both generators on one buffer, printing the shared tree so a mismatch shows what each
produced rather than just `false`. -/
private def agreeOn (bs : List UInt8) : String :=
  let lo := BuggyBST.loKey
  let hi := BuggyBST.hiKey
  let orig : FuzzGen String := showOrig <$> BST.Tree.genBST lo hi
  let copy : FuzzGen String := showCopy <$> BuggyBST.genBST lo hi
  let run (g : FuzzGen String) : Option String := (g.run { buffer := ⟨bs.toArray⟩, cursor := 0 }).map (·.1)
  match run orig, run copy with
  | some a, some b => if a == b then s!"agree: {a}" else s!"DIFFER: example={a} fuzz={b}"
  | _, _ => "one generator failed to produce a value"

/- A buffer that drives several `frequency`/`chooseInt` steps: both generators consume the bytes in
the same order and build the same tree. -/
/-- info: agree: ((. 3 .) 4 .) -/
#guard_msgs in #eval IO.println (agreeOn [1, 3, 1, 2, 0, 0, 0, 0])

/- The empty buffer takes the zero-fill path in both (`frequency` → first branch → `leaf`). -/
/-- info: agree: . -/
#guard_msgs in #eval IO.println (agreeOn [])

/- A longer buffer, exercising deeper recursion on both sides. -/
/-- info: agree: ((. 6 (. 7 .)) 8 .) -/
#guard_msgs in #eval IO.println (agreeOn [1, 7, 1, 5, 0, 1, 6, 0, 0, 1, 9, 0, 0])

/- A tree branching on both sides at depth two, so the pin covers both recursive calls rather than
just the left spine. -/
/-- info: agree: (((. 3 .) 5 .) 9 (. 10 (. 11 .))) -/
#guard_msgs in #eval IO.println (agreeOn [1, 8, 1, 4, 1, 2, 0, 0, 0, 1, 12, 1, 10, 0, 0, 0])

/-! ## `RecordGen` replays at `FuzzGen`

A run at `RecordGen` must decode, at `FuzzGen`, to the same outcome while reading exactly the bytes
it recorded: what a hybrid campaign's seed (`fuzz-run/README.md`) relies on. `readNat_recordDraw`
proves it per draw; this checks whole runs, over ranges that take one byte, several bytes, a range
that is a power of 256, and a bignum. -/

/-- A property whose failure message shows every value drawn, so "same outcome" is "same values". -/
private def propRecorded [Gen G] : PropM G Unit := do
  let a ← generate (chooseNat 0 199)
  let b ← generate (chooseNat 3 70000)
  let c ← generate (chooseNat 0 255)
  let d ← generate (chooseNat 5 5)
  let e ← generate (chooseNat (2 ^ 70) (2 ^ 70 + 2 ^ 65))
  let t ← generate (BST.Tree.genBST 0 100)
  check false s!"{a} {b} {c} {d} {e} {reprStr t}"

/-- Of `n` recorded runs from `seed`, how many replay with a different outcome or read a different
number of bytes than were recorded. -/
private def replayMismatches (n : Nat) (seed : UInt64) : Nat := Id.run do
  let mut g := SplitMix.ofSeed seed
  let mut bad := 0
  for _ in [0:n] do
    let (outcome, bytes, g') := runRecord propRecorded g
    g := g'
    let r := runOne propRecorded bytes
    if renderOutcome r.outcome != renderOutcome outcome || r.cursor != bytes.size then
      bad := bad + 1
  return bad

/-- info: 0 -/
#guard_msgs in #eval IO.println (replayMismatches 500 2026)

/-! ## `--hybrid=N` stays within the bridge's `UInt64` test count -/

#guard (splitFlags #["--hybrid=18446744073709551615"]).bad.isEmpty
#guard (splitFlags #["--hybrid=18446744073709551616"]).bad == #["--hybrid"]
#guard (splitFlags #["--hybrid=0"]).bad == #["--hybrid"]

/-! ### The read limit

A rejection loop redraws `0` forever past the input's end; past its `limit` (`-max_len`) the run
stops as a discard, marked `capped`, with the limit plus one as its cursor, instead of overflowing
the stack. -/

private def redraw : FuzzGen Nat := do
  let x ← chooseNat 0 1
  if x == 0 then redraw else pure x
partial_fixpoint

private def propRedraw : PropM FuzzGen Unit := forAll redraw (· == 1)

private def renderCapped (r : FuzzResult) : String :=
  s!"{render r} (capped {r.capped}, cursor {r.cursor})"

/- The loop never draws a `1` past the end: capped. -/
/-- info: discard (capped true, cursor 65) -/
#guard_msgs in #eval IO.println (renderCapped (runOne propRedraw (bytes []) (limit := 64)))

/- A `1` in the input ends the loop: a test, not capped. -/
/-- info: pass (capped false, cursor 3) -/
#guard_msgs in #eval IO.println (renderCapped (runOne propRedraw (bytes [0, 0, 1]) (limit := 64)))

/- The default limit is the default `-max_len`, and `0` and an unset `-max_len` both mean it. -/
#guard (runOne propRedraw (bytes [])).cursor == defaultMaxLen + 1
#guard maxLenOf #["-max_len=100"] == 100 && maxLenOf #["-max_len=0"] == defaultMaxLen &&
  maxLenOf #[] == defaultMaxLen

/-! ### The sample log

A log decodes to the records written, a record cut short by a killed campaign is dropped, and a
logged buffer is the part of the input the run read, which replays it. -/

private def twoRecords : ByteArray :=
  encodeSample 1 5 0 (bytes [7]) ++ encodeSample 2 300 2 (bytes [])

#guard (decodeSamples twoRecords).map (fun (i, ns, c, b) => (i, ns, c, b.toList)) ==
  #[(1, 5, 0, [7]), (2, 300, 2, [])]
#guard (decodeSamples (twoRecords.extract 0 (twoRecords.size - 1))).size == 1

#guard (replayBytes (bytes [0, 0, 1, 9, 9]) (runOne propRedraw (bytes [0, 0, 1, 9, 9]))).toList ==
  [0, 0, 1]
#guard (replayBytes (bytes [0, 0]) (runOne propRedraw (bytes [0, 0]) (limit := 64))).toList == [0, 0]

/-! ### The default backend

Registration follows import order, and `record` (imported through `Runner`) registers before
`fuzz`; `fuzz` is still the default, by its `priority`. -/

#guard ((registered_backends% : List Backend).map (·.name)).idxOf "record" <
  ((registered_backends% : List Backend).map (·.name)).idxOf "fuzz"
#guard (findBackend registered_backends% none).map (·.name) == some "fuzz"

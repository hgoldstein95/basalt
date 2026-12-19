/-
Copyright (c) 2026 Harrison Goldstein. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Michael Hicks
-/
module

public import SplitMix.IO
public import Basalt.Fuzz.Basic
public import Basalt.Fuzz.Record
public import Basalt.PBT.Driver

/-!
# The sample log

With `BASALT_SAMPLE_OUT=<file>`, every test a campaign runs at `FuzzGen` or `RecordGen` is appended
to `<file>` as the `FuzzGen` buffer that replays it, so that what a campaign generated can be measured
afterwards, the same way for every backend (`Basalt/Fuzz/Measure.lean`), without slowing a campaign
that does not log. `IO` has no buffer, so random testing is logged by the `record` backend, which
draws at `RecordGen`; it needs no libFuzzer, so an uninstrumented executable can offer it.
-/

public section

namespace Basalt.Fuzz

/-- The file `BASALT_SAMPLE_OUT` names, if any. -/
initialize sampleLogPath : Option String ← IO.getEnv "BASALT_SAMPLE_OUT"

/-- The log, opened (truncated) by the first test logged, so that a process that logs nothing (a
`measure` replay of that same file, another backend, an importing module's elaboration) leaves an
existing log intact. -/
initialize sampleLog : IO.Ref (Option IO.FS.Handle) ← IO.mkRef none

/-- The monotonic clock at start-up, which a record's time is measured from. -/
initialize sampleT0 : Nat ← IO.monoNanosNow

/-- The tests logged so far. -/
initialize sampleCount : IO.Ref Nat ← IO.mkRef 0

/-- `n`'s low `k` bytes, little-endian. -/
private def pushLE (b : ByteArray) (k n : Nat) : ByteArray := Id.run do
  let mut b := b
  for i in [0:k] do b := b.push (n / 256 ^ i % 256).toUInt8
  return b

/-- One record: the test's number (from 1, 4 bytes), the nanoseconds since start-up (8), its code
(`tally`'s: `0` pass, `1` fail, `2` discard; 1 byte), and the buffer's length (4) and bytes, all
little-endian. The buffer replays the test at `FuzzGen` (`runOne`). -/
def encodeSample (index ns : Nat) (code : UInt8) (bytes : ByteArray) : ByteArray :=
  let head := pushLE (pushLE (pushLE .empty 4 index) 8 ns |>.push code) 4 bytes.size
  head ++ bytes

/-- Append a test to the log, if there is one. Each record is flushed as it is written: libFuzzer
leaves by `_Exit` on an interrupt, a timeout or an out-of-memory, which flushes no buffer. -/
def logSample (code : UInt8) (bytes : ByteArray) : IO Unit := do
  if let some path := sampleLogPath then
    let h ← match ← sampleLog.get with
      | some h => pure h
      | none => do let h ← IO.FS.Handle.mk path .write; sampleLog.set (some h); pure h
    let i ← sampleCount.modifyGet fun n => (n + 1, n + 1)
    h.write (encodeSample i ((← IO.monoNanosNow) - sampleT0) code bytes)
    h.flush

/-- The bytes of `input` a `FuzzGen` run read, which replay it exactly: up to its cursor (the rest
was never read), or the whole input for a capped run, whose cursor is not reported. -/
def replayBytes (input : ByteArray) (r : FuzzResult) : ByteArray :=
  if r.capped then input else input.extract 0 (min r.cursor input.size)

/-- The records of a sample log, in order: number, nanoseconds, code, buffer. A truncated last
record (a campaign killed mid-write) is dropped. -/
def decodeSamples (log : ByteArray) : Array (Nat × Nat × UInt8 × ByteArray) := Id.run do
  let le (off k : Nat) : Nat := Id.run do
    let mut n := 0
    for i in [0:k] do n := n + (log.get! (off + i)).toNat * 256 ^ i
    return n
  let mut out := #[]
  let mut off := 0
  while off + 17 ≤ log.size do
    let len := le (off + 13) 4
    if off + 17 + len > log.size then break
    out := out.push (le off 4, le (off + 4) 8, log.get! (off + 12), log.extract (off + 17) (off + 17 + len))
    off := off + 17 + len
  return out

open Basalt.PBT
/-- `tally`'s code for an outcome: `0` pass, `1` fail, `2` discard. -/
def outcomeCode : TestOutcome → UInt8
  | .ok () => 0
  | .error (.fail _) => 1
  | .error .discard => 2

/-- Random testing at `RecordGen`, seeded by `-seed=N`, each test logged (`logSample`). -/
def recordCampaign (T : Property) (argv : Array String) : IO Unit := do
  let gen ← IO.mkRef (← match seedOf argv with
    | some s => pure (SplitMix.ofSeed s)
    | none => SplitMix.newIO)
  campaign "RecordGen (random, logged)"
    (do let (o, bytes, g') := runRecord (T RecordGen) (← gen.get)
        gen.set g'
        logSample (outcomeCode o) bytes
        pure o)
    (runsOf argv) (discardRatioOf argv) (maxSecondsOf argv)

@[basalt_backend]
def recordBackend : Backend where
  name := "record"
  campaign T argv := recordCampaign T argv

end Basalt.Fuzz

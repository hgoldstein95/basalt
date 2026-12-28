/-
Copyright (c) 2026 Harrison Goldstein. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Michael Hicks
-/
module

public import Basalt.Fuzz.Basic
public import Basalt.Fuzz.Cover
public import Basalt.Fuzz.Record
public import Basalt.Fuzz.SampleLog
public import Basalt.IO
public import Basalt.PBT.Driver

/-!
# Running a property under libFuzzer

The Lean half of the C bridge in `Basalt/Fuzz/native.c`: `goFuzz` hands libFuzzer's driver a
per-input closure, and libFuzzer calls back into `runOneFuzz` once per mutated input. A failing
input is reported through `Basalt.PBT`'s shared failure contract and then crashes the process, which
is how libFuzzer saves the input as an artifact; `replay` consumes one. `goHybrid` runs a hybrid
campaign in the same loop, alternating fuzzing *rounds* with random ones, whose tests `runOneRandom`
draws at `RecordGen` and whose *finds* become libFuzzer's seeds (`Cover.lean`). Under `--cmp` each
run also records its draws' ranges (`FuzzResult.trace`), for the bridge to find the draws to plant
compared values into. The `io-cov` backend (`ioCovCampaign`) is plain random testing, as the `io`
backend does it, but run in this instrumented executable and recording each test's coverage as a
fuzzing campaign does (`BASALT_COV_OUT`), so that random testing and fuzzing can be compared by the
coverage they reach.
-/

public section

namespace Basalt.Fuzz

open Basalt.PBT

/-- The C bridge: store `run` as the per-input callback, then hand `argv` to libFuzzer's driver.
Blocks in the fuzzing loop; libFuzzer parses its own flags from `argv`, and `truncate` arms
`--truncate`. Returns only if the campaign completes without a failure (a failure aborts the
process). -/
@[extern "basalt_fuzz_go"]
opaque goImpl (run : ByteArray → IO UInt8) (argv : Array String) (truncate : Bool) : IO Unit

/-- Before a test of an `io-cov` campaign: clear the coverage counters, as libFuzzer clears them
before each of its runs, so that they count that test alone (`BASALT_COV_OUT`). -/
@[extern "basalt_cov_before_test"]
opaque covBeforeTestImpl : BaseIO Unit

/-- After a test of an `io-cov` campaign: record the edges it hit first, and whether it was a
discard (`BASALT_COV_OUT`). -/
@[extern "basalt_cov_after_test"]
opaque covAfterTestImpl (discard : UInt8) : BaseIO Unit

/-- Called at the conclusion of a run to report to the C code how many bytes it read
(`FuzzResult.cursor`), which `--truncate` cuts the next mutation of its input to. -/
@[extern "basalt_fuzz_note_cursor"]
opaque noteCursorImpl (cursor : UInt64) : BaseIO Unit

/-- Hand the C bridge a recorded run's draws' ranges (`FuzzResult.trace`), which `--cmp` decodes
against the run's input to find the draws to write into. -/
@[extern "basalt_fuzz_note_trace"]
opaque noteTraceImpl (trace : @& ByteArray) : BaseIO Unit

/-- Count a run stopped past its limit, `-max_len` (`[basalt] … capped N`); it is also a discard. -/
@[extern "basalt_fuzz_note_capped"]
opaque noteCappedImpl : BaseIO Unit

/-- Arm `--cmp` in the C bridge: plant compared operands into recorded draws, and with `literals` the
constants offered by `cmpLiteralImpl` too (`fuzz-run/README.md`, "Planting compared values"). -/
@[extern "basalt_cmp_arm"]
opaque cmpArmImpl (literals : Bool) : IO Unit

/-- Offer `--cmp` a constant of the target's own (`harvested_literals%`). -/
@[extern "basalt_cmp_literal"]
opaque cmpLiteralImpl (n : UInt64) : BaseIO Unit

/-- Count a run's outcome in `counters` and give the C bridge its code: `0` = pass, `1` = failed,
`2` = discard. A failure is reported by `onFail` with the tests run so far (`runs`, then discards)
before `1` is returned, since the bridge then aborts. The tally is kept here because libFuzzer's own
`#N` markers count only corpus-worthy inputs, which is not the number of tests run. -/
def tally (counters : IO.Ref (Nat × Nat)) (outcome : TestOutcome)
    (onFail : String → Nat → Nat → IO Unit) : IO UInt8 := do
  match outcome with
  | Except.ok () => counters.modify (fun (r, d) => (r + 1, d)); pure 0
  | Except.error .discard => counters.modify (fun (r, d) => (r, d + 1)); pure 2
  | Except.error (.fail msg) =>
    counters.modify (fun (r, d) => (r + 1, d))
    let (runs, discards) ← counters.get
    onFail msg runs discards
    pure 1

/-- The read limit of a campaign's runs (`FuzzState.limit`): its `-max_len`, or `defaultMaxLen` when
that is unset or `0` (libFuzzer's "choose one"). -/
def maxLenOf (argv : Array String) : Nat :=
  match (flagValue? argv "-max_len=").bind String.toNat? with
  | some 0 | none => defaultMaxLen
  | some n => n

/-- Run the property on one input, for the C bridge (`tally`), reading at most `limit` bytes;
`traced` records its draws' ranges. -/
def runOneFuzz (counters : IO.Ref (Nat × Nat)) (T : PropM FuzzGen Unit) (traced : Bool)
    (limit : Nat) (bytes : ByteArray) : IO UInt8 := do
  let r := runOne T bytes traced limit -- run the property test
  noteCursorImpl r.cursor.toUInt64 -- the bytes it read, for `--truncate`
  if traced then noteTraceImpl r.trace
  if r.capped then noteCappedImpl
  let code ← tally counters r.outcome fun msg runs discards =>
    reportFailure msg
      #[("input bytes", s!"{bytes.toList.map (fun b => b.toNat)}"),
        ("runs", s!"{runs} ({discards} discarded)"),
        ("buffer", s!"{bytes.size} bytes, {r.deficit bytes.size} short")]
  if sampleLogPath.isSome then logSample code (replayBytes bytes r)
  pure code

/-- Start a fuzzing campaign for property `T`. `argv` is forwarded to libFuzzer (corpus dirs,
`-runs`, `-max_len`, `-artifact_prefix`, …), `truncate` arms `--truncate`, and `traced` has each run
record its draws' ranges, for `--cmp`. `counters?` is the run and discard tally to count into: a
hybrid campaign passes the one its random rounds also count into, so that a failure reports the
tests of both; otherwise it starts at zero. A failure aborts the process, with the artifact saved
and the exit code set by libFuzzer. -/
def goFuzz (T : PropM FuzzGen Unit) (argv : Array String := #[]) (truncate : Bool := false)
    (counters? : Option (IO.Ref (Nat × Nat)) := none) (traced : Bool := false) : IO Unit := do
  IO.println s!"[basalt] starting libFuzzer campaign ({argv.toList})"
  -- libFuzzer announces that the linked custom mutator disables `-len_control`; a ramp asked for
  -- explicitly wins over that, so say so.
  if let some lc := flagValue? argv "-len_control=" then
    if lc != "0" then
      IO.println s!"[basalt] -len_control={lc} is explicit and overrides libFuzzer's \
        \"Disabling -len_control by default\""
  let counters ← match counters? with | some c => pure c | none => IO.mkRef (0, 0)
  -- Report nothing after `goImpl`: libFuzzer `exit()`s when `-runs` is exhausted, so a line placed
  -- there silently never appears (the tally lives in `runOneFuzz`, the statistics in an `atexit`).
  goImpl (fun bytes => runOneFuzz counters T traced (maxLenOf argv) bytes) argv truncate

/-- Replay one saved input file against a property (no fuzzer): reproduces the outcome
deterministically and prints it. This is how a saved artifact (`crash-…`) is consumed.

The bytes alone are the whole reproduction: zero-extension is a property of `byteAt`, not a
campaign setting, so an artifact means the same thing however it was produced. The run has no read
limit: an artifact's run finished within its campaign's. -/
def replay (T : PropM FuzzGen Unit) (path : String) : IO Unit := do
  let bytes ← IO.FS.readBinFile path
  IO.println s!"[basalt] replaying {path} ({bytes.size} bytes)"
  let r := runOne T bytes (limit := 0)
  match r.outcome with
  | Except.ok () => IO.println s!"outcome: pass ({r.deficit bytes.size} bytes short)"
  | Except.error .discard => IO.println s!"outcome: discard ({r.deficit bytes.size} bytes short)"
  | Except.error (.fail msg) => reportFailure msg

/-! ## Hybrid campaigns -/

/-- When a hybrid campaign moves between its random and coverage-guided rounds (`fuzz-run/README.md`,
"Hybrid campaigns"). Every campaign starts random. -/
inductive SwitchRule where
  /-- In both directions, once a round has gone its stale effort without a find. -/
  | stale
  /-- Once, to fuzzing, after this many random tests. -/
  | fixed (tests : Nat)

/-- The bridge's encoding of a rule: the random round's length for `fixed`, `0` for `stale`. -/
def SwitchRule.encode : SwitchRule → UInt64
  | .stale => 0
  | .fixed tests => tests.toUInt64

/-- Check a passed random test for new coverage in the C bridge, given the length of its recorded
bytes: the features it reached that no earlier round did, or none if it reached nothing new. -/
@[extern "basalt_hybrid_judge"]
opaque hybridJudgeImpl (len : UInt64) : BaseIO (Array UInt32)

/-- Arm a hybrid campaign in the C bridge, with `runRandom` as the random rounds' callback, `cover`
as what a switch to fuzzing hands libFuzzer, and the rule as `SwitchRule.encode` gives it. -/
@[extern "basalt_hybrid_config"]
opaque hybridConfigImpl (runRandom : ByteArray → IO UInt8) (cover : IO (Array ByteArray))
    (fixed : UInt64) : IO Unit

/-- One random test, for a random round (`tally`): libFuzzer's buffer is ignored, the run is drawn at
`RecordGen` from `gen`, and a pass that reached new coverage is kept in `finds`. A failure is
reported and its bytes saved under `artifactPrefix` — a `FuzzGen` input, so `replay` reproduces it —
and the bridge exits on the `1` it returns, without letting libFuzzer save the buffer, which is not
this run's input. -/
def runOneRandom (counters : IO.Ref (Nat × Nat)) (T : PropM RecordGen Unit)
    (gen : IO.Ref SplitMix) (finds : IO.Ref (Array Find)) (artifactPrefix : String) (_ : ByteArray) :
    IO UInt8 := do
  let (outcome, bytes, g') := runRecord T (← gen.get)
  gen.set g'
  if outcome matches .ok _ then
    let feats ← hybridJudgeImpl bytes.size.toUInt64
    if !feats.isEmpty then finds.modify (·.push { bytes, feats })
  let code ← tally counters outcome fun msg runs discards => do
    let path := s!"{artifactPrefix}crash-random-{runs + discards}"
    let saved ← try IO.FS.writeBinFile path bytes; pure path
      catch e => pure s!"not saved ({e})"
    reportFailure msg
      #[("input bytes", s!"{bytes.toList.map (fun b => b.toNat)}"),
        ("runs", s!"{runs} ({discards} discarded), failing in a random round"),
        ("artifact", saved)]
  logSample code bytes
  pure code

/-- A hybrid campaign: random and coverage-guided rounds in one libFuzzer loop, switching by `rule`.
Every round's tests count against the one `-runs` budget. -/
def goHybrid (T : Property) (rule : SwitchRule) (argv : Array String) (truncate traced : Bool) :
    IO Unit := do
  IO.println s!"[basalt] hybrid campaign: random first, then {match rule with
    | .stale => "switching both ways by stale effort"
    | .fixed tests => s!"fuzzing after {tests} tests"}"
  let counters ← IO.mkRef (0, 0)
  let gen ← IO.mkRef (← match seedOf argv with
    | some s => pure (SplitMix.ofSeed s)
    | none => SplitMix.newIO)
  let artifactPrefix := (flagValue? argv "-artifact_prefix=").getD ""
  let finds ← IO.mkRef #[]
  let seeds := do pure ((cover (← finds.modifyGet (·, #[])).toList).toArray.map (·.bytes))
  hybridConfigImpl (runOneRandom counters (T RecordGen) gen finds artifactPrefix) seeds rule.encode
  goFuzz (T FuzzGen) argv truncate counters traced

/-- Basalt's flags, parsed. -/
structure FuzzFlags where
  /-- `--truncate`. -/
  truncate : Bool := false
  hybrid : Option SwitchRule := none
  /-- `--cmp`, and whether it plants the harvested literals too (not under `--no-literals`). -/
  cmp : Option Bool := none
  /-- What goes to libFuzzer. -/
  rest : Array String := #[]
  /-- The flags given malformed. -/
  bad : Array String := #[]

/-- Basalt's own fuzz flags, each `--name` or `--name=value`, consumed before libFuzzer sees `argv`,
which rejects a flag it does not recognize. -/
private def ours : List String := ["--truncate", "--hybrid", "--cmp", "--no-literals"]

/-- Split Basalt's flags out of `argv`. -/
def splitFlags (argv : Array String) : FuzzFlags :=
  let rule : Except String (Option SwitchRule) :=
    if !argv.any (isFlag "--hybrid") then .ok none
    else match flagValue? argv "--hybrid=" with
    | none => .ok (some .stale)
    | some v => match v.toNat? with
      -- The bridge counts tests in a `UInt64`, which a larger `N` would wrap.
      | some n => if 0 < n && n < UInt64.size then .ok (some (.fixed n)) else .error "--hybrid"
      | none => .error "--hybrid"
  let isOurs (a : String) := ours.any (isFlag · a)
  let cmp := if argv.contains "--cmp" then some !(argv.contains "--no-literals") else none
  let given (f : String) (a : String) := (flagArg? (f ++ "=") a).isSome
  -- Malformed: a value given to a flag that takes none, or `--no-literals` without `--cmp`.
  let f : FuzzFlags := { truncate := argv.contains "--truncate", cmp, rest := argv.filter (!isOurs ·),
                         bad := argv.filter fun a =>
                           ["--truncate", "--cmp", "--no-literals"].any (given · a) ||
                           (a == "--no-literals" && cmp.isNone) }
  match rule with
  | .ok r => { f with hybrid := r }
  | .error n => { f with bad := f.bad.push n }

/-- Basalt's length regime, each flag only if `argv` does not set it: no `-len_control` ramp (as
libFuzzer already has it once a custom mutator is linked) and a `-max_len` of 64 KB, so an input can
grow as long as its generator reads (`fuzz-run/README.md`, "Truncation"). -/
def withDefaults (argv : Array String) : Array String :=
  let set (flag value : String) (a : Array String) :=
    if (flagValue? a flag).isSome then a else a.push (flag ++ value)
  argv |> set "-len_control=" "0" |> set "-max_len=" (toString defaultMaxLen)

/-- The coverage-guided backend, for `Basalt.PBT.dispatch`. `--truncate`, `--hybrid` and `--cmp` are
Basalt's own (`fuzz-run/README.md`); the rest of `argv` goes to libFuzzer, and a saved artifact —
which *is* a `FuzzGen` input buffer — can be replayed. -/
@[basalt_backend]
def fuzzBackend : Backend where
  name := "fuzz"
  flags := ours
  -- An executable that links libFuzzer is for fuzzing; its random backends are its baselines.
  priority := 1
  campaign T argv := do
    let f := splitFlags argv
    if !f.bad.isEmpty then
      usageError s!"malformed: {f.bad.toList}; --truncate, --cmp and --no-literals take no value, \
        --no-literals needs --cmp, --hybrid nothing or a number of tests from 1 to 2^64 - 1"
    if sampleLogPath.isSome && (f.rest.any fun a => isFlag "-fork" a || isFlag "-jobs" a) then
      usageError "BASALT_SAMPLE_OUT is one process's log: -fork and -jobs would interleave theirs"
    if let some literals := f.cmp then cmpArmImpl literals
    match f.hybrid with
    | some rule => goHybrid T rule (withDefaults f.rest) f.truncate f.cmp.isSome
    | none => goFuzz (T FuzzGen) (withDefaults f.rest) f.truncate none f.cmp.isSome
  replay? := some (fun T path => replay (T FuzzGen) path)

/-- Random testing at `IO`, as the `io` backend does it, with each test's coverage counted the way
`fuzz` counts it (`BASALT_COV_OUT`): the baseline a fuzzing campaign's coverage is compared
against, in the same instrumented binary, with only the source of the choices changed. -/
def ioCovCampaign (T : Property) (argv : Array String) : IO Unit := do
  if let some s := seedOf argv then ioGen.set (SplitMix.ofSeed s)
  campaign "IO (coverage counted)"
    (do covBeforeTestImpl; let o ← runProp (T IO)
        covAfterTestImpl (if o matches .error .discard then 1 else 0); pure o)
    (runsOf argv) (discardRatioOf argv)
    -- libFuzzer's `-max_total_time=S`, so that a timed comparison stops every backend alike.
    (maxSecondsOf argv)

@[basalt_backend]
def ioCovBackend : Backend where
  name := "io-cov"
  campaign T argv := ioCovCampaign T argv

end Basalt.Fuzz

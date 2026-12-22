/-
Copyright (c) 2026 Harrison Goldstein. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Michael Hicks
-/
module

public import Basalt.Fuzz.Runner

/-!
# Measuring what a campaign generated

The `measure` backend replays a sample log (`Basalt/Fuzz/SampleLog.lean`) at `FuzzGen` in the
instrumented executable, one test at a time, so that every backend's inputs are measured by the same
code: with `BASALT_COV_OUT` or `BASALT_MEASURE_OUT` it records each test's coverage
(`Basalt/Fuzz/native.c`), and with `-describe=<file>` each test's outcome and message.
-/

public section

namespace Basalt.Fuzz

open Basalt.PBT

/-- A message on one line, for `-describe`'s tab-separated fields: a `Repr` breaks lines. -/
private def oneLine (s : String) : String :=
  s.map fun c => if c == '\n' || c == '\t' then ' ' else c

/-- Replay the log `-log=<file>` at `FuzzGen`, reading at most `-max_len` bytes per test as the
logged campaign did (`maxLenOf`), each test with its own coverage (`BASALT_COV_OUT`,
`BASALT_MEASURE_OUT`), writing `<number> <ns> <logged code> <replayed code> <message>` per test,
tab-separated, to `-describe=<file>` if given. The replayed outcome agrees with the logged one when
the property is the logged campaign's; the count of agreements is reported. -/
def measureCampaign (T : Property) (argv : Array String) : IO Unit := do
  let some path := flagValue? argv "-log=" | usageError "measure: -log=<sample log> is required"
  let log := decodeSamples (← IO.FS.readBinFile path)
  let out? ← (flagValue? argv "-describe=").mapM (IO.FS.Handle.mk · .write)
  let mut agree := 0
  for (i, ns, code, bytes) in log do
    covBeforeTestImpl
    let r := runOne (T FuzzGen) bytes (limit := maxLenOf argv)
    let c := outcomeCode r.outcome
    covAfterTestImpl (if c == 2 then 1 else 0)
    if c == code then agree := agree + 1
    if let some h := out? then
      let msg := match r.outcome with | .error (.fail m) => oneLine m | _ => ""
      h.putStrLn s!"{i}\t{ns}\t{code}\t{c}\t{msg}"
  IO.println s!"[basalt] measure: {log.size} tests replayed, {agree} with the logged outcome"

@[basalt_backend]
def measureBackend : Backend where
  name := "measure"
  campaign T argv := measureCampaign T argv

end Basalt.Fuzz

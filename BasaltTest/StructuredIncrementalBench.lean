import Basalt.Structured.Incremental
import Basalt.Structured.IncrementalTrie

open Basalt.Structured.Incremental

private def leaf (α : Type) [DecidableEq α] (rounds : Nat) : Replay α UInt64 :=
  ((Replay.arr (fun _ : α => 65535)).seq Replay.choose).seq <|
    Replay.arr fun draw =>
      rounds.fold (fun _ _ value => value * 6364136223846793005 + 1) draw.toUInt64

private def tree (α : Type) [DecidableEq α] (rounds : Nat) : Nat → Replay α UInt64
  | 0 => leaf α rounds
  | depth + 1 =>
    let child := tree α rounds depth
    (child.both child).seq (Replay.arr fun (left, right) => left + right)

private def leafAddress (depth : Nat) : Path :=
  List.replicate (2 * depth) 0 ++ [0, 1]

private def timeEdits (trials : Nat) (run : Nat → UInt64) : IO (UInt64 × Nat) := do
  let start ← IO.monoNanosNow
  let mut checksum : UInt64 := 0
  for i in [:trials] do
    checksum := checksum + run i
  let elapsed := (← IO.monoNanosNow) - start
  return (checksum, elapsed / trials)

private def chain (arrow : Replay α UInt64) [DecidableEq α] (input : α)
    (patch : Nat → Patch) (known : Bool) :
    (remaining : Nat) → {draws : Draws} → arrow.Cache draws input → UInt64
  | 0, _, _ => 0
  | n + 1, _, cache =>
    let next := if known then (arrow.updateSameInput cache (patch n)).1
      else (arrow.update cache (patch n) input).1
    (arrow.read next).val.value + chain arrow input patch known n next

private def bench [DecidableEq α] (input : α) (label : String)
    (depth rounds trials chainLength : Nat) : IO Unit := do
  let arrow := tree α rounds depth
  let draws : Draws := fun _ _ => 0
  let address := leafAddress depth
  let cache := arrow.start draws input
  let patch (i : Nat) : Patch := [(address, i % 65535 + 1)]
  let fresh i := (arrow.eval ((patch i).apply draws) input).value
  let replay i := (arrow.read (arrow.update cache (patch i) input).1).val.value
  let known i := (arrow.read (arrow.updateSameInput cache (patch i)).1).val.value
  let edited := (arrow.read (arrow.updateSameInput cache (patch 0)).1).val
  unless edited == arrow.eval ((patch 0).apply draws) input &&
      edited.value != (arrow.read cache).val.value do
    throw (IO.userError "benchmark edit did not change the result or replay disagreed")
  -- Every edit overwrites the same address, so the latest patch is the full
  -- edit history needed by the fresh run.
  let freshBatch i := chainLength.fold (fun j _ sum => sum + fresh (i + j)) 0
  let replayBatch useKnown i := chain arrow input (fun j => patch (i + j)) useKnown chainLength cache
  let freshRun := if chainLength == 1 then fresh else freshBatch
  let replayRun := if chainLength == 1 then replay else replayBatch false
  let knownRun := if chainLength == 1 then known else replayBatch true
  let _ ← timeEdits 50 freshRun
  let _ ← timeEdits 50 replayRun
  let _ ← timeEdits 50 knownRun
  for sample in [:3] do
    let (freshSum, freshNs) ← timeEdits trials freshRun
    let ((replaySum, replayNs), (knownSum, knownNs)) ←
      if sample % 2 == 0 then do
        let a ← timeEdits trials replayRun
        let b ← timeEdits trials knownRun
        pure (a, b)
      else do
        let b ← timeEdits trials knownRun
        let a ← timeEdits trials replayRun
        pure (a, b)
    unless freshSum == replaySum && freshSum == knownSum do
      throw (IO.userError "fresh and incremental checksums differ")
    IO.println s!"{label}, {chainLength} edits/cache: fresh {freshNs / chainLength}, generic {replayNs / chainLength}, known {knownNs / chainLength} ns/edit"

private def address (depth index : Nat) : Path :=
  match depth with
  | 0 => [0, 1]
  | depth + 1 => 0 :: (index % 2) :: address depth (index / 2)

private def benchHistory (arrow : Replay Unit Nat) : IO Unit := do
  -- The final choice has no override. A changed sum changes its bound and forces
  -- replay to look up that unedited draw, exercising a miss in the override store.
  let base : Draws := fun path _ => if path == [1] then 65535 else 0
  let mut snapshot := arrow.snapshot base ()
  let mut layered : Σ draws, arrow.Cache draws () := ⟨base, arrow.start base ()⟩
  for history in [:1025] do
    if history == 0 || history == 32 || history == 1024 then
      let patch (i : Nat) : Patch := [(0 :: 0 :: address 8 0, 1024 + i)]
      let legacy i := (arrow.read (arrow.updateSameInput layered.2 (patch i)).1).val
      let trie i := (snapshot.updateSameInput (patch i)).1.read
      let expected := arrow.eval ((patch 0).apply layered.1) ()
      unless legacy 0 == expected && trie 0 == expected do
        throw (IO.userError "probe disagrees with fresh evaluation")
      for _ in [:3] do
        let (oldSum, oldNs) ← timeEdits 2000 (fun i => (legacy i).value.toUInt64)
        let (newSum, newNs) ← timeEdits 2000 (fun i => (trie i).value.toUInt64)
        unless oldSum == newSum do
          throw (IO.userError "history benchmark checksums differ")
        IO.println s!"{history} prior edits: layered {oldNs}, trie {newNs} ns/probe"
    if history < 1024 then
      let patch : Patch := [(0 :: 0 :: address 8 (history % 256), history + 1)]
      snapshot := (snapshot.updateSameInput patch).1
      layered := ⟨patch.apply layered.1, (arrow.updateSameInput layered.2 patch).1⟩
      unless snapshot.read == (arrow.read layered.2).val do
        throw (IO.userError "trie and layered replay disagreed during edit chain")

def main (args : List String) : IO Unit := do
  if args == ["history"] then
    benchHistory (((tree Unit 0 8).seq (Replay.arr UInt64.toNat)).seq Replay.choose)
  else
    bench () "256 cheap leaves, Unit input" 8 0 5000 1
    bench () "256 cheap leaves, Unit input" 8 0 200 32
    bench (List.range 1024) "256 cheap leaves, 1024-element input" 8 0 5000 1
    bench (List.range 1024) "256 cheap leaves, 1024-element input" 8 0 200 32

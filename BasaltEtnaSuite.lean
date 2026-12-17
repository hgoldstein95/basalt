import Basalt.Examples.Etna.BST
import Basalt.Examples.Etna.FSub
import Basalt.Examples.Etna.RBT
import Basalt.Examples.Etna.STLC
import Basalt.Fuzz.Addressed
import Basalt.Fuzz.Basic
import Basalt.Structured.ArrowFuzz
import Basalt.Structured.HostGen

/-! Etna's tasks under every search Basalt has, with the generator held fixed: for each task,
generator family, and search, how many trials find the bug and in how many calls. A search keeps a
corpus of the distinct inputs that pass the property's precondition and edits a uniformly chosen
member; `sample` keeps none. -/

open Basalt.Structured Basalt.Examples.Etna

namespace EtnaSuite

/-- A generator at the three interpretations the searches run it at. -/
structure Gens (Req α : Type) where
  arrow : ArrowFuzz.FuzzArrow Req α
  addr : HostGenArrow Basalt.Fuzz.Addressed.AddrGen Req α
  bytes : HostGenArrow Basalt.Fuzz.FuzzGen Req α
  io : HostGenArrow IO Req α

def hints : Basalt.Fuzz.Addressed.Mode := { hints := true, advanceAll := true }

/-- What a search needs of a representation `I` with runs `R` of values `α`. -/
structure Space (I R α : Type) where
  start : UInt64 → I
  run : I → Option R
  value : R → α
  /-- An edit of `parent`, whose run is given, fixed by the seed. -/
  edit : I → R → UInt64 → Option I

/-- When a trial ends: after `calls` calls, or once `nanos` have passed. -/
structure Limit where
  calls : Nat
  nanos : Option Nat := none

/-- What one trial of a search did: the call that first failed and the nanoseconds to it, if any,
and over the calls it made, the distinct values and distinct `key`s it saw, its final corpus, and
its failures. -/
structure Visit where
  found : Option Nat
  nanos : Option Nat
  calls : Nat
  elapsed : Nat
  distinct : Nat
  keys : Nat
  corpus : Nat
  failures : Nat

/-- Calls within `limit`, keeping inputs that pass `valid` and are new; with `stop`, until the
first that `fails`. -/
def visit [Hashable α] (space : Space I R α) (fails valid : α → Bool) (key : α → UInt64)
    (stop : Bool) (trial : Nat) (limit : Limit) : IO Visit := do
  let started ← IO.monoNanosNow
  let seed0 := ArrowFuzz.mix64 (trial.toUInt64 * 0x9e37 + 11)
  let start := space.start seed0
  let some first := space.run start | return ⟨none, none, 1, (← IO.monoNanosNow) - started, 0, 0, 0, 0⟩
  let mut found := none
  let mut nanos := none
  let mut failures := 0
  let mut calls := 1
  if fails (space.value first) then
    found := some 1; nanos := some ((← IO.monoNanosNow) - started); failures := 1
    if stop then return ⟨found, nanos, 1, nanos.getD 0, 1, 1, 1, 1⟩
  let mut corpus : Array (I × R) := #[(start, first)]
  let mut seen : Std.HashSet UInt64 := {hash (space.value first)}
  let mut keys : Std.HashSet UInt64 := {key (space.value first)}
  let mut rng := SplitMix.ofSeed seed0
  for call in [1:limit.calls] do
    if let some most := limit.nanos then
      if (← IO.monoNanosNow) - started > most then break
    calls := call + 1
    let (pick, next) := rng.nextUInt64
    let (seed, next) := next.nextUInt64
    rng := next
    let some (input, parent) := corpus[pick.toNat % corpus.size]? | continue
    let some child := space.edit input parent seed | continue
    let some run := space.run child | continue
    let value := space.value run
    keys := keys.insert (key value)
    if fails value then
      failures := failures + 1
      if found.isNone then
        found := some (call + 1); nanos := some ((← IO.monoNanosNow) - started)
      if stop then break
    let h := hash value
    if !seen.contains h then
      seen := seen.insert h
      if valid value then corpus := corpus.push (child, run)
  return ⟨found, nanos, calls, (← IO.monoNanosNow) - started, seen.size, keys.size, corpus.size, failures⟩

/-- Half of the calls draw a fresh input instead of editing one from the corpus. -/
def Space.withFresh (space : Space I R α) : Space I R α :=
  { space with edit := fun input parent seed =>
      if ArrowFuzz.mix64 (seed ^^^ 0xf5) % 2 == 0 then some (space.start (ArrowFuzz.mix64 seed))
      else space.edit input parent seed }

section
variable (g : Gens Req α) (request : Req)

def arrowSpace (edit : ArrowFuzz.Input → ArrowFuzz.Run α → UInt64 → Option ArrowFuzz.Input) :
    Space ArrowFuzz.Input (ArrowFuzz.Run α) α :=
  { start := fun seed => { root := seed }, run := fun input => ArrowFuzz.run g.arrow request input,
    value := (·.value), edit }

def fresh (seed : UInt64) : Option (ArrowFuzz.Input × ArrowFuzz.Run α) :=
  let input : ArrowFuzz.Input := { root := ArrowFuzz.mix64 (seed ^^^ 0xd0) }
  (ArrowFuzz.run g.arrow request input).map (input, ·)

/-- One `ArrowFuzz` operator, falling back to a point edit. -/
def arrowOnce (op : ArrowFuzz.Operator) (parent : ArrowFuzz.Run α) (seed : UInt64) :
    Option ArrowFuzz.Input :=
  let rng := SplitMix.ofSeed seed
  let donor := if op == .donor then fresh g request seed else none
  ((ArrowFuzz.edit op parent rng donor).orElse fun _ => ArrowFuzz.edit .point parent rng).map (·.1)

/-- Two edits per call, as the stacked LibAFL modes make. -/
def twice (pick : UInt64 → ArrowFuzz.Run α → UInt64 → Option ArrowFuzz.Input)
    (_ : ArrowFuzz.Input) (parent : ArrowFuzz.Run α) (seed : UInt64) : Option ArrowFuzz.Input := do
  let once ← pick seed parent seed
  let middle ← ArrowFuzz.run g.arrow request once
  pick (ArrowFuzz.mix64 seed) middle (ArrowFuzz.mix64 seed)

/-- `contour-stacked`'s operators: copy twice, donor, and the four contour moves. -/
def contourOnce (choice : UInt64) (parent : ArrowFuzz.Run α) (seed : UInt64) :
    Option ArrowFuzz.Input :=
  let rng := SplitMix.ofSeed seed
  match choice.toNat % 7 with
  | 0 | 1 => arrowOnce g request .copy parent seed
  | 2 => arrowOnce g request .donor parent seed
  | n =>
    let move := #[ArrowFuzz.Contour.largeSelector, .smallSelector, .data, .reroll][n - 3]!
    ((ArrowFuzz.editContour move parent rng).orElse fun _ => ArrowFuzz.edit .point parent rng).map (·.1)

end

def mixedOp (choice : UInt64) : ArrowFuzz.Operator :=
  #[.copy, .donor, .point, .reroll][choice.toNat % 4]!

def overwrite (bytes : ByteArray) (seed : UInt64) : ByteArray := Id.run do
  let mut out := bytes
  let mut rng := SplitMix.ofSeed seed
  let (count, next) := rng.nextUInt64
  rng := next
  for _ in [:count.toNat % 4 + 1] do
    let (word, next) := rng.nextUInt64
    rng := next
    if out.size > 0 then out := out.set! (word.toNat % out.size) (word >>> 32).toUInt8
  return out

def randomBytes (seed : UInt64) (n : Nat := 256) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut rng := SplitMix.ofSeed seed
  for _ in [:n] do
    let (word, next) := rng.nextUInt64
    rng := next
    out := out.push word.toUInt8
  return out

def searches : List String :=
  ["sample", "bytes", "point", "arrow-mixed", "contour", "addrgen", "arrow-mixed+fresh", "contour+fresh"]

/-- The space `search` explores for the generator `g` at `request`, and the inputs it keeps,
handed to `k`; a `+fresh` suffix makes half the calls fresh draws. -/
def withSpace [Hashable α] (g : Gens Req α) (request : Req) (valid : α → Bool) (search : String)
    (k : ∀ {I R : Type}, Space I R α → (α → Bool) → β) : Option β :=
  let (base, fresh) := match search.dropSuffix? "+fresh" with
    | some base => (base.toString, true)
    | none => (search, false)
  let k : ∀ {I R : Type}, Space I R α → (α → Bool) → β := fun space keep =>
    k (if fresh then space.withFresh else space) keep
  match base with
  | "sample" => some <| k (arrowSpace g request fun _ _ seed => some { root := seed }) (fun _ => false)
  | "point" => some <| k (arrowSpace g request fun _ parent seed => arrowOnce g request .point parent seed)
      valid
  | "arrow-mixed" =>
    some <| k (arrowSpace g request (twice g request fun choice => arrowOnce g request (mixedOp choice)))
      valid
  | "contour" => some <| k (arrowSpace g request (twice g request (contourOnce g request))) valid
  | "bytes" =>
    let space : Space ByteArray α α :=
      { start := (randomBytes ·), run := fun bytes => ((g.bytes request).run ⟨bytes, 0⟩).map (·.1),
        value := id, edit := fun bytes _ seed => some (overwrite bytes seed) }
    some (k space valid)
  | "addrgen" =>
    let run := fun input => Basalt.Fuzz.Addressed.run (g.addr request) input hints
    let space : Space Basalt.Fuzz.Addressed.Input (Basalt.Fuzz.Addressed.Run α) α :=
      { start := fun seed => { root := seed }, run, value := (·.value),
           edit := fun _ parent seed =>
             let (op, again, rng) := Basalt.Fuzz.Addressed.Operator.mixedWithCopy seed
             let donor := if op == .splice then run { root := ArrowFuzz.mix64 (seed ^^^ 0xd0) } else none
             (Basalt.Fuzz.Addressed.edit op parent rng again donor).orElse fun _ =>
               Basalt.Fuzz.Addressed.edit .reroll parent rng }
    some (k space valid)
  | _ => none

/-- One trial of `search` for the generator `g` at `request`. -/
def visitOn [Hashable α] (g : Gens Req α) (request : Req) (fails valid : α → Bool) (key : α → UInt64)
    (search : String) (stop : Bool) (trial : Nat) (limit : Limit) : IO Visit :=
  (withSpace g request valid search fun space keep => visit space fails keep key stop trial limit).getD
    (pure ⟨none, none, 0, 0, 0, 0, 0, 0⟩)

/-- One row of the table: a workload's task for one generator family, hunted by `search`. -/
structure Row where
  family : String
  mutant : String
  property : String
  /-- One trial of `search`, keyed by what the workload counts as a different input. -/
  visit : (search : String) → (stop : Bool) → (trial : Nat) → Limit → IO Visit

def bstRows : List Row := Id.run do
  let g : Gens (BST.Family × List BST.Kind) BST.Args := ⟨BST.args, BST.args, BST.args, BST.args⟩
  let mut rows := []
  for family in [BST.Family.naive, .inserts, .bespoke] do
    for task in BST.tasks do
      let some property := BST.property? task.property | continue
      let some mutant := BST.Mutant.ofName task.mutant | continue
      let fails := fun a => property.holds mutant a == some false
      let valid := fun a => (property.holds .base a).isSome
      let row : Row := { family := family.name, mutant := task.mutant, property := task.property,
                         visit := visitOn g (family, property.signature) fails valid hash }
      rows := rows ++ [row]
  return rows

def rbtRows : List Row := Id.run do
  let g : Gens (BST.Family × List BST.Kind) RBT.Args := ⟨RBT.args, RBT.args, RBT.args, RBT.args⟩
  let mut rows := []
  for family in [BST.Family.naive, .inserts, .bespoke] do
    for task in RBT.tasks do
      let some property := RBT.property? task.property | continue
      let some mutant := RBT.Mutant.ofName task.mutant | continue
      let fails := fun a => property.holds mutant a == some false
      let valid := fun a => (property.holds .base a).isSome
      let row : Row := { family := family.name, mutant := task.mutant, property := task.property,
                         visit := visitOn g (family, property.signature) fails valid hash }
      rows := rows ++ [row]
  return rows

def stlcRows : List Row := Id.run do
  let g : Gens STLC.Family STLC.Expr := ⟨STLC.expr, STLC.expr, STLC.expr, STLC.expr⟩
  let mut rows := []
  for family in [STLC.Family.naive, .bespoke] do
    for (mutantName, propertyName, _) in STLC.tasks do
      let some property := STLC.property? propertyName | continue
      let some mutant := STLC.Mutant.ofName mutantName | continue
      let fails := fun e => property.holds mutant e == some false
      let valid := fun e => (property.holds .base e).isSome
      let row : Row := { family := family.name, mutant := mutantName, property := propertyName,
                         visit := visitOn g family fails valid hash }
      rows := rows ++ [row]
  return rows

/-- System F<: under one checker: Etna's `fsub` workload is the Haskell one, `systemf` the Rocq. -/
def fsubRows (dialect : FSub.Dialect) : List Row := Id.run do
  let g : Gens FSub.Family (Option FSub.Term) := ⟨FSub.term, FSub.term, FSub.term, FSub.term⟩
  let key := fun (t : Option FSub.Term) => hash (t.bind (FSub.getTyp FSub.correct 40 .empty))
  let mut rows := []
  for family in [FSub.Family.naive, .bespoke, .binders] do
    for (mutantName, propertyName) in FSub.tasks do
      let some property := FSub.property? propertyName | continue
      let some mutant := FSub.Mutant.ofName mutantName | continue
      let fails := fun t => (t.bind (property.holds { dialect, mutant })) == some false
      let valid := fun t => (t.bind (property.holds { dialect })).isSome
      let row : Row := { family := family.name, mutant := mutantName, property := propertyName,
                         visit := visitOn g family fails valid key }
      rows := rows ++ [row]
  return rows

def workloads : List (String × List Row) := [("bst", bstRows), ("rbt", rbtRows), ("stlc", stlcRows), ("fsub", fsubRows .haskell), ("systemf", fsubRows .rocq)]

/-- Nanoseconds per call of `act`, over `n` calls; `act` returns a hash so the work is kept. -/
def timeIt (n : Nat) (act : Nat → IO UInt64) : IO Float := do
  let start ← IO.monoNanosNow
  let mut acc : UInt64 := 0
  for i in [:n] do acc := acc ^^^ (← act i)
  let stop ← IO.monoNanosNow
  if acc == 1 then IO.print ""
  return (stop - start).toFloat / n.toFloat

/-- One row per interpretation: the generator alone at `IO`, recorded by `ArrowFuzz`, replayed
after a point edit, addressed by AddrGen, and decoded from bytes by `FuzzGen`. -/
def bench [Hashable α] (label : String) (g : Gens Req α) (request : Req) (n : Nat) : IO Unit := do
  let seeds := fun (i : Nat) => ArrowFuzz.mix64 (i.toUInt64 + 1)
  let io ← timeIt n fun _ => return hash (← g.io request)
  let record ← timeIt n fun i =>
    return ((ArrowFuzz.run g.arrow request { root := seeds i }).map (hash ·.value)).getD 0
  let parents := (List.range 64).filterMap fun i => ArrowFuzz.run g.arrow request { root := seeds i }
  let parents := parents.toArray
  let edit ← timeIt n fun i => do
    let some parent := parents[i % parents.size]? | return 0
    let some (child, _) := ArrowFuzz.edit .point parent (SplitMix.ofSeed (seeds i)) | return 0
    return ((ArrowFuzz.run g.arrow request child).map (hash ·.value)).getD 0
  let addr ← timeIt n fun i =>
    return ((Basalt.Fuzz.Addressed.run (g.addr request) { root := seeds i } hints).map (hash ·.value)).getD 0
  let tapes := (List.range 64).map fun i => randomBytes (seeds i)
  let tapes := tapes.toArray
  let bytes ← timeIt n fun i =>
    return ((((g.bytes request).run ⟨tapes[i % tapes.size]!, 0⟩).map (hash ·.1))).getD 0
  let show_ := fun (x : Float) => s!"{(x / 100).round / 10} µs ({(x / io * 10).round / 10}x)"
  IO.println s!"{label}\tio {(io / 100).round / 10} µs\tarrow-record {show_ record}\tedit+replay {show_ edit}\taddrgen {show_ addr}\tbytes {show_ bytes}"

def benchAll (n : Nat) : IO Unit := do
  let bst : Gens (BST.Family × List BST.Kind) BST.Args := ⟨BST.args, BST.args, BST.args, BST.args⟩
  let rbt : Gens (BST.Family × List BST.Kind) RBT.Args := ⟨RBT.args, RBT.args, RBT.args, RBT.args⟩
  let stlc : Gens STLC.Family STLC.Expr := ⟨STLC.expr, STLC.expr, STLC.expr, STLC.expr⟩
  for family in [BST.Family.naive, .inserts, .bespoke] do
    bench s!"bst/{family.name}" bst (family, [.tree, .key, .key, .val]) n
    bench s!"rbt/{family.name}" rbt (family, [.tree, .key, .key, .val]) n
  for family in [STLC.Family.naive, .bespoke] do
    bench s!"stlc/{family.name}" stlc family n
  let fsub : Gens FSub.Family (Option FSub.Term) := ⟨FSub.term, FSub.term, FSub.term, FSub.term⟩
  for family in [FSub.Family.naive, .bespoke, .binders] do
    bench s!"fsub/{family.name}" fsub family n

/-- `diversity WORKLOAD TRIALS BUDGET [FAMILY] [MUTANT]`: each search run for the whole budget
without stopping, averaged over trials. `keys` counts distinct inputs by the workload's key (for
System F<:, a term's type). -/
def diversity (args : List String) : IO Unit := do
  let some (workload, rows) := workloads.find? (·.1 == args.getD 0 "")
    | IO.eprintln s!"workloads: {workloads.map (·.1)}"
  let trials := (args.getD 1 "3").toNat?.getD 3
  let budget := (args.getD 2 "10000").toNat?.getD 10000
  let family := args.getD 3 "all"
  let mutant := args.getD 4 "all"
  IO.println "workload\tfamily\tmutant\tproperty\tsearch\tdistinct\tkeys\tcorpus\tfailures"
  for row in rows do
    unless (family == "all" || family == row.family) && (mutant == "all" || mutant == row.mutant) do
      continue
    for search in searches do
      let visits ← (List.range trials).mapM fun trial => row.visit search false trial { calls := budget }
      let mean := fun (f : Visit → Nat) => (visits.map f).sum / trials
      IO.println s!"{workload}\t{row.family}\t{row.mutant}\t{row.property}\t{search}\t{mean (·.distinct)}\t{mean (·.keys)}\t{mean (·.corpus)}\t{mean (·.failures)}"
      (← IO.getStdout).flush

/-- `basalt-etna-suite WORKLOAD TRIALS BUDGET [FAMILY] [SEARCH,…]`, where `BUDGET` is calls or `Nms`, or `bench [CALLS]`: one TSV row per task, family and search. -/
def main (args : List String) : IO UInt32 := do
  if args.head? == some "bench" then
    benchAll ((args.getD 1 "20000").toNat?.getD 20000); return 0
  if args.head? == some "diversity" then
    diversity (args.drop 1); return 0
  let some (workload, rows) := workloads.find? (·.1 == args.getD 0 "")
    | IO.eprintln s!"workloads: {workloads.map (·.1)}"; return 1
  let trials := (args.getD 1 "10").toNat?.getD 10
  let budgetArg := args.getD 2 "10000"
  let limit : Limit := match budgetArg.dropSuffix? "ms" with
    | some ms => { calls := 1000000000, nanos := some (ms.toString.toNat?.getD 100 * 1000000) }
    | none => { calls := budgetArg.toNat?.getD 10000 }
  let family := args.getD 3 "all"
  let chosen := match args[4]? with
    | some list => list.splitOn ","
    | none => searches
  IO.println "workload\tfamily\tmutant\tproperty\tsearch\tsolved\tcalls\tmicros"
  for row in rows do
    unless family == "all" || family == row.family do continue
    for search in chosen do
      let visits ← (List.range trials).mapM fun trial => row.visit search true trial limit
      let calls := visits.map fun v => v.found.getD v.calls
      let micros := visits.map fun v => v.nanos.getD v.elapsed / 1000
      let solved := visits.filter (·.found.isSome) |>.length
      IO.println s!"{workload}\t{row.family}\t{row.mutant}\t{row.property}\t{search}\t{solved}\t{calls}\t{micros}"
      (← IO.getStdout).flush
  return 0

end EtnaSuite

def main (args : List String) : IO UInt32 := EtnaSuite.main args

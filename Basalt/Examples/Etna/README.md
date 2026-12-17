# Etna workloads in Lean

Ports of [Etna](https://github.com/alpaylan/etna) benchmark workloads, so that Basalt generators and
searches can be compared on Etna's tasks. A task is one mutant of an implementation paired with one
property; a search solves it by producing an input on which the property fails.

What is taken from Etna and what is not:

- **Taken:** each workload's types, implementation, properties, mutants, task list, witnesses
  (where Etna ships them) and reference generators, translated by hand from the Haskell and Rocq
  sources. Where the port departs from the source (a source bug, an unbounded loop given fuel, a
  generator quirk kept on purpose), the docstring of the declaration concerned says so.
- **Not taken:** Etna's tooling. Mutants are a `Mutant` value chosen at run time, not marker
  comments selected at build time, and measurement is `basalt-etna-suite`'s, not Etna's runner. It
  counts generator calls to the first failure, not wall-clock time, so its numbers are not
  comparable with Etna's published ones.

## Layout

| file | contents |
|---|---|
| `BST.lean`, `RBT.lean`, `STLC.lean`, `FSub.lean` | one workload each: implementation, `Mutant`, properties, `tasks`, generators as `host_generator`s |
| [`BasaltTest/Etna*.lean`](../../../BasaltTest/) | the port's checks: task counts, witnesses against their mutants and the base, generator validity |
| [`BasaltEtnaSuite.lean`](../../../BasaltEtnaSuite.lean) | the runner: every task × generator family × search |
| [`fuzz-run/etna-summary.py`](../../../fuzz-run/etna-summary.py) | aggregates runner output into one JSON |
| `fuzz-run/results/etna-*.tsv` | the recorded runs |

`FSub.lean` is both System F<: workloads: its `Dialect` picks the Haskell checker (`fsub`) or the
Rocq one (`systemf`).

## Running

Build only what you need; a full fuzz build is heavy.

```sh
lake build basalt-etna-suite BasaltTest.EtnaFSub
.lake/build/bin/basalt-etna-suite fsub 20 10000 naive          # WORKLOAD TRIALS BUDGET [FAMILY] [SEARCH,…]
.lake/build/bin/basalt-etna-suite fsub 10 250ms binders sample,contour+fresh
.lake/build/bin/basalt-etna-suite diversity fsub 3 10000 binders shift_var_no_incr
.lake/build/bin/basalt-etna-suite bench                        # cost per call of each interpretation
```

Running the suite with no arguments lists the workloads. `BUDGET` is a number of calls or, as
`Nms`, a time per trial, which charges each search for its cost per call. Output is TSV, one row per
task, family and search: `solved` is the number of trials that found the bug within the budget,
`calls` lists each trial's calls to the first failure (or all its calls when it found none), and
`micros` the time to it (or the whole trial). The searches are defined in `withSpace`; any of them
with `+fresh` appended spends half its calls on fresh samples instead of edits. `diversity` runs
each search for its whole budget without stopping and reports how many distinct inputs and keys it
saw, its final corpus, and how many of its calls failed.

To sample a generator by hand, run it at `IO` from a scratch file under `lake lean`, as the
`BasaltTest/Etna*.lean` files do.

## Adding a generator

Write it as a `host_generator[G]` in the workload's file. It then runs unchanged under every search:
at `IO`, recorded by `ArrowFuzz`, addressed by `AddrGen` and decoded from bytes. To run it, add a
constructor to the workload's `Family`, a case for it in the generator `Family` selects, and the
constructor to the family list in the workload's row builder in `BasaltEtnaSuite.lean`
(`fsubRows`, …).

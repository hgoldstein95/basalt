#!/usr/bin/env python3
# Copyright (c) 2026 Harrison Goldstein. All rights reserved.
# Released under MIT license as described in the file LICENSE.
# Authors: Michael Hicks
"""Coverage curves from `BASALT_COV_OUT` dumps, restricted to the functions a comparison is about.

  fuzz-run/coverage-report.py BINARY [--only REGEX] [--exclude-list FILE]... [--by time|tests]
                              [--step N] COV...

Each COV is a `BASALT_COV_OUT` file (`<offset> <first test>` per edge) with its `COV.time` beside it
(`<tests> <milliseconds> <discards>` at every 1000th test). An edge counts if the function it is in
(by `nm` on BINARY, the executable that wrote the dump) matches `--only` and is on none of the
`--exclude-list` files (SanitizerCoverage ignore lists: `fun:` globs, as `FUZZ_SANCOV_IGNORELIST`
takes). So generator code can drive the fuzzer and still be left out of what is reported.

Prints, per COV, the edges covered at every `--step` seconds (`--by time`, the default) or tests
(`--by tests`), as `file<TAB>x<TAB>edges`, then a summary line: edges, tests, seconds, discards.
"""
import argparse, bisect, re, subprocess, sys

ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
ap.add_argument("binary")
ap.add_argument("cov", nargs="+")
ap.add_argument("--only", default="", help="regex a counted function's name must match (search)")
ap.add_argument("--exclude-list", action="append", default=[], help="ignore list of fun: globs")
ap.add_argument("--by", choices=["time", "tests"], default="time")
ap.add_argument("--step", type=float, default=None, help="seconds (default 5) or tests (default 1000)")
a = ap.parse_args()

# Function start addresses and names, as the dump's offsets are from the executable base.
addrs, names = [], []
nm = subprocess.run(["nm", "-n", "--defined-only", a.binary], capture_output=True, text=True, check=True)
for line in nm.stdout.splitlines():
    parts = line.split()
    if len(parts) == 3 and parts[1] in "tTwW":
        # Mach-O's leading underscore stripped, as build.sh's scope check does; on ELF it is the name's.
        name = parts[2][1:] if sys.platform == "darwin" and parts[2].startswith("_") else parts[2]
        addrs.append(int(parts[0], 16)); names.append(name)

globs = []
for f in a.exclude_list:
    for line in open(f):
        line = line.strip()
        if line.startswith("fun:"): globs.append(line[4:])
        elif line and not line.startswith("#"): sys.exit(f"{f}: only fun: entries are supported: {line}")
excluded = re.compile("^(" + "|".join(re.escape(g).replace(r"\*", ".*") for g in globs) + ")$") if globs else None
only = re.compile(a.only)
keep = [bool(only.search(n)) and not (excluded and excluded.match(n)) for n in names]

step = a.step if a.step is not None else (5 if a.by == "time" else 1000)
for cov in a.cov:
    firsts = []
    for line in open(cov):
        off, first = line.split()
        if first == "0": continue
        i = bisect.bisect_right(addrs, int(off, 16)) - 1
        if i >= 0 and keep[i]: firsts.append(int(first))
    firsts.sort()
    rows = [list(map(int, l.split())) for l in open(cov + ".time")]
    ticks = [(0, 0)] + [(r[0], r[1]) for r in rows]
    discards = rows[-1][2] if rows and len(rows[-1]) > 2 else None
    tests, ms = ticks[-1]

    def tests_at(sec):
        """Tests run by `sec` seconds, interpolated between the 1000-test ticks."""
        t = sec * 1000
        j = bisect.bisect_right([m for _, m in ticks], t) - 1
        if j >= len(ticks) - 1: return ticks[-1][0]
        (n0, t0), (n1, t1) = ticks[j], ticks[j + 1]
        return n0 + (n1 - n0) * (t - t0) / max(t1 - t0, 1)

    x = 0.0
    end = ms / 1000 if a.by == "time" else tests
    while x <= end:
        n = tests_at(x) if a.by == "time" else x
        print(f"{cov}\t{x:g}\t{bisect.bisect_right(firsts, n)}")
        x += step
    print(f"# {cov}: {len(firsts)} edges, {tests} tests, {ms / 1000:.1f} s, "
          f"{'?' if discards is None else discards} discards", file=sys.stderr)

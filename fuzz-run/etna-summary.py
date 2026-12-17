#!/usr/bin/env python3
"""Summarise `basalt-etna-suite` TSVs into the JSON the results page reads: one row per
(budget, workload, family, task, search) with trials found, calls and microseconds, plus this
script's own text as provenance. A TSV without a workload column is the BST run, which predates the
column; one without a micros column predates time budgets; a file named `etna-time-*` was run with a
time budget per trial rather than a call budget.

Usage: etna-summary.py OUT.json RESULTS.tsv [RESULTS.tsv ...]
"""
import csv, json, statistics, sys, datetime, pathlib

out, sources = sys.argv[1], sys.argv[2:]
rows = []
for source in sources:
    budget = "time" if pathlib.Path(source).name.startswith("etna-time-") else "calls"
    for r in csv.DictReader(open(source), delimiter="\t"):
        calls = json.loads(r["calls"])
        micros = json.loads(r["micros"]) if r.get("micros") else None
        rows.append({
            "budget": budget,
            "workload": r.get("workload", "bst"), "family": r["family"],
            "mutant": r["mutant"], "property": r["property"],
            "task": f'{r["mutant"]}/{r["property"]}', "search": r["search"],
            "found": int(r["solved"]), "trials": len(calls),
            "median_calls": int(statistics.median(calls)),
            "mean_calls": round(statistics.mean(calls), 1),
            "median_micros": int(statistics.median(micros)) if micros else None,
        })
meta = [
    {"label": "etna-summary.py", "value": pathlib.Path(__file__).read_text(), "type": "code", "lang": "python"},
    {"label": "Inputs", "value": ", ".join(pathlib.Path(s).name for s in sources)},
    {"label": "Rows", "value": str(len(rows))},
    {"label": "Summarised at", "value": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds")},
]
json.dump({"rows": rows, "meta": meta}, open(out, "w"), indent=1)
print(f"{len(rows)} rows -> {out}")

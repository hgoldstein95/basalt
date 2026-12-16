#!/usr/bin/env python3
"""Summarise `basalt-etna-suite` TSVs into the JSON the results page reads: one row per
(workload, family, task, search) with trials found and calls, plus this script's own text as
provenance. A TSV without a workload column is the BST run, which predates the column.

Usage: etna-summary.py OUT.json RESULTS.tsv [RESULTS.tsv ...]
"""
import csv, json, statistics, sys, datetime, pathlib

out, sources = sys.argv[1], sys.argv[2:]
rows = []
for source in sources:
    for r in csv.DictReader(open(source), delimiter="\t"):
        calls = json.loads(r["calls"])
        rows.append({
            "workload": r.get("workload", "bst"), "family": r["family"],
            "mutant": r["mutant"], "property": r["property"],
            "task": f'{r["mutant"]}/{r["property"]}', "search": r["search"],
            "found": int(r["solved"]), "trials": len(calls),
            "median_calls": int(statistics.median(calls)),
            "mean_calls": round(statistics.mean(calls), 1),
        })
meta = [
    {"label": "etna-summary.py", "value": pathlib.Path(__file__).read_text(), "type": "code", "lang": "python"},
    {"label": "Inputs", "value": ", ".join(pathlib.Path(s).name for s in sources)},
    {"label": "Rows", "value": str(len(rows))},
    {"label": "Summarised at", "value": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds")},
]
json.dump({"rows": rows, "meta": meta}, open(out, "w"), indent=1)
print(f"{len(rows)} rows -> {out}")

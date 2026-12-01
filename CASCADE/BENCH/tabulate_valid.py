#!/usr/bin/env python3
"""Tabulate the validation measurements.
usage: python3 -I tabulate_valid.py validation.jsonl > VALIDATION.md"""
import json, sys, statistics, collections
recs = [json.loads(l) for l in open(sys.argv[1])]
meta = recs[0]; end = recs[-1]
rows = [r for r in recs if "family" in r and not r.get("repeat")]
reps = [r for r in recs if "family" in r and r.get("repeat")]
def ms(ns): return f"{ns / 1e6:.3g}"
def spread(r):
    s = r.get("ns_samples")
    if not s: return ""
    return f"{ms(min(s))}–{ms(max(s))} (cold {ms(s[0])}, {len(s)} samples)"
print("# Validation measurements\n")
print(f"Run {meta.get('start')} → {end.get('end')}, {meta.get('cpus')} CPUs, {meta.get('machine')}, other agents sharing the "
      "machine.  One process per row under a 5 GB address-space cap and a 120 s timeout (`run_valid.py`).  Times in "
      "milliseconds: the median of the in-process samples, then the range of the samples and the first (cold) sample.  "
      "`work` is the derived model-P count of the counted check.  Observations on these inputs and this machine, not "
      "bounds.\n")
print("| family | N | n | s | path | result | work | median ms | samples (range) | notes |")
print("|---|---|---|---|---|---|---|---|---|---|")
for r in rows:
    if "ns_median" not in r and "ns_full_check" not in r:
        print(f"| `{r['family']}` | {r['N']} |  |  | {r['path']} | rc {r['rc']} |  |  | wall {r['wall_s']} s |  |"); continue
    if r["path"] == "reuse":
        notes = (f"org once {ms(r['ns_org_once'])} ms (work {r['work_org']}); declarations per question "
                 f"{ms(r['ns_decl_per_question'])} ms (work {r['work_decl']})")
        print(f"| `{r['family']}` | {r['N']} | {r['n']} | {r['s']} | reuse | {r['org_ok']} | {r['work_org'] + r['work_decl'] + 1} | "
              f"{ms(r['ns_full_check'])} |  | {notes} |"); continue
    notes = ""
    if r["path"] == "table":
        notes = (f"ordered {r['ordered']}, parted {r['parted']}, height rounds {r['height_rounds']}; work: order "
                 f"{r['work_order']}, labels {r['work_tables']}, two-label test {r['work_unparted']}, acyclicity+disjointness "
                 f"{r['work_acyc_disj']}, atomic sort {r['work_atom_sort']}, declarations {r['work_decl']}")
    if r["path"] == "fixed":
        notes = f"work: heights {r['work_heights']}, bitmaps {r['work_desc']}, pairs {r['work_disj']}, atomic pairs {r['work_atom']}"
    print(f"| `{r['family']}` | {r['N']} | {r['n']} | {r['s']} | {r['path']} | {r.get('result', '')} | {r.get('work', '')} | "
          f"{ms(r['ns_median'])} | {spread(r)} | {notes} |")
print("\n## Across processes (three runs of the same row)\n")
print("| family | N | path | medians ms (per process) | mean | stdev |")
print("|---|---|---|---|---|---|")
g = collections.OrderedDict()
for r in reps:
    g.setdefault((r["family"], r["N"], r["path"]), []).append(r.get("ns_median", 0) / 1e6)
for (fam, N, path), v in g.items():
    sd = statistics.stdev(v) if len(v) > 1 else 0
    print(f"| `{fam}` | {N} | {path} | {', '.join(f'{x:.3g}' for x in v)} | {statistics.mean(v):.3g} | {sd:.2g} |")

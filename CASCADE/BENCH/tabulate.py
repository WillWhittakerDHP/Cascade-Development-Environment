#!/usr/bin/env python3
"""Tabulate the measurements: per harness row and timed path, the result and the time.
usage: python3 -I tabulate.py measurements.jsonl > MEASUREMENTS.md"""
import re, json, sys, collections
recs = [json.loads(l) for l in open(sys.argv[1])]
def t(r):
    if "ns_median" in r: return r["ns_median"] / 1e6
    if "ns_total" in r: return r["ns_total"] / 1e6 / max(r.get("reps", 1), 1)
    if "ns_ask" in r: return r["ns_ask"] / 1e6
    if "ns_checkWF" in r: return r["ns_checkWF"] / 1e6
    return None
def short(s):
    s = re.sub(r"Cascade\.Answer\.\w+\.", "", str(s).replace("Cascade.Verdict.", "").replace("Cascade.Outcome.", ""))
    s = s.replace("underdetermined { yes := true, no := true, inap := false }", "underdet(y,n)")
    return s[:70]
rows = collections.OrderedDict()
for r in recs:
    if "tree" not in r or r.get("family") == "joint": continue
    key = (r["exe"], " ".join(map(str, r["args"])), r.get("path", ""))
    rows.setdefault(key, {})[r["tree"]] = r
meta = recs[0]; end = recs[-1]
print("# Whole-`ask` measurements\n")
print(f"Run {meta.get('start')} → {end.get('end')}, {meta.get('cpus')} CPUs, {meta.get('machine')}.  One process per row "
      "under a 5 GB address-space cap and a 120 s timeout.  Times are the "
      "harness's own (median of its samples, or total over its repetitions divided by the repetitions), in "
      "milliseconds; `process` rows are whole-process wall seconds.  Observations, not bounds.\n")
print("| harness row | path | result | time |")
print("|---|---|---|---|")
for (exe, args, path), d in rows.items():
    a, b = {}, d.get("candidate", {})
    if path == "process":
        print(f"| `{exe} {args}` | process | rc {b.get('rc')} | {b.get('wall_s')} s |"); continue
    ta, tb = t(a), t(b)
    ra, rb = a.get("result", a.get("checkWF", "")), b.get("result", b.get("checkWF", ""))
    fa = f"{ta:.3g} ms" if ta is not None else "—"; fb = f"{tb:.3g} ms" if tb is not None else "—"
    print(f"| `{exe} {args}` | {path} | {short(rb)} | {fb} |")
    if "ns_wfC" in b:
        print(f"| `{exe} {args}` | validation: table-based check `wfC` |  | {b['ns_wfC'] / 1e6:.3g} ms |")
print("\n## Joint adequacy through `Cascade.ask`\n")
print("| input | reply | whole process, 20 calls |\n|---|---|---|")
for r in recs:
    if r.get("family") == "joint":
        print(f"| `{r['input']}` | {r['reply']} | {r['wall_s']} s |")
print("\nThe per-call median printed by `bench6` is not reported: the compiler may evaluate the pure call once "
      "outside the timing loop, so only the whole-process wall time is a trustworthy upper bound.")

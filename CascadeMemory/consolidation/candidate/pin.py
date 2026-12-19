#!/usr/bin/env python3
"""Write this directory's result files from one finished run of the tools against a candidate foundation.

    pin.py --data DATA --build BUILD --ref-status STATUS.json --first-status STATUS.json
           [--released-data DATA101] [--ref-residuals ../residuals.json] [--previous residuals.json]
           --candidate "REPO at COMMIT" --tree "what the tree is" [--out DIR]

DATA and BUILD are $CASCADE_CONSOLIDATION_DATA and $CASCADE_CONSOLIDATION_BUILD after `tree.py build`,
`finder.py dump`, `finder.py families` and `account.py residuals` on the tree as committed.  --ref-status is the
STATUS.json of the same tree built against the adopted release; --first-status is the STATUS.json of the first
build against the candidate, before any caller was moved.  --released-data is a DATA directory holding a dump
made against the adopted release (only its foundation declarations are read, for foundation-diff.json; without
it that file is left as it is).  --previous is the residuals.json of the last pinned run, to say what changed.

Nothing here decides anything: it copies the account, and counts differences between files the tools wrote.
"""
import argparse, collections, json, pathlib, shutil

HERE = pathlib.Path(__file__).resolve().parent
ap = argparse.ArgumentParser()
for a in ("data", "build", "ref-status", "first-status", "candidate", "tree"):
    ap.add_argument("--" + a, required=True)
ap.add_argument("--released-data")
ap.add_argument("--ref-residuals", default=str(HERE.parent / "residuals.json"))
ap.add_argument("--ref-residuals-what", default="CascadeMemory/consolidation/residuals.json as committed (against the adopted release)")
ap.add_argument("--previous")
ap.add_argument("--previous-what", default="the last pinned candidate run")
ap.add_argument("--out", default=str(HERE))
args = ap.parse_args()
data, build, out = pathlib.Path(args.data), pathlib.Path(args.build), pathlib.Path(args.out)
load = lambda p: json.load(open(p))


def dump(name, obj):
    with open(out / name, "w") as h:
        json.dump(obj, h, indent=1, ensure_ascii=False, sort_keys=False)
        h.write("\n")


def counts(rows):
    return dict(sorted(collections.Counter(v["state"] for v in rows.values()).items()))


def first_error(row):
    e = (row.get("errors") or [{}])[0]
    return {"line": (e.get("pos") or {}).get("line"), "text": (e.get("data") or "")[:600]}


# ---- build.json ----
receipt = load(build / "BUILD.json")
assert receipt.get("state") == "complete", "the build receipt is not complete"
now, ref, first = load(build / "STATUS.json"), load(args.ref_status), load(args.first_status)
build_id = receipt["foundation"]["build_id"]
dump("build.json", {
    "what": "state of every module of CascadeMemory/Successor built against the candidate foundation",
    "foundation": f"{build_id} ({args.candidate})",
    "tree": args.tree,
    "counts": counts(now),
    "on_the_adopted_release": counts(ref),
    "compiled_on_the_adopted_release_and_not_now": sorted(
        k for k in now if now[k]["state"] != "ok" and ref.get(k, {}).get("state") == "ok"),
    "in_the_reference_and_not_in_this_tree": sorted(k for k in ref if k not in now),
    "in_this_tree_and_not_in_the_reference": sorted(k for k in now if k not in ref),
    "first_build_before_any_caller_moved": {
        "counts": counts(first),
        "newly_failed": {k: first_error(v) for k, v in sorted(first.items())
                         if v["state"] == "failed" and ref.get(k, {}).get("state") == "ok"},
        "newly_blocked": {k: v.get("blocked_by") for k, v in sorted(first.items())
                          if v["state"] == "blocked" and ref.get(k, {}).get("state") == "ok"},
    },
    "not_ok": {k: {"state": v["state"], "blocked_by": v.get("blocked_by"),
                   "error": first_error(v) if v["state"] == "failed" else None}
               for k, v in sorted(now.items()) if v["state"] != "ok"},
})

# ---- the account, copied ----
for f in ("RESIDUALS.md", "residuals.json"):
    shutil.copyfile(data / "account" / f, out / f)
res = {f["id"]: f for f in load(data / "account" / "residuals.json")}
names = lambda f: [m["name"] if isinstance(m, dict) else m for m in f["members"]]
by_status = lambda fs: dict(sorted(collections.Counter(f["status"] for f in fs.values()).items()))


def against(path, what):
    old = {f["id"]: f for f in load(path)}
    return {
        "reference": {"what": what, "families": len(old), "by_status": by_status(old)},
        "no_longer_reported": {i: {"class": f["class"], "status_there": f["status"], "members": names(f)}
                               for i, f in sorted(old.items()) if i not in res},
        "new_ids": {i: {"class": f["class"], "status": f["status"], "members": names(f)}
                    for i, f in sorted(res.items()) if i not in old},
        "status_changed": {i: {"there": old[i]["status"], "now": f["status"], "members": names(f)}
                           for i, f in sorted(res.items()) if i in old and old[i]["status"] != f["status"]},
    }


comparison = {"candidate": {"foundation": build_id, "families": len(res), "by_status": by_status(res)},
              "against_the_adopted_release": against(args.ref_residuals, args.ref_residuals_what)}
if args.previous:
    comparison["against_the_previous_candidate_run"] = against(args.previous, args.previous_what)
dump("comparison.json", comparison)

# ---- the families the adopted-release account marks "merged on the foundation candidate" ----
fams = {f["id"]: f for f in load(data / "families" / "families.json")["families"]}
idx = load(data / "dump" / "INDEX.json")
alive_names = set()
for u in idx["units"].values():
    p = data / "dump" / u["dump"] if u.get("dump") else None
    if p and p.is_file():
        for line in open(p):
            try:
                alive_names.add(json.loads(line)["name"])
            except ValueError:
                pass
of_member = collections.defaultdict(list)
for f in fams.values():
    for n in names(f):
        of_member[n].append(f["id"])
rows, totals = [], collections.Counter()
for it in load(args.ref_residuals):
    if it["status"] != "merged on the foundation candidate":
        continue
    was = names(it)
    alive = [n for n in was if n in alive_names]
    related = collections.defaultdict(list)
    for n in alive:
        for fid in of_member[n]:
            related[fid].append(n)
    still = {fid: ns for fid, ns in related.items() if len(ns) >= 2}
    same = fams.get(it["id"])
    outcome = ("stands" if same and set(names(same)) >= set(was) else "shrunk" if same or still else "disappeared")
    totals[outcome] += 1
    rows.append({"id": it["id"], "class": it["class"], "was": was, "outcome": outcome,
                 "members_gone": [n for n in was if n not in alive_names], "members_alive": alive,
                 "same_id_members_now": names(same) if same else None,
                 "other_families_relating_members": [
                     {"id": fid, "class": fams[fid]["class"], "members": names(fams[fid])}
                     for fid in still if fid != it["id"]]})
dump("families-candidate.json", {
    "what": f"the families that {args.ref_residuals_what} marks 'merged on the foundation candidate', "
            "each as disappeared, shrunk or standing in this run",
    "totals": dict(sorted(totals.items())), "families": rows})

# ---- foundation-diff.json ----
def foundation_decls(d):
    i = load(d / "dump" / "INDEX.json")
    found = {}
    for u in i["units"].values():
        if u.get("tier") == "foundation" and u.get("dump") and (d / "dump" / u["dump"]).is_file():
            for line in open(d / "dump" / u["dump"]):
                try:
                    x = json.loads(line)
                except ValueError:
                    continue
                t, v = x.get("type") or {}, x.get("value") or x.get("body") or {}
                found[x["name"]] = (x.get("kind"), t.get("d"), v.get("d") if isinstance(v, dict) else None,
                                    bool(x.get("auxiliary")))
    return found, i.get("foundation")


if args.released_data:
    A, a_id = foundation_decls(pathlib.Path(args.released_data))
    B, b_id = foundation_decls(data)
    written = lambda F, n: not F[n][3]
    dump("foundation-diff.json", {
        "what": "adopted declarations (written, not generated) of the adopted release against the candidate, "
                "by name, from the two finder dumps",
        "released": a_id, "candidate": b_id,
        "removed": sorted(n for n in A if n not in B and written(A, n)),
        "added": sorted(n for n in B if n not in A and written(B, n)),
        "same_name_other_statement": sum(1 for n in A if n in B and written(A, n) and A[n][1] != B[n][1]),
        "definitions_same_type_other_body": sorted(
            n for n in A if n in B and written(A, n) and A[n][0] == "definition"
            and A[n][1] == B[n][1] and A[n][2] != B[n][2])})
print("build", counts(now), "| families", len(res), by_status(res), "| candidate-dependent", dict(totals))

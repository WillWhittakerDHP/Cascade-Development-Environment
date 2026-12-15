#!/usr/bin/env python3
"""A reproducible, read-only inventory of the structural sweep for Phase C (CE-23), grouped into cleanup groups.

    python3 scripts/c_inventory.py [--json OUT.json] [--md OUT.md]

Reads every lead of the latest sweep with sweep_candidates(state="all"), which never marks a lead (state="new" would
mark what it returns as presented), over REST with $CASCADE_LAB_URL (default https://api.cascadelab.dev) and
$CASCADE_LAB_TOKEN. Writes nothing to the server.

Groups are connected components of leads that share a declaration, then labelled by the members' common namespace.
A group is a place to look, not a finding: the sweep is syntactic, and whether two statements are the same
mathematics is the consolidator's question. Adopted and experimental material are kept apart in every group.
"""
import argparse
import collections
import json
import os
import sys
import urllib.request

URL = os.environ.get("CASCADE_LAB_URL", "https://api.cascadelab.dev").rstrip("/")


def fetch():
    out, off = [], 0
    while True:
        req = urllib.request.Request(f"{URL}/api/v1/sweep_candidates", method="POST",
                                     data=json.dumps({"state": "all", "limit": 100, "offset": off}).encode(),
                                     headers={"Authorization": f"Bearer {os.environ['CASCADE_LAB_TOKEN']}",
                                              "Content-Type": "application/json", "User-Agent": "cascade-c-inventory"})
        with urllib.request.urlopen(req, timeout=120) as r:
            d = json.load(r)
        if not d.get("ok"):
            sys.exit(f"sweep_candidates refused: {d.get('error')}")
        res = d["result"]
        out += res["results"]
        off += len(res["results"])
        if not res["results"] or off >= res["total"]:
            return {"run": res["run"], "at": res["at"], "inputs": res["inputs"], "results": out}


def corpus(m):
    return "adopted" if not m["corpus"].startswith("experimental") else "experimental"


def namespace(name, depth=2):
    parts = name.split(".")
    return ".".join(parts[:min(depth, len(parts) - 1)]) or parts[0]


def groups(leads):
    parent = list(range(len(leads)))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    by_name = collections.defaultdict(list)
    for i, l in enumerate(leads):
        if l["kind"] == "mathlib_shaped":       # single-member leads about Mathlib: their own pile
            continue
        for m in l["members"]:
            by_name[m["name"]].append(i)
    for ids in by_name.values():
        for j in ids[1:]:
            parent[find(j)] = find(ids[0])
    comp = collections.defaultdict(list)
    for i, l in enumerate(leads):
        comp[("mathlib_shaped", namespace(l["members"][0]["name"])) if l["kind"] == "mathlib_shaped" else find(i)].append(l)
    out = []
    for key, ls in comp.items():
        names = sorted({m["name"] for l in ls for m in l["members"]})
        spaces = collections.Counter(namespace(n) for n in names)
        out.append({"label": ("Mathlib-shaped: " if isinstance(key, tuple) else "") + spaces.most_common(1)[0][0],
                    "kinds": dict(collections.Counter(l["kind"] for l in ls)),
                    "material": sorted({corpus(m) for l in ls for m in l["members"]}),
                    "adopted": sorted({m["name"] for l in ls for m in l["members"] if corpus(m) == "adopted"}),
                    "experimental": sorted({m["name"] for l in ls for m in l["members"] if corpus(m) != "adopted"}),
                    "states": dict(collections.Counter(l["ledger"]["state"] for l in ls)),
                    "fingerprints": sorted(l["fingerprint"] for l in ls)})
    out.sort(key=lambda g: (g["label"].startswith("Mathlib-shaped"), g["material"] != ["adopted"],
                            -len(g["fingerprints"]), g["label"]))
    return out


def markdown(inv, gs):
    i = inv["inputs"]
    lines = [f"# Structural cleanup inventory (sweep run {inv['run']}, {inv.get('at', '?')})", "",
             f"Build {i['build_id']}; experimental generation {i['experimental_generation']} "
             f"({i['experimental_declarations']} declarations); {i['question_count']} open questions. "
             f"{len(inv['results'])} leads, read with state=\"all\" (nothing marked). Groups share a declaration; "
             "a group is a place to look, never a finding.", "",
             "## By namespace", "", "| Namespace | Groups | Leads | Material |", "|---|---|---|---|"]
    roll = collections.defaultdict(lambda: [0, 0, set()])
    for g in gs:
        r = roll[g["label"]]
        r[0] += 1; r[1] += len(g["fingerprints"]); r[2] |= set(g["material"])
    for lab, (ng, nl, mat) in sorted(roll.items(), key=lambda x: (x[0].startswith("Mathlib-shaped"), -x[1][1])):
        lines.append(f"| {lab} | {ng} | {nl} | {'+'.join(sorted(mat))} |")
    lines += ["", "## Groups", "", "| Group | Leads by kind | Material | Adopted | Experimental |", "|---|---|---|---|---|"]
    for g in gs:
        k = ", ".join(f"{a} {b}" for a, b in sorted(g["kinds"].items()))
        lines.append(f"| {g['label']} | {k} | {'+'.join(g['material'])} | {len(g['adopted'])} | {len(g['experimental'])} |")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--json")
    ap.add_argument("--md")
    ap.add_argument("--from-file", help="an inventory JSON written earlier, instead of reading the server")
    a = ap.parse_args()
    inv = json.load(open(a.from_file)) if a.from_file else fetch()
    gs = groups(inv["results"])
    if a.json:
        json.dump({**inv, "groups": gs}, open(a.json, "w"), indent=1)
    md = markdown(inv, gs)
    if a.md:
        open(a.md, "w").write(md)
    else:
        sys.stdout.write(md)

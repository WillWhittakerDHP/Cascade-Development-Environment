#!/usr/bin/env python3
"""Research and maintained files whose compiled declarations reference the adopted names that a further
foundation change would touch: the walks, the request syntax, the verdict definitions.

    uses.py DATA [--json OUT]        DATA is $CASCADE_CONSOLIDATION_DATA after `finder.py dump`

Read from the elaborated terms of the dump (types, bodies and proofs), so a use through `open`, dot notation or
an instance is found and a mention in prose is not.  The verdict definitions are read from the dump too: every
adopted definition whose body is an application of `Cascade.Verdict.ofPoss`.  Files that do not compile are not
in the dump; search their text separately.
"""
import json, pathlib, re, sys

data = pathlib.Path(sys.argv[1])
idx = json.load(open(data / "dump/INDEX.json"))
WALKS = re.compile(r"^(Prep\.GEdge\.Walk|Prep\.GWalk|Reduce\.UWalk|Ops\.LinkQ|Cascade\.Standin\.ULinkQ)(\.|$)|(^|\.)(gwalk|uwalk|linkQ|ulinkQ|walk)_[A-Za-z_']*$")
SYNTAX = re.compile(r"^(Cascade\.XFml|Prep\.RFml|Cascade\.XQuestion|Prep\.Request)(\.|$)")


def consts(d):
    out = set()

    def walk(x):
        if isinstance(x, dict):
            for k, v in x.items():
                if k == "c" and isinstance(v, list):
                    out.update(s for s in v if isinstance(s, str))
                else:
                    walk(v)
        elif isinstance(x, list):
            for v in x:
                walk(v)
    walk(d)
    return out


def lines(u):
    p = data / "dump" / u["dump"]
    if p.is_file():
        for line in open(p):
            try:
                yield json.loads(line)
            except ValueError:
                pass


foundation = set()
verdicts = set()
for u in idx["units"].values():
    if u.get("tier") == "foundation" and u.get("dump"):
        for d in lines(u):
            foundation.add(d["name"])
            if d.get("kind") == "definition" and not d.get("auxiliary") and (d.get("body") or {}).get("head") == "Cascade.Verdict.ofPoss":
                verdicts.add(d["name"])
AREAS = {"walks": lambda c: bool(WALKS.search(c)), "syntax": lambda c: bool(SYNTAX.search(c)),
         "verdict": lambda c: c in verdicts or c == "Cascade.Verdict.ofPoss"}
res = {a: {} for a in AREAS}
for u in idx["units"].values():
    if u.get("tier") == "foundation" or not u.get("dump"):
        continue
    cs = set()
    for d in lines(u):
        cs |= consts(d)
    cs &= foundation
    for a, hit in AREAS.items():
        h = sorted(c for c in cs if hit(c))
        if h:
            res[a][u.get("file")] = h
doc = {"foundation": idx.get("foundation"), "verdict_definitions": sorted(verdicts), "users": res}
for a in AREAS:
    print("==", a, len(res[a]), "files")
    for f in sorted(res[a]):
        print("  ", f, "|", ", ".join(res[a][f]))
if "--json" in sys.argv:
    json.dump(doc, open(sys.argv[sys.argv.index("--json") + 1], "w"), indent=1, ensure_ascii=False, sort_keys=True)

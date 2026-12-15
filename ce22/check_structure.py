"""Validate ce22/structure.json: it parses, the closure lists total 639 distinct names over 24 modules,
and the part counts match `counts.partition`. Every interpreted edge's rests_on extracted ids exist."""
import json, pathlib
d = json.loads(pathlib.Path(__file__).with_name("structure.json").read_text())
cl = d["which_functional_closure"]
names, mods, parts = set(), set(), {}
for part in ("contract", "routes", "setting_frame", "proof"):
    n = 0
    for m, ns in cl[part].items():
        mods.add(m)
        for x in ns:
            names.add(x if x.startswith("Inquiry.") else "Cascade." + x)
            n += 1
    parts[part] = n
print("distinct names", len(names), "modules", len(mods), "parts", parts)
assert len(names) == 639 and len(mods) == 24
assert parts == d["counts"]["partition"], (parts, d["counts"]["partition"])
ids = {e["id"] for e in d["edges"]["extracted"]} | {e["id"] for e in d["edges"]["interpreted"]}
for e in d["edges"]["interpreted"]:
    for r in e["rests_on"]:
        if r[:1] in "ei" and r[1:].isdigit():
            assert r in ids, r
print("ok")

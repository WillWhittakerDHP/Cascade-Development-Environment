import json, pathlib
p = pathlib.Path(__file__).with_name("structure.json")
S = json.loads(p.read_text())
up = sum(len(v) for v in S["upstream_by_module"].values())
dn = sum(len(v) for v in S["downstream_by_module"].values())
print("keys:", sorted(S))
print("upstream listed:", up, "downstream listed:", dn)
assert dn == S["root"]["downstream_count"] == 192
assert up == 374
print("ok")

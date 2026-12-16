import json, pickle, re, sys, collections as C
D = sys.argv[1]
rows = pickle.load(open(f"{D}/rows.pkl", "rb"))
S = pickle.load(open(f"{D}/struct.pkl", "rb"))
blobs = pickle.load(open(f"{D}/blobs.pkl", "rb"))
inst, card_insts = S["inst"], S["card_insts"]
COMM = re.compile(r"(B1-?A\d\d|B3-?A\d\d|B\d{3}|A\d{3}|RR-?\d+|CE-?\d+|C\d{3}|CT-?\d+)")
def comm(name, path):
    m = COMM.search(name) or COMM.search(path or "")
    return m.group(1).replace("-", "") if m else name.split(".")[0]
out = {}
ok = [r for r in rows if r["status"] in ("exp_ok", "exp_ok_suffix")]
out["citation_rows"] = len(rows)
out["exp_rows_resolved"] = len(ok)
out["exp_distinct_pins(commit,path)"] = len({(r["src"], r["path"]) for r in ok})
out["exp_distinct_blobs"] = len({r["blob"] for r in ok})
out["exp_distinct_paths"] = len({r["path"] for r in ok})
out["exp_distinct_commits"] = len({r["src"] for r in ok})
X = [k for k in inst if k[0] == "X"]
names = C.defaultdict(set); stmts = C.defaultdict(set); blob_of = C.defaultdict(set)
for k in X:
    names[k[2]].add(k[1]); stmts[k[2]].add(inst[k]["d"]["stmt_norm"])
out["exp_instances(decl@blob)"] = len(X)
out["exp_distinct_decl_names"] = len(names)
out["exp_distinct_(name,statement)"] = sum(len(v) for v in stmts.values())
multi = {n: v for n, v in names.items() if len(v) > 1}
out["names_cited_at_>1_blob"] = len(multi)
out["of_which_statement_identical"] = sum(1 for n in multi if len(stmts[n]) == 1)
out["of_which_statement_changed"] = sum(1 for n in multi if len(stmts[n]) > 1)
out["max_blobs_for_one_name"] = max((len(v), n) for n, v in names.items())
# cards citing the same name at different blobs
name_cards = C.defaultdict(lambda: C.defaultdict(set))
for c, ks in card_insts.items():
    for k in ks:
        if k[0] == "X": name_cards[k[2]][k[1]].add(c)
split = [(n, {b: sorted(cs) for b, cs in d.items()}) for n, d in name_cards.items() if len(d) > 1]
out["names_whose_citing_cards_pin_different_blobs"] = len(split)
# paths: how many distinct blobs per path cited
pb = C.defaultdict(set)
for r in ok: pb[r["path"]].add(r["blob"])
out["paths_cited_at_>1_revision"] = sum(1 for v in pb.values() if len(v) > 1)
out["path_revision_hist"] = dict(sorted(C.Counter(min(len(v), 6) for v in pb.values()).items()))
# same file content under different paths (copies)
bp = C.defaultdict(set)
for k in X: bp[k[1]].add(inst[k]["path"])
# identical statements across different names/commissions (statement duplicates)
st_groups = C.defaultdict(set)
for k in X + [k for k in inst if k[0] == "A"]:
    s = inst[k]["d"]["stmt_norm"]
    if len(s) < 50: continue
    st_groups[s].add(k[2])
cross = []
for s, ns in st_groups.items():
    if len(ns) < 2: continue
    cs = {comm(n, "") for n in ns}
    if len(cs) >= 2: cross.append((sorted(ns), s[:200]))
out["identical_statements_under_different_names_across_commissions"] = len(cross)
# local definitions duplicated across commissions: fingerprint on statement text with namespace stripped + body tokens
fp = C.defaultdict(set)
for b, f in blobs.items():
    for d in f["decls"]:
        if d["kind"] in ("def", "abbrev", "structure", "inductive") and d["name"]:
            body = " ".join(t.split(".")[-1] for t in d["body_toks"])
            key = (d["kind"], d["stmt_norm"], body)
            if len(d["stmt_norm"]) + len(body) < 30: continue
            fp[key].add((d["name"], comm(d["name"], f["path"])))
# restrict to definitions referenced by cited statements
cited_objs = set(o for w in S["OBJ"].values() for o in w)
dup_defs = []
for key, ns in fp.items():
    cs = {c for _, c in ns}; nm = {n for n, _ in ns}
    if len(cs) >= 2 and len({n.split(".")[-1] for n in nm}) >= 1 and nm & cited_objs:
        dup_defs.append((sorted(nm), key[0], key[1][:160]))
out["cited_local_definitions_with_identical_copies_in_other_commissions"] = len(dup_defs)
json.dump({"stats": out, "cross": cross, "dup_defs": dup_defs, "split": split[:400],
           "multi": {n: sorted(v) for n, v in multi.items()}}, open(f"{D}/revisions.json", "w"), indent=0, default=list)
print(json.dumps(out, indent=1, default=list))
for x in cross[:8]: print("STMT", x[0][:4], "|", x[1][:140])
for x in sorted(dup_defs, key=lambda x: -len(x[0]))[:10]: print("DEF", x[0][:5], x[1], "|", x[2][:100])

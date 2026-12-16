import re, json, pickle, subprocess, sys, collections as C
D = sys.argv[1]; REPO = sys.argv[2]
src = [json.loads(l) for l in open(f"{D}/sources.jsonl")]
errs = [s for s in src if "error" in s]
blobs = pickle.load(open(f"{D}/blobs.pkl", "rb"))
ad = pickle.load(open(f"{D}/adopted_v1.0.1.pkl", "rb"))
ad0 = pickle.load(open(f"{D}/adopted_v1.0.0.pkl", "rb"))
adopted = {d["name"]: (p, d) for p, f in ad.items() for d in f["decls"] if d["name"]}
adopted0 = {d["name"]: (p, d) for p, f in ad0.items() for d in f["decls"] if d["name"]}
# blob lookup by (commit,path)
cache = {}
def blob_at(commit, path):
    k = (commit, path)
    if k not in cache:
        r = subprocess.run(["git", "-C", REPO, "rev-parse", "-q", "--verify", f"{commit}:{path}"], capture_output=True, text=True)
        cache[k] = r.stdout.strip() or None
    return cache[k]
rows = []
for s in src:
    if "error" in s: continue
    for L in s.get("lean") or []:
        rows.append({"card": s["id"], "decl": L.get("decl"), "source": L.get("source"), "build": L.get("build"), "path": L.get("path"), "via": "lean"})
    for L in s.get("indexed_lean") or []:
        rows.append({"card": s["id"], "decl": L.get("decl"), "source": L.get("source"), "build": L.get("build"), "path": L.get("path"), "via": "indexed"})
tree_cache = {}
def lean_tree(commit):
    if commit not in tree_cache:
        out = subprocess.run(["git","-C",REPO,"ls-tree","-r",commit],capture_output=True,text=True).stdout
        tree_cache[commit] = [(l.split()[2], l.split("\t",1)[1]) for l in out.splitlines() if l.endswith(".lean")]
    return tree_cache[commit]
by_name = C.defaultdict(set)
for sha, f in blobs.items():
    for d in f["decls"]:
        if d["name"]: by_name[d["name"]].add(sha)
def find_in(shas, decl):
    short = decl.split(".")[-1]
    exact = [sh for sh in shas if sh in blobs and any(d["name"] == decl for d in blobs[sh]["decls"])]
    if exact: return exact, "exact"
    suf = [sh for sh in shas if sh in blobs and any(d["name"].endswith("."+short) and (decl.endswith(d["name"]) or d["name"].endswith(decl.split(".",1)[-1])) for d in blobs[sh]["decls"])]
    return suf, "suffix"
status = C.Counter()
for r in rows:
    src_ = r["source"] or ""
    b_ = (r["build"] or "")
    if not src_ and re.fullmatch(r"(exp:)?[0-9a-f]{7,40}", b_):
        src_ = "exp:" + b_.removeprefix("exp:"); r["source_derived"] = True
    if src_.startswith("exp:") and len(src_) < 44:
        full = subprocess.run(["git","-C",REPO,"rev-parse","-q","--verify",src_[4:]+"^{commit}"],capture_output=True,text=True).stdout.strip()
        if full: src_ = "exp:"+full
    r["src"] = src_
    if src_.startswith("exp:"):
        commit = src_[4:]
        b = blob_at(commit, r["path"]) if r["path"] else None
        if not r["path"]:
            t = lean_tree(commit)
            hits, how = find_in([sh for sh, _ in t], r["decl"])
            if len(hits) >= 1:
                b = hits[0]; r["path"] = dict(t)[b]; r["path_inferred"] = how + ("" if len(hits)==1 else f":{len(hits)}")
        r["blob"] = b
        if not b:
            r["status"] = "exp_unresolved_path"
        elif b not in blobs:
            r["status"] = "exp_blob_not_indexed"
        else:
            names = {d["name"] for d in blobs[b]["decls"]}
            short = r["decl"].split(".")[-1]
            if r["decl"] in names: r["status"] = "exp_ok"
            elif any(n.endswith("." + short) or n == short for n in names): r["status"] = "exp_ok_suffix"
            else: r["status"] = "exp_decl_not_found_in_file"
    elif src_.startswith("archive:"):
        r["status"] = "archive"
    else:
        n = r["decl"]
        if n in adopted: r["status"] = "adopted_1.0.1"
        elif n in adopted0: r["status"] = "adopted_1.0.0_only"
        elif src_.startswith("archive:"): r["status"] = "archive_only"
        elif r["path"] and not r["path"].startswith("NATIVE"):
            hs = {sh for sh in by_name.get(n, ()) if blobs[sh]["path"] == r["path"]} or set(by_name.get(n, ()))
            r["status"] = "pinless_candidates_%d" % min(len(hs), 3) if hs else "pinless_not_in_history"; r["cands"] = sorted(hs)
        else:
            hs = set(by_name.get(n, ()))
            if not hs:
                short = n.split(".")[-1]
                hs = {sh for nm, ss in by_name.items() if nm.endswith("."+short) and n.endswith(nm.split(".",1)[-1]) for sh in ss}
            r["status"] = ("pinless_candidates_%d" % min(len(hs), 3)) if hs else "not_found_anywhere"; r["cands"] = sorted(hs)
    status[r["status"]] += 1
pickle.dump(rows, open(f"{D}/rows.pkl", "wb"))
print("cards pulled", len(src), "errors", len(errs))
print("citation rows", len(rows), "cards", len({r['card'] for r in rows}))
for k, v in status.most_common(): print(f"  {v:5d} {k}")
import random; random.seed(1)
for st in ("not_found_anywhere","pinless_not_in_history","archive_only","exp_unresolved_path","exp_decl_not_found_in_file","exp_blob_not_indexed"):
    xs=[r for r in rows if r["status"]==st]
    print(st, [(r["decl"], r["build"], r["path"]) for r in random.sample(xs, min(5,len(xs)))])
print(C.Counter((r["source"] or "None")[:8] for r in rows).most_common(8))
print(C.Counter(r["build"] for r in rows if not (r["source"] or "").startswith("exp:")).most_common(8))

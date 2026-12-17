"""CE-25 structural pass: resolve statement objects of every cited declaration, then compare groupings."""
import json, pickle, re, subprocess, sys, math, collections as C
D = sys.argv[1]; REPO = sys.argv[2]
rows = pickle.load(open(f"{D}/rows.pkl", "rb"))
blobs = pickle.load(open(f"{D}/blobs.pkl", "rb"))
ad = pickle.load(open(f"{D}/adopted_v1.0.1.pkl", "rb"))
ad0 = pickle.load(open(f"{D}/adopted_v1.0.0.pkl", "rb"))
atlas = json.load(open(f"{D}/latest.json"))

ADOPT = {}
for tagd, tag in ((ad0, "1.0.0"), (ad, "1.0.1")):
    for p, f in tagd.items():
        for d in f["decls"]:
            if d["name"]:
                ADOPT[d["name"]] = dict(d, file=p, tag=tag, imports=f["imports"])
OBJ_KINDS = {"def", "abbrev", "structure", "inductive", "class", "opaque", "axiom"}

tree_cache = {}
def tree(commit):
    if commit not in tree_cache:
        out = subprocess.run(["git", "-C", REPO, "ls-tree", "-r", commit], capture_output=True, text=True).stdout
        tree_cache[commit] = {l.split("\t", 1)[1]: l.split()[2] for l in out.splitlines() if l.endswith(".lean")}
    return tree_cache[commit]

def mod_to_paths(m, t):
    rel = m.replace(".", "/") + ".lean"
    return [p for p in t if p == rel or p.endswith("/" + rel)]

env_cache = {}
def env_for(blob, commit):
    """names visible from experimental blob at commit: own decls + imported experimental files (transitively)."""
    k = (blob, commit)
    if k in env_cache: return env_cache[k]
    names = {}
    seen = set(); stack = [blob]
    t = tree(commit) if commit else {}
    while stack:
        b = stack.pop()
        if b in seen or b not in blobs: continue
        seen.add(b)
        for d in blobs[b]["decls"]:
            if d["name"] and d["name"] not in names:
                names[d["name"]] = (b, d)
        for m in blobs[b]["imports"]:
            if m.startswith(("Mathlib", "Std", "Lean", "Init", "Batteries", "Aesop", "Qq")): continue
            for p in mod_to_paths(m, t):
                if not p.startswith("NATIVE") and t[p] not in seen:
                    stack.append(t[p])
    env_cache[k] = names
    return names

def prefixes(ns):
    parts = ns.split(".") if ns else []
    return [".".join(parts[:i]) for i in range(len(parts), 0, -1)]

def resolve(tok, d, local):
    cands = []
    for p in prefixes(d["ns"]) + d.get("opens", []):
        cands.append(p + "." + tok)
    cands.append(tok)
    # namespace-qualified opens: open A in B — also try prefixes of opens
    for c in cands:
        if "." not in c and (len(c) <= 4 or c[0].islower() and len(c) <= 6):
            continue
        if c in local:
            b, x = local[c]
            return ("X", c, x)
        if c in ADOPT:
            return ("A", c, ADOPT[c])
    return None

# ---- cited declaration instances
inst = {}            # key -> info
card_insts = C.defaultdict(set)
for r in rows:
    st = r["status"]
    if st in ("exp_ok", "exp_ok_suffix") and r.get("blob"):
        b = r["blob"]; commit = r["src"][4:]
        ds = [d for d in blobs[b]["decls"] if d["name"] == r["decl"]] or \
             [d for d in blobs[b]["decls"] if d["name"] and d["name"].endswith("." + r["decl"].split(".")[-1])]
        if not ds: continue
        d = ds[0]; key = ("X", b, d["name"])
        inst.setdefault(key, {"d": d, "blob": b, "commit": commit, "path": blobs[b]["path"], "tier": "experimental"})
        card_insts[r["card"]].add(key)
    elif st == "adopted_1.0.1":
        d = ADOPT[r["decl"]]; key = ("A", None, r["decl"])
        inst.setdefault(key, {"d": d, "blob": None, "commit": None, "path": d["file"], "tier": "adopted"})
        card_insts[r["card"]].add(key)

def objects_of(key, depth_w=0.5):
    """objects in the statement (weight 1) and objects in those objects' signatures (weight depth_w)."""
    I = inst[key]; d = I["d"]
    local = env_for(I["blob"], I["commit"]) if I["tier"] == "experimental" else {}
    w = C.Counter()
    refs = []
    for tok in d["stmt_toks"]:
        x = resolve(tok, d, local)
        if not x: continue
        tier, name, dd = x
        if name == d["name"]: continue
        refs.append(name)
        if dd["kind"] in OBJ_KINDS:
            w[name] = max(w[name], 1.0)
            # one level: the object's own statement objects
            loc2 = local if tier == "X" else {}
            for t2 in dd["stmt_toks"] + (dd["body_toks"] if dd["kind"] in ("abbrev", "def") and len(dd["body_toks"]) < 40 else []):
                y = resolve(t2, dd, loc2)
                if y and y[1] != name and y[2]["kind"] in OBJ_KINDS:
                    w[y[1]] = max(w[y[1]], depth_w)
    return w, refs

OBJ = {}; REFS = {}
for k in inst:
    OBJ[k], REFS[k] = objects_of(k)

# document frequency over instances, by object name
df = C.Counter()
for k, w in OBJ.items():
    for o in w: df[o] += 1
N = len(OBJ)
idf = {o: math.log((N + 1) / (c + 1)) + 0.0 for o, c in df.items()}

pickle.dump({"inst": inst, "card_insts": dict(card_insts), "OBJ": OBJ, "REFS": REFS, "idf": idf, "df": df}, open(f"{D}/struct.pkl", "wb"))
print("instances", len(inst), "experimental", sum(1 for k in inst if k[0] == "X"), "adopted", sum(1 for k in inst if k[0] == "A"))
print("cards with instances", len(card_insts))
noobj = sum(1 for k, w in OBJ.items() if not w)
print("instances with no resolved statement object", noobj)
print("distinct objects", len(df))
print("most ubiquitous objects:", [(o, c) for o, c in df.most_common(25)])

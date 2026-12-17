import json, pickle, sys, collections as C
D = sys.argv[1]
a = json.load(open(f"{D}/latest.json")); cards = a["cards"]; by = {c["id"]: c for c in cards}
NBL = [n["label"] for n in a["neighbourhoods"]]
S = pickle.load(open(f"{D}/struct.pkl", "rb")); P = pickle.load(open(f"{D}/compare.pkl", "rb"))
rows = pickle.load(open(f"{D}/rows.pkl", "rb"))
sys.path.insert(0, "tools"); sys.argv = [sys.argv[0], D]
from structure_names import ADOPTED_NAMES
groups = []
for i, cm in enumerate(P["comms"]):
    obj = C.Counter()
    for c in cm:
        for o, w in P["V"][c].items(): obj[o] += w
    nbs = C.Counter(NBL[by[c]["n"]] for c in cm); ors = C.Counter((by[c]["o"] or ["—"])[0] for c in cm)
    groups.append({"g": i, "size": len(cm), "objects": [[o, round(w, 1), o in ADOPTED_NAMES] for o, w in obj.most_common(8)],
                   "neighbourhoods": nbs.most_common(), "commissions": ors.most_common(), "cards": cm})
cardout = {}
st = C.defaultdict(C.Counter)
for r in rows: st[r["card"]][r["status"]] += 1
for c in cards:
    cid = c["id"]
    ks = sorted(S["card_insts"].get(cid, ()))
    cardout[cid] = {"t": c["t"], "k": c["k"], "g": c["g"], "v": c["v"], "o": c["o"], "nb": NBL[c["n"]], "sg": P["struct_of"].get(cid),
                    "decls": [[k[2], S["inst"][k]["path"], S["inst"][k]["tier"], S["inst"][k]["d"]["stmt_norm"][:400],
                               [o for o, _ in S["OBJ"][k].most_common(6)]] for k in ks[:12]],
                    "ndecls": len(ks), "cite_status": dict(st.get(cid, {}))}
json.dump({"groups": groups, "cards": cardout, "neighbourhoods": NBL, "edition": a["commit"]}, open(f"{D}/explore.json", "w"), separators=(",", ":"))
import os; print(os.path.getsize(f"{D}/explore.json"))

import json, pickle, re, sys, math, collections as C
import os; sys.path.insert(0, os.path.dirname(__file__)); import numpy as np, networkx as nx
from sklearn.metrics import normalized_mutual_info_score as NMI, adjusted_rand_score as ARI
D = sys.argv[1]
S = pickle.load(open(f"{D}/struct.pkl", "rb"))
atlas = json.load(open(f"{D}/latest.json"))
cards = atlas["cards"]; idx = {c["id"]: i for i, c in enumerate(cards)}
nbh_of = {}
# neighbourhood membership: atlas JSON gives neighbourhoods by index on cards? find field
nb_field = None
for c in cards:
    for k in ("h", "nb", "n"):
        if k in c: nb_field = k; break
    break
NBL = [n["label"] for n in atlas["neighbourhoods"]]
for c in cards:
    nbh_of[c["id"]] = NBL[c["n"]] if isinstance(c.get("n"), int) and c["n"] < len(NBL) else "?"
inst, card_insts, OBJ, idf = S["inst"], S["card_insts"], S["OBJ"], S["idf"]

COMM = re.compile(r"(B1A\d\d|B3-?A\d\d|B\d{3}|A\d{3}|RR-?\d+|CE-?\d+|C\d{3}|CT-?\d+|N\d)")
def commission_ns(key):
    name, path = key[2], inst[key]["path"]
    if key[0] == "A": return "adopted:" + path.split("/")[2] if path.count("/") >= 3 else "adopted"
    m = COMM.search(name) or COMM.search(path)
    return m.group(1).replace("-", "") if m else "ns:" + name.split(".")[0]

# card vectors
vocab = {}
ADOPTED_ONLY = len(sys.argv) > 2 and sys.argv[2] == "adopted"
from structure_names import ADOPTED_NAMES
def vec(card):
    v = C.Counter()
    for k in card_insts.get(card, ()):
        for o, w in OBJ[k].items():
            if ADOPTED_ONLY and o not in ADOPTED_NAMES: continue
            v[o] += w * idf[o]
    return v
V = {c: vec(c) for c in card_insts}
V = {c: v for c, v in V.items() if v}
def norm(v): return math.sqrt(sum(x * x for x in v.values()))
NV = {c: norm(v) for c, v in V.items()}
ids = sorted(V)
# inverted index for cosine
inv = C.defaultdict(list)
for c in ids:
    for o, w in V[c].items(): inv[o].append((c, w))
sim = {}
for c in ids:
    acc = C.Counter()
    for o, w in V[c].items():
        if len(inv[o]) > 300: continue
        for d, w2 in inv[o]:
            if d != c: acc[d] += w * w2
    sim[c] = {d: s / (NV[c] * NV[d]) for d, s in acc.items()}
# kNN graph
G = nx.Graph(); G.add_nodes_from(ids)
for c in ids:
    for d, s in sorted(sim[c].items(), key=lambda x: -x[1])[:8]:
        if s >= 0.15: G.add_edge(c, d, weight=max(G.get_edge_data(c, d, {}).get("weight", 0), s))
comms = nx.community.louvain_communities(G, weight="weight", resolution=1.0, seed=42)
struct_of = {}
for i, cm in enumerate(sorted(comms, key=len, reverse=True)):
    for c in cm: struct_of[c] = i

# alternative groupings per card
def majority(xs):
    return C.Counter(xs).most_common(1)[0][0] if xs else "?"
ns_of = {c: majority([commission_ns(k) for k in card_insts[c]]) for c in ids}
orig_of = {c: (cards[idx[c]]["o"] or ["?"])[0] for c in ids}
nb_of = {c: nbh_of[c] for c in ids}
L = lambda m: [m[c] for c in ids]
res = {"cards_structural": len(ids), "structural_groups": len(comms),
       "group_sizes": sorted([len(x) for x in comms], reverse=True)[:30]}
for a, b, na, nb in ((struct_of, nb_of, "structure", "atlas_neighbourhood"), (struct_of, orig_of, "structure", "origin_commission"),
                     (struct_of, ns_of, "structure", "lean_namespace"), (nb_of, orig_of, "atlas_neighbourhood", "origin_commission"),
                     (ns_of, orig_of, "lean_namespace", "origin_commission"), (nb_of, ns_of, "atlas_neighbourhood", "lean_namespace")):
    res[f"NMI {na} vs {nb}"] = round(NMI(L(a), L(b)), 3)
    res[f"ARI {na} vs {nb}"] = round(ARI(L(a), L(b)), 3)
# relation graph between cards (atlas arcs)
R = nx.Graph()
for s_, t_, verb, meta in atlas["arcs"]:
    R.add_edge(cards[s_]["id"], cards[t_]["id"], verb=verb)
pickle.dump({"sim": sim, "struct_of": struct_of, "ns_of": ns_of, "orig_of": orig_of, "nb_of": nb_of, "ids": ids, "V": V,
             "comms": [sorted(x) for x in sorted(comms, key=len, reverse=True)]}, open(f"{D}/compare{'_adopted' if ADOPTED_ONLY else ''}.pkl", "wb"))
print(json.dumps(res, indent=1))

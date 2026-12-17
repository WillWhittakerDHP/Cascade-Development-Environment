import json, pickle, sys, random, collections as C, itertools as IT
import networkx as nx
D = sys.argv[1]
atlas = json.load(open(f"{D}/latest.json"))
cards = atlas["cards"]; byid = {c["id"]: c for c in cards}
S = pickle.load(open(f"{D}/struct.pkl", "rb")); P = pickle.load(open(f"{D}/compare.pkl", "rb"))
sim, ids, nb_of, orig_of = P["sim"], P["ids"], P["nb_of"], P["orig_of"]
card_insts = S["card_insts"]
cited = {c: {k[2] for k in ks} for c, ks in card_insts.items()}
R = nx.Graph()
R.add_nodes_from(c["id"] for c in cards)
verbs = C.Counter()
for s, t, v, m in atlas["arcs"]:
    a, b = cards[s]["id"], cards[t]["id"]
    R.add_edge(a, b, verb=v); verbs[v] += 1
out = {"relation_verbs": dict(verbs)}
# 1. relations between formal cards: formal overlap by verb
ids_set = set(ids)
by_verb = C.defaultdict(list)
for s, t, v, m in atlas["arcs"]:
    a, b = cards[s]["id"], cards[t]["id"]
    if a in ids_set and b in ids_set:
        by_verb[v].append((sim[a].get(b, 0.0), bool(cited[a] & cited[b]), a, b))
random.seed(3)
base = [sim[a].get(b, 0.0) for a, b in (random.sample(ids, 2) for _ in range(5000))]
import statistics as st
out["baseline_random_pair"] = {"median_cos": round(st.median(base), 3), "share_cos<0.05": round(sum(x < 0.05 for x in base) / len(base), 3)}
out["related_pairs_by_verb"] = {v: {"n": len(xs), "median_cos": round(st.median([x[0] for x in xs]), 3),
                                    "share_cos<0.05_no_shared_decl": round(sum(x[0] < 0.05 and not x[1] for x in xs) / len(xs), 3)}
                                for v, xs in by_verb.items() if xs}
# 2. structurally close but unrelated: cos >= 0.6, no path <= 2, different origin commission
close = []
seen = set()
for a in ids:
    for b, s in sim[a].items():
        if s < 0.6 or (b, a) in seen: continue
        seen.add((a, b))
        if orig_of[a] == orig_of[b]: continue
        try: d = nx.shortest_path_length(R, a, b)
        except nx.NetworkXNoPath: d = 99
        if d > 2: close.append((round(s, 3), d, a, b, nb_of[a] != nb_of[b]))
out["pairs_cos>=0.6_cross_commission"] = len([1 for a in ids for b, s in sim[a].items() if s >= 0.6 and orig_of[a] != orig_of[b]]) // 2
out["of_those_no_relation_path<=2"] = len(close)
out["of_those_also_different_neighbourhood"] = sum(1 for x in close if x[4])
# shared exact citations without relation path
sh = []
inv = C.defaultdict(set)
for c, ns in cited.items():
    for n in ns: inv[n].add(c)
pairs = C.Counter()
for n, cs in inv.items():
    for a, b in IT.combinations(sorted(cs), 2): pairs[(a, b)] += 1
noloc = []
for (a, b), k in pairs.items():
    try: d = nx.shortest_path_length(R, a, b)
    except nx.NetworkXNoPath: d = 99
    if d > 2: noloc.append((k, d, a, b))
out["card_pairs_sharing_exact_decl"] = len(pairs)
out["of_those_no_relation_path<=2"] = len(noloc)
# 3. structural group spread across neighbourhoods/commissions
spread = []
for i, cm in enumerate(P["comms"]):
    if len(cm) < 5: continue
    nbs = C.Counter(nb_of[c] for c in cm); ors = C.Counter(orig_of[c] for c in cm)
    spread.append({"group": i, "size": len(cm), "neighbourhoods": nbs.most_common(), "commissions": len(ors), "top_commissions": ors.most_common(5)})
# atlas neighbourhoods: how many structural groups each spans
nbspan = {}
for nb in set(nb_of.values()):
    cs = [c for c in ids if nb_of[c] == nb]
    g = C.Counter(P["struct_of"][c] for c in cs)
    nbspan[nb] = {"formal_cards": len(cs), "structural_groups": len(g), "largest_group_share": round(g.most_common(1)[0][1] / len(cs), 2)}
out["neighbourhood_span"] = nbspan
T = lambda c: byid[c]["t"][:110]
json.dump({"out": out, "close": sorted(close, reverse=True), "noloc": sorted(noloc, reverse=True), "spread": spread,
           "by_verb": {v: sorted(xs)[:40] for v, xs in by_verb.items()}}, open(f"{D}/examples.json", "w"), default=list)
print(json.dumps(out, indent=1))
print("--- close & unrelated (top 12)")
for s, d, a, b, x in sorted(close, reverse=True)[:12]:
    print(s, d, f"{a} [{orig_of[a]}|{nb_of[a][:22]}] {T(a)}\n        {b} [{orig_of[b]}|{nb_of[b][:22]}] {T(b)}")

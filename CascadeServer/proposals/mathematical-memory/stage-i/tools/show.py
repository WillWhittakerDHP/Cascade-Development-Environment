import json, pickle, sys, collections as C
D = sys.argv[1]
atlas = json.load(open(f"{D}/latest.json")); cards = atlas["cards"]; byid = {c["id"]: c for c in cards}
S = pickle.load(open(f"{D}/struct.pkl", "rb")); P = pickle.load(open(f"{D}/compare.pkl", "rb"))
NBL = [n["label"] for n in atlas["neighbourhoods"]]
rel = C.defaultdict(list)
for s, t, v, m in atlas["arcs"]:
    rel[cards[s]["id"]].append((v, cards[t]["id"])); rel[cards[t]["id"]].append(("<" + v, cards[s]["id"]))
for cid in sys.argv[2:]:
    c = byid[cid]
    print(f"### {cid} [{c['k']}/{c['g']}] {c['o']} nb={NBL[c['n']]} sg={P['struct_of'].get(cid)}\n  {c['t'][:200]}")
    print("  rel:", [(v, x, P['struct_of'].get(x)) for v, x in rel[cid]][:12])
    for k in sorted(S["card_insts"].get(cid, ()))[:6]:
        I = S["inst"][k]
        print(f"  - {k[2]}  ({I['path']})\n      {I['d']['stmt_norm'][:230]}\n      obj={[o for o,_ in S['OBJ'][k].most_common(6)]}")

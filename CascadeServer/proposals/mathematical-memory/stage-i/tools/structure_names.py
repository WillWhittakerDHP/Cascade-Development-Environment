import pickle, sys
D = sys.argv[1]
ADOPTED_NAMES = set()
for t in ("v1.0.1", "v1.0.0"):
    for p, f in pickle.load(open(f"{D}/adopted_{t}.pkl", "rb")).items():
        ADOPTED_NAMES.update(d["name"] for d in f["decls"] if d["name"])

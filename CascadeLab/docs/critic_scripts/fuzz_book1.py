"""Critic fuzzer: random Book I documents covering every formula op, policy, law nesting, which.
Compares Lab oracle vs N CLI (default mode) using the Lab's own compare(). Usage:
  python3 fuzz_book1.py SEED0 COUNT OUTDIR
"""
import json, random, sys
from pathlib import Path
sys.path.insert(0, "/home/claude/critic/CascadeLab")
from cascadelab import native
from cascadelab.book1 import oracle
from cascadelab.book1.compare import compare

def gen_org(rng):
    n = rng.randint(2, 6)
    sub = [[] for _ in range(n)]
    for x in range(n):
        for y in range(x + 1, n):
            if rng.random() < 0.35:
                sub[x].append(y)
    comp = []
    for x in range(n):
        for y in sub[x]:
            if rng.random() < 0.5:
                comp.append([x, y, rng.randint(0, 2)])
    mu, nb = [[] for _ in range(n)], 0
    for x in range(n):
        if not sub[x] or rng.random() < 0.2:
            k = rng.randint(0, 2)
            mu[x] = list(range(nb, nb + k)); nb += k
    edges = [[rng.randrange(n), rng.randrange(n)] for _ in range(rng.randint(0, 3))]
    return {"n": n, "sub": sub, "mu": mu, "comp": comp, "edges": edges}, max(nb, 1)

def term(rng, nD, dep):
    if dep > 0 and rng.random() < 0.6:
        return {"v": rng.randrange(dep)}
    return rng.randrange(nD)

def fml(rng, I, dep, nL, size):
    nD, n, nb = I["nDesc"], I["org"]["n"], I["_nb"]
    if size <= 0:
        return rng.choice(["tt", "ff", ["denotes", term(rng, nD, dep)], ["exists", rng.randrange(nb + 1)]])
    ops = ["not", "and", "or", "imp", "denotes", "exists", "refIs", "coref", "attrIs", "constituent",
           "member", "inComponent", "reaches", "allQ", "someQ"] + (["law"] * 2 if nL else [])
    op = rng.choice(ops)
    t = lambda: term(rng, nD, dep)
    s = size - 1
    if op == "not": return ["not", fml(rng, I, dep, nL, s)]
    if op in ("and", "or", "imp"): return [op, fml(rng, I, dep, nL, s // 2), fml(rng, I, dep, nL, s // 2)]
    if op == "denotes": return ["denotes", t()]
    if op == "exists": return ["exists", rng.randrange(nb + 1)]
    if op == "refIs": return ["refIs", t(), rng.randrange(nb + 1)]
    if op == "coref": return ["coref", t(), t()]
    if op == "attrIs": return ["attrIs", rng.randrange(2), t(), rng.random() < 0.5]
    if op in ("constituent", "member"): return [op, rng.randrange(n), t()]
    if op == "inComponent": return ["inComponent", rng.randrange(n), rng.randint(0, 2), t()]
    if op == "reaches": return ["reaches", t(), rng.randrange(n), rng.randint(0, 2)]
    if op in ("allQ", "someQ"): return [op, fml(rng, I, dep + 1, nL, s // 2), fml(rng, I, dep + 1, nL, s // 2)]
    if op == "law":
        i = rng.randrange(nL)
        return ["law", i, [t() for _ in range(I["laws"][i]["arity"])]]

def gen_doc(seed):
    rng = random.Random(seed)
    org, nb = gen_org(rng)
    nD = rng.randint(1, 3)
    cands = []
    for d in range(nD):
        cs = rng.sample(range(nb + 1), rng.randint(1, min(3, nb + 1)))
        if rng.random() < 0.4: cs.append(None)
        cands.append(cs)
    I = {"nDesc": nD, "cands": cands, "org": org, "_nb": nb, "laws": []}
    laws = []
    for i in range(rng.randint(0, 2)):
        ar = rng.randint(0, 2)
        I["laws"] = laws
        body = fml(rng, I, ar, i, rng.randint(0, 4))
        laws.append({"arity": ar, "body": body})
    I["laws"] = laws
    nL = len(laws)
    reports = [{"source": rng.randint(0, 2), "desc": rng.randrange(nD), "attr": rng.randrange(2),
                "claim": rng.random() < 0.5} for _ in range(rng.randint(0, 3))]
    policy = [[rng.randint(0, 2), rng.choice(["record", "ifDenotes", "strict"])] for _ in range(rng.randint(0, 3))]
    constraints = [fml(rng, I, 0, nL, rng.randint(0, 4)) for _ in range(rng.randint(0, 2))]
    inp = {"nDesc": nD, "cands": cands, "org": org, "reports": reports, "policy": policy,
           "constraints": constraints, "laws": laws}
    qs = []
    for j in range(4):
        if rng.random() < 0.35:
            qs.append({"name": f"q{j}", "kind": "which", "qual": fml(rng, I, 1, nL, rng.randint(0, 2)),
                       "body": fml(rng, I, 1, nL, rng.randint(0, 4))})
        else:
            qs.append({"name": f"q{j}", "presup": fml(rng, I, 0, nL, rng.randint(0, 2)),
                       "body": fml(rng, I, 0, nL, rng.randint(0, 5))})
    return {"input": inp, "queries": qs}

def main():
    s0, cnt, out = int(sys.argv[1]), int(sys.argv[2]), Path(sys.argv[3])
    out.mkdir(parents=True, exist_ok=True)
    files = []
    for s in range(s0, s0 + cnt):
        p = out / f"f{s}.json"; p.write_text(json.dumps(gen_doc(s))); files.append(p)
    stats, bad = {}, []
    for i in range(0, len(files), 40):
        batch = files[i:i + 40]
        res = native.ask_files(batch)
        if res["exec_class"] != "ok":
            print("EXEC", res["exec_class"], res["stderr"][:300]);
        for rep in res["replies"]:
            doc = json.loads(Path(rep["file"]).read_text())
            q = [q for q in doc["queries"] if q["name"] == rep["name"]][0]
            o = oracle.ask(doc["input"], q, 200000)
            c = compare(rep, o)
            key = c["status"] + ":" + str(rep.get("class")) + "/" + str(rep.get("kind") or rep.get("setting"))
            stats[key] = stats.get(key, 0) + 1
            if c["status"] == "disagree":
                bad.append({"file": rep["file"], "name": rep["name"], "cmp": c})
    print(json.dumps(stats, indent=1))
    (out / "disagreements.json").write_text(json.dumps(bad, indent=1, default=str))
    print("disagreements:", len(bad))

if __name__ == "__main__":
    main()

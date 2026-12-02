"""Full-grammar random Book I documents, independent of the oracle (CL-01 critique I8).

Provenance: written by the CL-01 independent critic (`OUT/fuzz_book1.py`) to break the
generator/oracle coupling of `scale.local` (which keeps constraints true in an oracle-evaluated
planted world).  Covers every formula operator, all three report policies, nested laws (law i may
call laws < i), `which` questions, partitioned/nested organizations and blob edges.  Inputs may be
invalid for N (exercising validation) — that is intended.  Generated documents are experiments,
never case-bank draws.
"""
import random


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


def coverage(docs):
    """Which operators / kinds / policies a set of generated documents exercises."""
    ops, kinds, pols = {}, {}, {}

    def walk(f):
        if isinstance(f, str):
            ops[f] = ops.get(f, 0) + 1
            return
        ops[f[0]] = ops.get(f[0], 0) + 1
        for a in f[1:]:
            if isinstance(a, list) and a and isinstance(a[0], str):
                walk(a)
            elif isinstance(a, str) and a in ("tt", "ff"):
                walk(a)
    for d in docs:
        inp = d["input"]
        for c in inp["constraints"]:
            walk(c)
        for l in inp["laws"]:
            walk(l["body"])
        for _, p in inp["policy"]:
            pols[p] = pols.get(p, 0) + 1
        for q in d["queries"]:
            k = q.get("kind", "polar")
            kinds[k] = kinds.get(k, 0) + 1
            for key in ("presup", "body", "qual"):
                if key in q:
                    walk(q[key])
    return {"ops": ops, "kinds": kinds, "policies": pols}

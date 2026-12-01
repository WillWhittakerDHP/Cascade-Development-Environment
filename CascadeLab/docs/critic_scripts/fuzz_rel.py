"""Critic fuzzer: random relational specs; Python enumeration (Lab) vs N askWith (one Lean file).
Usage: python3 fuzz_rel.py SEED0 COUNT OUTDIR"""
import json, random, sys
from pathlib import Path
sys.path.insert(0, "/home/claude/critic/CascadeLab")
from cascadelab.finite import relational as fr
from cascadelab.lean import relational as lr, client

def term(rng, bound):
    if bound and rng.random() < 0.6:
        return {"x": rng.choice(bound)}
    return {"c": rng.randrange(4)}            # const 3 never denotes / may be unsorted

def fml(rng, ar, bound, size):
    if size <= 0:
        r = rng.randrange(len(ar))
        return rng.choice(["tt", "ff", ["rel", r, [term(rng, bound) for _ in ar[r]]], ["eq", term(rng, bound), term(rng, bound)]])
    op = rng.choice(["not", "and", "or", "imp", "rel", "eq", "ex", "all", "rel"])
    s = size - 1
    if op == "not": return ["not", fml(rng, ar, bound, s)]
    if op in ("and", "or", "imp"): return [op, fml(rng, ar, bound, s // 2), fml(rng, ar, bound, s // 2)]
    if op == "rel":
        r = rng.randrange(len(ar)); return ["rel", r, [term(rng, bound) for _ in ar[r]]]
    if op == "eq": return ["eq", term(rng, bound), term(rng, bound)]
    x = rng.randrange(3)
    return [op, x, rng.randrange(2), fml(rng, ar, bound + [x], s)]

def table(rng, ar, dom, const):
    holds = {}
    for r, sorts in enumerate(ar):
        tl = []
        for _ in range(rng.randint(0, 3)):
            tl.append([rng.choice(dom.get(s, [0]) or [0]) for s in sorts])
        holds[str(r)] = tl
    return holds

def gen(seed):
    rng = random.Random(seed)
    ar = [[rng.randrange(2) for _ in range(rng.randint(0, 2))] for _ in range(rng.randint(1, 3))]
    dom = {s: rng.sample(range(5), rng.randint(0, 3)) for s in (0, 1)}
    const = {c: rng.randrange(5) for c in range(3) if rng.random() < 0.8}
    csort = {c: rng.randrange(2) for c in range(4) if rng.random() < 0.85}
    q = {"presup": fml(rng, ar, [], rng.randint(0, 2)) if rng.random() < 0.3 else "tt",
         "body": fml(rng, ar, [], rng.randint(0, 5))}
    cons = [fml(rng, ar, [], rng.randint(0, 3)) for _ in range(rng.randint(0, 2))]
    spec = {"arity": {str(i): a for i, a in enumerate(ar)}, "const_sort": {str(k): v for k, v in csort.items()},
            "question": q, "allowance": 16}
    sd = {str(k): v for k, v in dom.items()}
    sc = {str(k): v for k, v in const.items()}
    if rng.random() < 0.5:
        tabs = []
        for _ in range(rng.randint(0, 3)):
            d2 = {s: rng.sample(range(5), rng.randint(0, 3)) for s in (0, 1)}
            tabs.append({"dom": {str(k): v for k, v in d2.items()},
                         "const": {str(c): rng.randrange(5) for c in range(3) if rng.random() < 0.8},
                         "holds": table(rng, ar, d2, None)})
        spec["family"] = {"listed": {"tables": tabs, "constraints": cons}}
    else:
        opn = []
        for _ in range(rng.randint(0, 6)):
            r = rng.randrange(len(ar)); opn.append([r, [rng.choice(dom.get(s) or [0]) for s in ar[r]]])
        spec["family"] = {"interval": {"dom": sd, "const": sc, "known": table(rng, ar, dom, const),
                                       "open": opn, "constraints": cons if rng.random() < 0.6 else []}}
    return spec

def main():
    s0, cnt, out = int(sys.argv[1]), int(sys.argv[2]), Path(sys.argv[3])
    out.mkdir(parents=True, exist_ok=True)
    specs = [gen(s) for s in range(s0, s0 + cnt)]
    parts = ["import Cascade.Ask", "import Cascade.Json", lr.PRELUDE]
    for i, sp in enumerate(specs):
        src = lr.lean_source(sp, name=f"q{i}")
        body = src.split(lr.PRELUDE, 1)[1]
        body = body.replace('("LAB " ++', f'("LAB {i} " ++')
        parts.append(body)
    f = out / "Fuzz.lean"; f.write_text("\n".join(parts))
    (out / "specs.json").write_text(json.dumps(specs))
    res = client.run_lean(f, timeout=3000)
    print("exec", res["exec_class"], res["errors"][:3])
    got = {}
    for line in res["stdout"].splitlines():
        if line.startswith("LAB "):
            _, i, js = line.split(" ", 2); got[int(i)] = json.loads(js)
    stats, bad = {}, []
    for i, sp in enumerate(specs):
        wt = fr.well_typed(sp)
        n = got.get(i)
        if n is None:
            stats["missing"] = stats.get("missing", 0) + 1; continue
        o = n["out"]
        if "refusal" in o:
            k = o["refusal"]["refused"]
            key = f"refusal/{k}/py_wt={wt}"
            if (k == "invalid") == wt: bad.append({"i": i, "why": "wellTyped mismatch", "n": o, "spec": sp})
        else:
            a = o["answer"]
            nf = (a["outcome"], sorted(a.get("possible", [a["answer"]] if "answer" in a else [])))
            pf = fr.field(sp); pf = (pf["outcome"], pf["possible"])
            key = ("agree" if nf == pf else "DISAGREE") + "/" + o["route"]
            if nf != pf or not wt: bad.append({"i": i, "n": nf, "py": pf, "wt": wt, "spec": sp})
        stats[key] = stats.get(key, 0) + 1
    print(json.dumps(stats, indent=1)); print("bad", len(bad))
    (out / "bad.json").write_text(json.dumps(bad, indent=1))

if __name__ == "__main__":
    main()

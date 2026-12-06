"""Seeded generator of small relational specs, for differential testing of N's relational setting.

Promoted from the CL-01 critic's `docs/critic_scripts/fuzz_rel.py` (CascadeLab 1.9.0, issue #216; CE-02 Ruling 3.2).
The draws are the critic's, unchanged, with one repair: an interval family's open tuples are de-duplicated. The
critic's generator repeated an open tuple in about 27% of seeds, which `validate_spec` refuses, so those batches
stopped before N ran. Deliberately ill-sorted specs are kept: the comparison of N's `invalid` refusal against
`well_typed` needs them.

Pure standard library: `gen(seed)` is a deterministic function of the seed (`random.Random`).
"""
import random


def term(rng, bound):
    if bound and rng.random() < 0.6:
        return {"x": rng.choice(bound)}
    return {"c": rng.randrange(4)}            # const 3 never denotes / may be unsorted


def fml(rng, ar, bound, size):
    if size <= 0:
        r = rng.randrange(len(ar))
        return rng.choice(["tt", "ff", ["rel", r, [term(rng, bound) for _ in ar[r]]],
                           ["eq", term(rng, bound), term(rng, bound)]])
    op = rng.choice(["not", "and", "or", "imp", "rel", "eq", "ex", "all", "rel"])
    s = size - 1
    if op == "not":
        return ["not", fml(rng, ar, bound, s)]
    if op in ("and", "or", "imp"):
        return [op, fml(rng, ar, bound, s // 2), fml(rng, ar, bound, s // 2)]
    if op == "rel":
        r = rng.randrange(len(ar))
        return ["rel", r, [term(rng, bound) for _ in ar[r]]]
    if op == "eq":
        return ["eq", term(rng, bound), term(rng, bound)]
    x = rng.randrange(3)
    return [op, x, rng.randrange(2), fml(rng, ar, bound + [x], s)]


def table(rng, ar, dom):
    holds = {}
    for r, sorts in enumerate(ar):
        holds[str(r)] = [[rng.choice(dom.get(s, [0]) or [0]) for s in sorts] for _ in range(rng.randint(0, 3))]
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
                         "holds": table(rng, ar, d2)})
        spec["family"] = {"listed": {"tables": tabs, "constraints": cons}}
    else:
        opn = []
        for _ in range(rng.randint(0, 6)):
            r = rng.randrange(len(ar))
            t = [r, [rng.choice(dom.get(s) or [0]) for s in ar[r]]]
            if t not in opn:                  # the repair: an open tuple is listed once (validate_spec requires it)
                opn.append(t)
        spec["family"] = {"interval": {"dom": sd, "const": sc, "known": table(rng, ar, dom),
                                       "open": opn, "constraints": cons if rng.random() < 0.6 else []}}
    return spec

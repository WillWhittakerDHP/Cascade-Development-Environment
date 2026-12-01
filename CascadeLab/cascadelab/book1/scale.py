"""Seeded Book I family generators (scale and differential), ported to N's CLI schema.

Provenance: recovered `LEAN/tools/gen_scale.py` (Stabilization return, file sha256 e14da3d2156b8ed…,
archive f2354e6a…).  Changes: N schema (no `budget`; `meta` is returned separately by `emit` and is
not sent to N), `Model` taken from the Lab oracle.  Generation semantics unchanged: `local` plants a
hidden interpretation and keeps only constraints true in it (non-empty family by construction except
`adversarial`, a pigeonhole family); `house` builds m coupled modules.  Generated families are
mathematical experiments, never independent case-bank draws.
"""
import random

from .oracle import Model

V = lambda k: {"v": k}
LEAK, COND, PART, RISER = 0, 1, 2, 4
V = lambda k: {"v": k}


def _local_org(nb, ell):
    nplumb = max(1, (2 * nb) // 3)
    atoms = list(range(4, 4 + nb))
    sub = [[1], [2, 3], atoms[:nplumb], atoms[nplumb:]] + [[] for _ in atoms]
    mu = [[], [], [], []] + [[b] for b in range(nb)]
    comp = [[1, 2, 0], [1, 3, 1]]
    edges = [[atoms[i], atoms[i + 1]] for i in range(min(ell, nplumb - 1))]
    return {"n": 4 + nb, "sub": sub, "mu": mu, "comp": comp, "edges": edges}, atoms, nplumb


def local(k, nb, cpd, ncons, seed, adversarial=False, ell=3, band=None):
    """Planted-solution local fixture.  A hidden interpretation W* is drawn first; random
    candidate constraints (correlated disjunctions, co-reference exclusion/forcing,
    at-least-one-of-three) are KEPT ONLY IF TRUE IN W*, so the admissible family is never
    empty by accident.  `band=w` restricts description d's candidates to bearers near d and
    constraints to descriptions within distance w (realistic locality); `band=None` draws
    both uniformly (dense sharing).  `adversarial=True` instead builds a pigeonhole family."""
    rng = random.Random(seed)
    org, atoms, nplumb = _local_org(nb, ell)
    cands = []
    for d in range(k):
        if band is None:
            cs = rng.sample(range(nb), min(cpd, nb))
        else:
            lo = int(d * (nb - cpd) / max(1, k - 1))
            cs = list(range(lo, min(nb, lo + cpd)))
        if rng.random() < 0.3:
            cs = cs[:-1] + [None]
        cands.append(cs)
    planted_ref = [rng.choice(c) for c in cands]
    planted_val = {(a, b): rng.random() < 0.5 for a in (LEAK, COND, PART) for b in range(nb)}
    W = (lambda d: planted_ref[d] if d < k else None, lambda b: True,
         lambda a, b: planted_val.get((a, b), False))
    probe = Model({"nDesc": k, "cands": cands, "org": org})
    cons, kinds = [], []
    tries = 0
    while len(cons) < ncons and tries < 50 * ncons + 50:
        tries += 1
        t = rng.randrange(4)
        if band is None:
            d, e, f = rng.sample(range(k), 3)
        else:
            d = rng.randrange(k)
            near = [x for x in range(max(0, d - band), min(k, d + band + 1)) if x != d]
            if len(near) < 2:
                continue
            e, f = rng.sample(near, 2)
        bd = [b for b in cands[d] if b is not None]
        if t == 0 and len(bd) >= 2:
            c = ["or", ["and", ["refIs", d, bd[0]], ["attrIs", LEAK, d, True]],
                 ["and", ["refIs", d, bd[1]], ["attrIs", COND, d, True]]]
            kind = "correlated-disjunction"
        elif t == 1:
            c, kind = ["not", ["coref", d, e]], "coref-exclusion"
        elif t == 2:
            c, kind = ["or", ["coref", d, e], ["not", ["denotes", d]]], "coref-forcing"
        else:
            c = ["or", ["attrIs", LEAK, d, True],
                 ["or", ["attrIs", LEAK, e, True], ["attrIs", LEAK, f, True]]]
            kind = "at-least-one-of-three"
        if probe.fsem(W, [], [], c):
            cons.append(c); kinds.append(kind)
    if adversarial:
        cons = [["not", ["coref", d, e]] for d in range(k) for e in range(d + 1, k)]
        kinds = ["all-different(pigeonhole)"]
    # reports: source 0 (strict) reports the planted truth; source 1 (record) contradicts it
    reports = []
    for d in range(k):
        b = planted_ref[d]
        if b is not None and len(reports) < 4 and not adversarial:
            reports.append({"source": 0, "desc": d, "attr": LEAK, "claim": planted_val[(LEAK, b)]})
            reports.append({"source": 1, "desc": d, "attr": LEAK,
                            "claim": not planted_val[(LEAK, b)]})
    laws = [{"arity": 1, "body": ["and", ["attrIs", PART, V(0), True], ["attrIs", LEAK, V(0), True]]}]
    inp = {"nDesc": k, "cands": cands, "org": org, "reports": reports,
           "policy": [[0, "strict"], [1, "record"]], "constraints": cons, "laws": laws}
    queries = [
        {"name": "plumbing_all_leakfree",
         "body": ["allQ", ["inComponent", 1, 0, V(0)], ["not", ["attrIs", LEAK, V(0), True]]]},
        {"name": "some_plumbing_response",
         "body": ["someQ", ["inComponent", 1, 0, V(0)], ["law", 0, [V(0)]]]},
        {"name": "d0_coref_d1", "body": ["coref", 0, 1 % k]},
        {"name": "d2_reaches_end", "presup": ["denotes", 2 % k],
         "body": ["reaches", 2 % k, atoms[min(ell, nplumb - 1)], ell]},
    ]
    meta = {"k": k, "nBearers": nb, "candsPerDesc": cpd, "requestedConstraints": ncons,
            "keptConstraints": len(cons), "constraintKinds": sorted(set(kinds)), "seed": seed,
            "adversarial": adversarial, "band": band, "ell": ell,
            "refAlternatives": [len(c) for c in cands], "planted": True}
    return {"meta": meta, "input": inp, "queries": queries}


def house(m, coupling="chain", variant="free"):
    # per module i: blobs Room 1+7i (partitioned), Plumbing 2+7i (comp 0), Electrical 3+7i
    # (comp 1), atoms Sink 4+7i, Pipe 5+7i, Heater 6+7i, Panel 7+7i; bearers 4i..4i+3
    n = 1 + 7 * m
    sub = [[] for _ in range(n)]
    mu = [[] for _ in range(n)]
    comp = []
    sub[0] = [1 + 7 * i for i in range(m)]
    edges = []
    for i in range(m):
        R, P, E = 1 + 7 * i, 2 + 7 * i, 3 + 7 * i
        S, Pi, H, Pa = 4 + 7 * i, 5 + 7 * i, 6 + 7 * i, 7 + 7 * i
        sub[R] = [P, E]
        comp += [[R, P, 0], [R, E, 1]]
        sub[P] = [S, Pi, H]
        sub[E] = [Pa]
        mu[S], mu[Pi], mu[H], mu[Pa] = [4 * i], [4 * i + 1], [4 * i + 2], [4 * i + 3]
        edges.append([H, Pi])          # heater blob feeds pipe blob
        if i + 1 < m:
            edges.append([P, 2 + 7 * (i + 1)])   # plumbing of room i feeds room i+1 (whole level)
    org = {"n": n, "sub": sub, "mu": mu, "comp": comp, "edges": edges}
    cands, cons, reports = [], [], []
    for i in range(m):
        sink, pipe, heat, panel = 4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3
        s, h, e, r = 4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3
        cands += [[sink, pipe, None], [heat, pipe], [panel, None], [sink, heat, pipe]]
        cons.append(["or", ["coref", s, r], ["not", ["denotes", s]]])
        cons.append(["attrIs", PART, h, True])
        cons.append(["imp", ["denotes", e], ["attrIs", LEAK, e, False]])
        # local: the riser is wet iff the heater is the reported leak source
        cons.append(["and", ["imp", ["coref", h, r], ["attrIs", RISER, h, True]],
                     ["imp", ["attrIs", RISER, h, True], ["coref", h, r]]])
        reports += [{"source": 0, "desc": r, "attr": LEAK, "claim": True},
                    {"source": 1, "desc": h, "attr": LEAK, "claim": False}]
    def couple(i, j):
        a, b = ["attrIs", RISER, 4 * i + 1, True], ["attrIs", RISER, 4 * j + 1, True]
        return ["and", ["imp", a, b], ["imp", b, a]]
    if coupling in ("chain", "cycle"):
        for i in range(m - 1):
            cons.append(couple(i, i + 1))
        if coupling == "cycle":
            cons.append(couple(m - 1, 0))
    elif coupling == "hub":
        for i in range(1, m):
            cons.append(couple(0, i))
    last = m - 1
    if variant in ("remote_forces", "remote_inconsistent"):
        cons.append(["coref", 4 * last + 1, 4 * last + 3])     # remote: heater is the source
    if variant == "remote_inconsistent":
        cons.append(["not", ["attrIs", RISER, 4 * last + 1, True]])
    inp = {"nDesc": 4 * m, "cands": cands, "org": org, "reports": reports,
           "policy": [[0, "strict"], [1, "record"]], "constraints": cons,
           "laws": [{"arity": 1, "body": ["and", ["attrIs", PART, V(0), True],
                                          ["attrIs", RISER, V(0), True]]}]}
    queries = [
        {"name": "room0_riser_wet", "body": ["attrIs", RISER, 1, True]},
        {"name": "room0_plumbing_response",
         "body": ["someQ", ["inComponent", 1, 0, V(0)], ["law", 0, [V(0)]]]},
        {"name": "room0_electrical_leakfree",
         "body": ["allQ", ["inComponent", 1, 1, V(0)], ["not", ["attrIs", LEAK, V(0), True]]]},
    ]
    meta = {"modules": m, "descPerModule": 4, "k_local": 4, "blobs": n, "coupling": coupling,
            "variant": variant}
    return {"meta": meta, "input": inp, "queries": queries}




def emit(doc):
    """Split a generated document into (N input document, meta)."""
    meta = doc.get("meta", {})
    return {"input": doc["input"], "queries": doc["queries"]}, meta


def small_random(seed, k=None, nb=None):
    """A differential fixture in the recovered 'diff_s<seed>' style (same parameter draw)."""
    rng = random.Random(seed)
    k = k or rng.choice([3, 4, 5])
    return local(k, nb=nb or rng.choice([3, 4, 5]), cpd=rng.choice([2, 3]),
                 ncons=rng.choice([1, 2, 3, 4]), seed=seed, band=rng.choice([None, 1, 2]))

"""Representation changes of Book I inputs, each with its *stated* expected effect.

Expected effects below are derived from N's declarative semantics (`Cascade/Semantics.lean`: answers
depend on worlds only through the named bearers/descriptions/blobs) — an argued expectation, not an
N theorem; see N `Cascade/Invariance.lean` for what N proves.  A changed answer under one of these is
an anomaly to report, never something to normalize away.  Route labels and costs may legitimately
change (routes are not part of the correctness relation).

  relabel_bearers(π)      polar verdict and which-status invariant
  permute_descriptions(σ) polar verdict invariant; which-status of new x' = σ(x) equals old x
  relabel_blobs(β)        polar verdict and which-status invariant
  reorder(seed)           constraints, reports and candidate lists shuffled: invariant.  Policy
                          entries are NOT reordered (N's policyOf takes the first entry per source,
                          so their order can matter).
"""
import copy
import random

STRUCT_OPS_X = {"constituent": 1, "member": 1, "inComponent": 1}


def _map_fml(f, dmap=None, bmap=None, xmap=None):
    if isinstance(f, str):
        return f
    op = f[0]
    D = (lambda t: dmap.get(t, t) if (dmap is not None and isinstance(t, int)) else t)
    B = (lambda b: bmap.get(b, b) if bmap is not None else b)
    X = (lambda x: xmap.get(x, x) if xmap is not None else x)
    rec = lambda g: _map_fml(g, dmap, bmap, xmap)
    if op == "not":
        return ["not", rec(f[1])]
    if op in ("and", "or", "imp"):
        return [op, rec(f[1]), rec(f[2])]
    if op == "denotes":
        return ["denotes", D(f[1])]
    if op == "exists":
        return ["exists", B(f[1])]
    if op == "refIs":
        return ["refIs", D(f[1]), B(f[2])]
    if op == "coref":
        return ["coref", D(f[1]), D(f[2])]
    if op == "attrIs":
        return ["attrIs", f[1], D(f[2]), f[3]]
    if op in ("constituent", "member"):
        return [op, X(f[1]), D(f[2])]
    if op == "inComponent":
        return ["inComponent", X(f[1]), f[2], D(f[3])]
    if op == "reaches":
        return ["reaches", D(f[1]), X(f[2]), f[3]]
    if op == "law":
        return ["law", f[1], [D(t) for t in f[2]]]
    if op in ("allQ", "someQ"):
        return [op, rec(f[1]), rec(f[2])]
    raise ValueError(op)


def _map_doc(doc, dmap=None, bmap=None, xmap=None):
    d = copy.deepcopy(doc)
    inp = d["input"]
    rf = lambda f: _map_fml(f, dmap, bmap, xmap)
    if bmap is not None:
        inp["cands"] = [[(bmap.get(b, b) if b is not None else None) for b in cs] for cs in inp["cands"]]
        inp["org"]["mu"] = [[bmap.get(b, b) for b in m] for m in inp["org"]["mu"]]
    if dmap is not None:
        new = [None] * inp["nDesc"]
        for old, cs in enumerate(inp["cands"]):
            new[dmap[old]] = cs
        inp["cands"] = new
        for r in inp.get("reports", []):
            r["desc"] = dmap[r["desc"]]
    if xmap is not None:
        o = inp["org"]
        n = o["n"]
        sub, mu = [None] * n, [None] * n
        for x in range(n):
            sub[xmap[x]] = [xmap[y] for y in o["sub"][x]]
            mu[xmap[x]] = o["mu"][x]
        o["sub"], o["mu"] = sub, mu
        o["comp"] = [[xmap[a], xmap[b], c] for a, b, c in o.get("comp", [])]
        o["edges"] = [[xmap[a], xmap[b]] for a, b in o.get("edges", [])]
    inp["constraints"] = [rf(c) for c in inp.get("constraints", [])]
    for l in inp.get("laws", []):
        l["body"] = rf(l["body"])
    for q in d.get("queries", []):
        for k in ("presup", "body", "qual"):
            if k in q:
                q[k] = rf(q[k])
    return d


def _fml_bearers(f, acc):
    if isinstance(f, str):
        return
    if f[0] == "exists":
        acc.add(f[1])
    elif f[0] == "refIs":
        acc.add(f[2])
    for a in f[1:]:
        if isinstance(a, list) and a and isinstance(a[0], str):
            _fml_bearers(a, acc)


def bearers(doc):
    """Every bearer named anywhere: candidates, μ, and `exists`/`refIs` atoms (a relabeling must be a
    bijection on all of them, or names can collide — CL-01 critique M1)."""
    inp = doc["input"]
    s = {b for cs in inp["cands"] for b in cs if b is not None}
    s |= {b for m in inp["org"]["mu"] for b in m}
    fs = list(inp.get("constraints", [])) + [l["body"] for l in inp.get("laws", [])]
    for q in doc.get("queries", []):
        fs += [q.get(k) for k in ("presup", "body", "qual") if k in q]
    for f in fs:
        _fml_bearers(f, s)
    return sorted(s)


def check_applicable(doc):
    """Transforms assume an input N would parse and validate structurally; otherwise refuse loudly."""
    inp = doc["input"]
    n, nd = inp["org"]["n"], inp["nDesc"]
    if len(inp["cands"]) != nd:
        raise ValueError(f"transform inapplicable: {len(inp['cands'])} candidate lists for nDesc={nd}")
    if any(r["desc"] >= nd for r in inp.get("reports", [])):
        raise ValueError("transform inapplicable: report about an undeclared description")
    if len(inp["org"]["sub"]) != n or len(inp["org"]["mu"]) != n:
        raise ValueError("transform inapplicable: sub/mu length differs from n")
    for a, b, *_ in inp["org"].get("comp", []):
        if a >= n or b >= n:
            raise ValueError("transform inapplicable: comp entry names a blob ≥ n")


def _explicit(arg, domain, what):
    """An explicit mapping must be a bijection of `domain` onto a set of the same size (checked)."""
    m = {int(k): int(v) for k, v in arg.items()}
    full = {x: m.get(x, x) for x in domain}
    if len(set(full.values())) != len(full):
        raise ValueError(f"{what} map is not injective on {sorted(domain)}: {full}")
    return full


def relabel_bearers(doc, seed):
    """seed: int (random permutation of the named bearers) or dict {old: new} (explicit, checked injective
    on every named bearer).  (0.1.0's `offset` was removed: not a bijection on all named bearers.)"""
    check_applicable(doc)
    bs = bearers(doc)
    if isinstance(seed, dict):
        bmap = _explicit(seed, bs, "bearer")
    else:
        rng = random.Random(seed)
        img = list(bs)
        rng.shuffle(img)
        bmap = dict(zip(bs, img))
    return _map_doc(doc, bmap=bmap), {"kind": "relabel_bearers", "map": bmap, "seed": seed,
                                      "expect": "polar and which answers invariant"}


def permute_descriptions(doc, seed):
    """seed: int or explicit dict {old: new} (must be a permutation of 0..nDesc-1)."""
    check_applicable(doc)
    n = doc["input"]["nDesc"]
    if isinstance(seed, dict):
        dmap = _explicit(seed, range(n), "description")
        if sorted(dmap.values()) != list(range(n)):
            raise ValueError("description map must permute 0..nDesc-1")
    else:
        rng = random.Random(seed)
        perm = list(range(n))
        rng.shuffle(perm)
        dmap = {i: perm[i] for i in range(n)}
    return _map_doc(doc, dmap=dmap), {"kind": "permute_descriptions", "map": dmap, "seed": seed,
                                      "expect": "polar invariant; which status of map[x] equals old x"}


def relabel_blobs(doc, seed):
    """seed: int or explicit dict {old: new} (must permute 0..n-1)."""
    check_applicable(doc)
    n = doc["input"]["org"]["n"]
    if isinstance(seed, dict):
        xmap = _explicit(seed, range(n), "blob")
        if sorted(xmap.values()) != list(range(n)):
            raise ValueError("blob map must permute 0..n-1")
    else:
        rng = random.Random(seed)
        perm = list(range(n))
        rng.shuffle(perm)
        xmap = {i: perm[i] for i in range(n)}
    return _map_doc(doc, xmap=xmap), {"kind": "relabel_blobs", "map": xmap, "seed": seed,
                                      "expect": "polar and which answers invariant"}


def reorder(doc, seed):
    check_applicable(doc)
    rng = random.Random(seed)
    d = copy.deepcopy(doc)
    inp = d["input"]
    rng.shuffle(inp.get("constraints", []))
    rng.shuffle(inp.get("reports", []))
    for cs in inp["cands"]:
        rng.shuffle(cs)
    return d, {"kind": "reorder", "seed": seed,
               "expect": "answers invariant (policy list order kept: N takes the first entry per source)"}


def expected_which_map(info):
    """Map new-description index → old index for comparing which-status after a transform."""
    if info["kind"] == "permute_descriptions":
        return {new: old for old, new in info["map"].items()}
    return None

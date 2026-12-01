"""Independent bounded oracle for Book I polar and `which` questions over N's JSON input schema.

Provenance: adapted from the recovered Stabilization-return oracle (`LEAN/tools/oracle.py`,
sha256 5b4b3aecce54b748e732e…, archive f2354e6a…), which was written from the declarative
semantics, not from the Lean algorithm.  Port to N (checked against N source, not against old
executables): N `Cascade/Semantics.lean` (`fsem`, `Admissible`, `answerOf`, `semanticAnswer`),
`Cascade/Reference.lean` (`World`, `reportHolds`), `Cascade/Answer/Which.lean` (`statusSem`,
`WhichCorrect`: per declared description, possible answers of "is x an answer of qual ∧ body",
presupposition tt), `Cascade/Pipeline.lean` (`checkWF`, `checkQ`, `fmlOK`), `Cascade/Org.lean`
(`wellFormed`), `Cascade/FinHigraph*.lean` (`SubStar`, `OrdMeans`, `partitioned`, `component`,
`Walk`, `disjointSource`).

Algorithm (independent of N's closure/search): explicit enumeration of reference choices, then of
existence bits of bearers named in `exists` atoms that are not referents, then of attribute bits of
(mentioned attribute, referent) pairs.  Bits read by no formula cannot change an answer (argued,
not proved — the documented reduction of the original oracle).  Validation mirrors N's order:
`checkWF` failure → invalid/malformed; question scope failure → invalid/outOfScope.

Shared-algorithm caveat (CL-01 critique M10): `Harel.means_atom` (member) transcribes N's executable
label-ordered meaning with fuel n+1 rather than enumerating the inductive `OrdMeans`; agreement on
`member` atoms is therefore weaker evidence than on the other atoms.

This is a challenger, not an authority: agreement with N is evidence about both on the tested
inputs only.  Cap: `max_worlds` → `oracle_too_large` (a resource limit, not an answer).
"""
import itertools
import json
import sys

ORDER = ("yes", "no", "inapplicable")


class Harel:
    def __init__(self, org):
        self.n = org["n"]
        self.sub = org["sub"]
        self.mu = org["mu"]
        self.comp = {}
        for a, b, c in org.get("comp", []):
            self.comp[(a, b)] = c  # later entries win, as N's HashMap insert does
        self.edges = [tuple(e) for e in org.get("edges", [])]
        self._star = {}

    def star(self, x):
        if x not in self._star:
            seen, stack = {x}, [x]
            while stack:
                y = stack.pop()
                for z in self.sub[y]:
                    if z not in seen:
                        seen.add(z)
                        stack.append(z)
            self._star[x] = seen
        return self._star[x]

    def atomic(self, x):
        return len(self.sub[x]) == 0

    def constituent(self, x, b):
        return any(self.atomic(a) and b in self.mu[a] for a in self.star(x))

    def labels(self, x):
        return {self.comp.get((x, y), 0) for y in self.sub[x]}

    def partitioned(self, x):
        return len(self.labels(x)) >= 2

    def component(self, x, c):
        return [y for y in self.sub[x] if self.comp.get((x, y), 0) == c]

    def means_atom(self, x, b, depth=0):
        # OrdMeans x (.atom b): atomic and b ∈ μ x; or unpartitioned non-atomic and some sub means it.
        if depth > self.n + 1:
            return False
        if self.atomic(x):
            return b in self.mu[x]
        if self.partitioned(x):
            return False
        return any(self.means_atom(y, b, depth + 1) for y in self.sub[x])

    def walk_within(self, a, Y, l):
        reach, frontier = {a}, {a}
        for _ in range(l):
            nxt = {z for (y, z) in self.edges if y in frontier}
            frontier = nxt - reach
            reach |= nxt
        return Y in reach

    def reaches(self, b, Y, l):
        return any(self.atomic(y) and b in self.mu[y] and y in self.star(a) and self.walk_within(a, Y, l)
                   for y in range(self.n) for a in range(self.n))

    # well-formedness clauses (N Org.wellFormed)
    def acyclic(self):
        for x in range(self.n):
            seen, stack = set(), list(self.sub[x])
            while stack:
                y = stack.pop()
                if y == x:
                    return False
                if y not in seen:
                    seen.add(y)
                    stack.extend(self.sub[y])
        return True

    def disjoint_source(self):
        for x in range(self.n):
            for y in self.sub[x]:
                for z in self.sub[x]:
                    if self.comp.get((x, y), 0) != self.comp.get((x, z), 0):
                        if (self.star(y) - {y}) & (self.star(z) - {z}):
                            return False
        return True

    def atomic_disjoint(self):
        at = [x for x in range(self.n) if self.atomic(x)]
        return all(i == j or not (set(self.mu[i]) & set(self.mu[j])) for i in at for j in at)


def tm(t, env):
    if isinstance(t, int):
        return t
    k = t["v"]
    return env[k] if k < len(env) else 0


def collect(f, acc):
    if isinstance(f, str):
        return
    op = f[0]
    if op == "attrIs":
        acc["attrs"].add(f[1])
    if op == "exists":
        acc["ex"].add(f[1])
    for a in f[1:]:
        if isinstance(a, list) and a and isinstance(a[0], str):
            collect(a, acc)


class Model:
    def __init__(self, inp):
        self.inp = inp
        self.nDesc = inp["nDesc"]
        self.cands = inp["cands"]
        self.H = Harel(inp["org"])
        self.laws = inp.get("laws", [])
        self.reports = inp.get("reports", [])
        self.policy = {}
        for s, p in inp.get("policy", []):
            self.policy.setdefault(s, p)  # N policyOf: first matching entry
        self.constraints = inp.get("constraints", [])

    def candOf(self, d):
        if d < self.nDesc:
            return self.cands[d] if d < len(self.cands) else []
        return [None]

    def fsem(self, W, L, env, f):
        ref, ex, val = W
        H = self.H
        if f == "tt":
            return True
        if f == "ff":
            return False
        op = f[0]
        R = lambda t: ref(tm(t, env))
        if op == "not":
            return not self.fsem(W, L, env, f[1])
        if op == "and":
            return self.fsem(W, L, env, f[1]) and self.fsem(W, L, env, f[2])
        if op == "or":
            return self.fsem(W, L, env, f[1]) or self.fsem(W, L, env, f[2])
        if op == "imp":
            return (not self.fsem(W, L, env, f[1])) or self.fsem(W, L, env, f[2])
        if op == "denotes":
            return R(f[1]) is not None
        if op == "exists":
            return ex(f[1])
        if op == "refIs":
            return R(f[1]) == f[2]
        if op == "coref":
            a, b = R(f[1]), R(f[2])
            return a is not None and a == b
        if op == "attrIs":
            b = R(f[2])
            return b is not None and val(f[1], b) == f[3]
        if op == "constituent":
            b, X = R(f[2]), f[1]
            return b is not None and X < H.n and H.constituent(X, b)
        if op == "member":
            b, X = R(f[2]), f[1]
            return b is not None and X < H.n and H.means_atom(X, b)
        if op == "inComponent":
            X, c, b = f[1], f[2], R(f[3])
            return (b is not None and X < H.n and H.partitioned(X)
                    and any(H.constituent(y, b) for y in H.component(X, c)))
        if op == "reaches":
            b, Y, l = R(f[1]), f[2], f[3]
            return b is not None and Y < H.n and H.reaches(b, Y, l)
        if op == "law":
            i = f[1]
            if i >= len(L):
                return False
            args = [tm(t, env) for t in f[2]]
            return self.fsem(W, L[:i], args, L[i]["body"])
        if op == "allQ":
            return all((not self.fsem(W, L, [x] + env, f[1])) or self.fsem(W, L, [x] + env, f[2])
                       for x in range(self.nDesc))
        if op == "someQ":
            return any(self.fsem(W, L, [x] + env, f[1]) and self.fsem(W, L, [x] + env, f[2])
                       for x in range(self.nDesc))
        raise ValueError(op)

    def report_ok(self, W, r):
        ref, ex, val = W
        pol = self.policy.get(r.get("source", 0), "record")
        b = ref(r["desc"])
        if pol == "record":
            return True
        if pol == "ifDenotes":
            return b is None or val(r["attr"], b) == r["claim"]
        if pol == "strict":
            return b is not None and val(r["attr"], b) == r["claim"]
        raise ValueError(pol)

    def worlds(self, extra_formulas, max_worlds):
        """Yield admissible worlds; raise TooLarge past the cap."""
        acc = {"attrs": set(), "ex": set()}
        for f in self.constraints + list(extra_formulas) + [l["body"] for l in self.laws]:
            collect(f, acc)
        for r in self.reports:
            acc["attrs"].add(r["attr"])
        attrs = sorted(acc["attrs"])
        if any(len(self.candOf(d)) == 0 for d in range(self.nDesc)):
            return
        total = 0
        for refs in itertools.product(*[self.candOf(d) for d in range(self.nDesc)]):
            used = sorted({r for r in refs if r is not None})
            exFree = sorted(acc["ex"] - set(used))
            valKeys = [(a, b) for a in attrs for b in used]
            total += (2 ** len(exFree)) * (2 ** len(valKeys))
            if total > max_worlds:
                raise TooLarge(total)
            refd = dict(enumerate(refs))
            ref = lambda d, refd=refd: refd.get(d, None) if d < self.nDesc else None
            for exbits in itertools.product([False, True], repeat=len(exFree)):
                exd = dict(zip(exFree, exbits))
                for b in used:
                    exd[b] = True
                ex = lambda b, exd=exd: exd.get(b, False)
                for vbits in itertools.product([False, True], repeat=len(valKeys)):
                    vd = dict(zip(valKeys, vbits))
                    val = lambda a, b, vd=vd: vd.get((a, b), False)
                    W = (ref, ex, val)
                    if not all(self.fsem(W, self.laws, [], c) for c in self.constraints):
                        continue
                    if not all(self.report_ok(W, r) for r in self.reports):
                        continue
                    yield W, total

    def polar(self, q, max_worlds):
        out, witnesses, n = set(), {}, 0
        for W, n in self.worlds([q.get("presup", "tt"), q["body"]], max_worlds):
            if not self.fsem(W, self.laws, [], q.get("presup", "tt")):
                a = "inapplicable"
            elif self.fsem(W, self.laws, [], q["body"]):
                a = "yes"
            else:
                a = "no"
            if a not in out:
                out.add(a)
                witnesses[a] = describe(W, self.nDesc)
        return out, witnesses, n

    def which(self, qual, body, max_worlds):
        poss = {x: set() for x in range(self.nDesc)}
        n = 0
        for W, n in self.worlds([qual, body], max_worlds):
            for x in range(self.nDesc):
                ok = self.fsem(W, self.laws, [x], qual) and self.fsem(W, self.laws, [x], body)
                poss[x].add("yes" if ok else "no")
        return poss, n


class TooLarge(Exception):
    pass


def describe(W, nDesc):
    ref, ex, val = W
    return {"ref": [ref(d) for d in range(nDesc)]}


def verdict(ans):
    if not ans:
        return {"outcome": "noAdmissible", "possible": []}
    if len(ans) == 1:
        return {"outcome": "determined", "possible": sorted(ans)}
    return {"outcome": "underdetermined", "possible": sorted(ans)}


# ---- validation (transcription of N's checkWF / checkQ / whichOK scope checks) ----

def _tok(inp, t, dep):
    return (t < inp["nDesc"]) if isinstance(t, int) else (t["v"] < dep)


def fml_ok(inp, f, nL, dep):
    n, laws = inp["org"]["n"], inp.get("laws", [])
    if f in ("tt", "ff"):
        return True
    op = f[0]
    if op == "not":
        return fml_ok(inp, f[1], nL, dep)
    if op in ("and", "or", "imp"):
        return fml_ok(inp, f[1], nL, dep) and fml_ok(inp, f[2], nL, dep)
    if op in ("denotes", "refIs"):
        return _tok(inp, f[1], dep)
    if op == "attrIs":
        return _tok(inp, f[2], dep)
    if op == "exists":
        return True
    if op == "coref":
        return _tok(inp, f[1], dep) and _tok(inp, f[2], dep)
    if op in ("constituent", "member"):
        return f[1] < n and _tok(inp, f[2], dep)
    if op == "inComponent":
        return f[1] < n and _tok(inp, f[3], dep)
    if op == "reaches":
        return f[2] < n and _tok(inp, f[1], dep)
    if op == "law":
        i, args = f[1], f[2]
        return (i < nL and all(_tok(inp, t, dep) for t in args) and i < len(laws)
                and len(args) == laws[i].get("arity", 1))
    if op in ("allQ", "someQ"):
        return fml_ok(inp, f[1], nL, dep + 1) and fml_ok(inp, f[2], nL, dep + 1)
    raise ValueError(op)


def check_wf(inp):
    H = Harel(inp["org"])
    laws = inp.get("laws", [])
    return (H.acyclic() and H.disjoint_source() and H.atomic_disjoint()
            and len(inp["cands"]) == inp["nDesc"]
            and all(r["desc"] < inp["nDesc"] for r in inp.get("reports", []))
            and all(fml_ok(inp, c, len(laws), 0) for c in inp.get("constraints", []))
            and all(fml_ok(inp, l["body"], i, l.get("arity", 1)) for i, l in enumerate(laws)))


def ask(inp, q, max_worlds=2_000_000):
    """One query → oracle reply in the Lab's comparable form."""
    nL = len(inp.get("laws", []))
    kind = q.get("kind", "polar")
    if not check_wf(inp):
        return {"class": "refusal", "kind": "invalid", "decline": "malformed"}
    try:
        if kind == "which":
            if not (fml_ok(inp, q["qual"], nL, 1) and fml_ok(inp, q["body"], nL, 1)):
                return {"class": "refusal", "kind": "invalid", "decline": "outOfScope"}
            poss, n = Model(inp).which(q["qual"], q["body"], max_worlds)
            return {"class": "answer", "setting": "which", "worlds_bound": n,
                    "status": [{"description": x, **verdict(poss[x])} for x in range(inp["nDesc"])]}
        if not (fml_ok(inp, q.get("presup", "tt"), nL, 0) and fml_ok(inp, q["body"], nL, 0)):
            return {"class": "refusal", "kind": "invalid", "decline": "outOfScope"}
        ans, wit, n = Model(inp).polar(q, max_worlds)
        return {"class": "answer", "setting": "polar", "worlds_bound": n, **verdict(ans), "witnesses": wit}
    except TooLarge as e:
        return {"class": "resource", "what": "oracle_too_large", "worlds_bound": e.args[0]}


def main(argv):
    max_worlds = 2_000_000
    files = []
    i = 0
    while i < len(argv):
        if argv[i] == "--max-worlds":
            max_worlds = int(argv[i + 1]); i += 2
        else:
            files.append(argv[i]); i += 1
    for path in files:
        with open(path) as fh:
            j = json.load(fh)
        qs = j.get("queries") or [j["query"]]
        for q in qs:
            print(json.dumps({"file": path, "name": q.get("name", ""), **ask(j["input"], q, max_worlds)}))


if __name__ == "__main__":
    main(sys.argv[1:])

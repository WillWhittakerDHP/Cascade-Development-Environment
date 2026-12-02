"""Independent transparent evaluator for families of finite relational structures.

Reads the same spec as `cascadelab.lean.relational` and computes the answer field by explicit
enumeration, written from N's *declarative* definitions (`Cascade/Language/Basic.lean`: `sat`,
`Question.answer`, `Question.verdict`; `Cascade/Language/Table.lean`: `Listed.family`,
`IntervalSpec.family` = known ⊆ extent ⊆ known ∪ open, constraints satisfied, domains and
denotations fixed by the known table).  It never calls N.  It also returns, for every possible
answer, the witness members (the open tuples switched on), so a disagreement can be checked by
hand or encoded in Lean.

Semantics notes reproduced from N: a non-denoting term makes an atom false (`not_sat_rel_of_none`);
`eq` needs both sides to denote the same element; quantifiers range over `dom s`; sentences use the
empty assignment; `imp` is `or (not ·)`.
"""
import itertools


class SpecError(ValueError):
    pass


def _nat(x, where):
    if isinstance(x, bool) or not isinstance(x, int) or x < 0:
        raise SpecError(f"{where}: expected a natural number, got {x!r}")
    return x


def _natkey(k, where):
    if isinstance(k, int) and not isinstance(k, bool) and k >= 0:
        return k
    if isinstance(k, str) and k.isdigit() and str(int(k)) == k:
        return int(k)
    raise SpecError(f"{where}: key {k!r} is not a canonical natural number")


def validate_spec(spec):
    """Reject anything the Lean adapter would otherwise coerce (strings, floats, negatives, colliding
    keys).  Both the Lean emitter and the enumeration run only on validated specs."""
    def natmap(m, where, val):
        keys = {}
        for k, v in m.items():
            kk = _natkey(k, where)
            if kk in keys:
                raise SpecError(f"{where}: keys {keys[kk]!r} and {k!r} collide")
            keys[kk] = k
            val(v, f"{where}[{k}]")

    def natlist(v, w):
        if not isinstance(v, list):
            raise SpecError(f"{w}: expected a list")
        for i, x in enumerate(v):
            _nat(x, f"{w}[{i}]")

    def term(t, w):
        if not (isinstance(t, dict) and len(t) == 1 and ("c" in t or "x" in t)):
            raise SpecError(f"{w}: term must be {{'c': n}} or {{'x': n}}")
        _nat(next(iter(t.values())), w)

    def fml(f, w):
        if f in ("tt", "ff"):
            return
        if not isinstance(f, list) or not f:
            raise SpecError(f"{w}: bad formula {f!r}")
        op = f[0]
        if op == "not" and len(f) == 2:
            fml(f[1], w)
        elif op in ("and", "or", "imp") and len(f) == 3:
            fml(f[1], w); fml(f[2], w)
        elif op == "rel" and len(f) == 3 and isinstance(f[2], list):
            _nat(f[1], w); [term(t, w) for t in f[2]]
        elif op == "eq" and len(f) == 3:
            term(f[1], w); term(f[2], w)
        elif op in ("ex", "all") and len(f) == 4:
            _nat(f[1], w); _nat(f[2], w); fml(f[3], w)
        else:
            raise SpecError(f"{w}: bad formula {str(f)[:80]}")

    natmap(spec["arity"], "arity", natlist)
    natmap(spec.get("const_sort", {}), "const_sort", _nat)
    fam = spec["family"]
    if set(fam) not in ({"interval"}, {"listed"}):
        raise SpecError("family must be exactly one of interval/listed")
    tables = []
    if "interval" in fam:
        v = fam["interval"]
        tables.append({"dom": v.get("dom", {}), "const": v.get("const", {}), "holds": v.get("known", {})})
        seen = set()
        for i, item in enumerate(v.get("open", [])):
            if not (isinstance(item, list) and len(item) == 2):
                raise SpecError(f"open[{i}]: expected [rel, [elts]]")
            _nat(item[0], f"open[{i}]"); natlist(item[1], f"open[{i}]")
            key = (item[0], tuple(item[1]))
            if key in seen:
                raise SpecError(f"open[{i}]: duplicate open tuple {item}")
            seen.add(key)
        cons = v.get("constraints", [])
    else:
        tables = fam["listed"]["tables"]
        cons = fam["listed"].get("constraints", [])
    for j, t in enumerate(tables):
        natmap(t.get("dom", {}), f"table[{j}].dom", natlist)
        natmap(t.get("const", {}), f"table[{j}].const", _nat)
        natmap(t.get("holds", {}), f"table[{j}].holds", lambda v, w: [natlist(x, w) for x in v])
    for i, c in enumerate(cons):
        fml(c, f"constraint[{i}]")
    q = spec["question"]
    fml(q.get("presup", "tt"), "presup"); fml(q["body"], "body")
    if "allowance" in spec:
        _nat(spec["allowance"], "allowance")
    return True


class Spec:
    def __init__(self, spec):
        self.spec = spec
        self.arity = {int(k): v for k, v in spec["arity"].items()}
        self.const_sort = {int(k): v for k, v in spec.get("const_sort", {}).items()}
        fam = spec["family"]
        self.kind = "interval" if "interval" in fam else "listed"
        self.fam = fam[self.kind]


def _tbl(t):
    return ({int(k): list(v) for k, v in t.get("dom", {}).items()},
            {int(k): v for k, v in t.get("const", {}).items()},
            {int(k): {tuple(x) for x in v} for k, v in t.get("holds", {}).items()})


def term_eval(t, const, rho):
    if "c" in t:
        return const.get(int(t["c"]))
    return rho.get(int(t["x"]))


def sat(T, rho, f):
    dom, const, holds = T
    if f == "tt":
        return True
    if f == "ff":
        return False
    op = f[0]
    if op == "not":
        return not sat(T, rho, f[1])
    if op == "and":
        return sat(T, rho, f[1]) and sat(T, rho, f[2])
    if op == "or":
        return sat(T, rho, f[1]) or sat(T, rho, f[2])
    if op == "imp":
        return (not sat(T, rho, f[1])) or sat(T, rho, f[2])
    if op == "rel":
        es = [term_eval(t, const, rho) for t in f[2]]
        if any(e is None for e in es):
            return False
        return tuple(es) in holds.get(int(f[1]), set())
    if op == "eq":
        a, b = term_eval(f[1], const, rho), term_eval(f[2], const, rho)
        return a is not None and a == b
    if op in ("ex", "all"):
        x, s, g = int(f[1]), int(f[2]), f[3]
        vals = (sat(T, {**rho, x: e}, g) for e in dom.get(s, []))
        return any(vals) if op == "ex" else all(vals)
    raise ValueError(op)


def answer(T, q):
    if not sat(T, {}, q.get("presup", "tt")):
        return "inapplicable"
    return "yes" if sat(T, {}, q["body"]) else "no"


def members(spec, cap=1 << 20):
    """Yield (label, table) for every member of the declared family (constraints applied)."""
    S = Spec(spec)
    cons = S.fam.get("constraints", [])
    if S.kind == "listed":
        for i, t in enumerate(S.fam["tables"]):
            T = _tbl(t)
            if all(sat(T, {}, c) for c in cons):
                yield ("table", i), T
        return
    v = S.fam
    dom, const, known = _tbl({"dom": v.get("dom", {}), "const": v.get("const", {}), "holds": v.get("known", {})})
    opn = [(int(r), tuple(es)) for r, es in v.get("open", [])]
    if 2 ** len(opn) > cap:
        raise OverflowError(f"2^{len(opn)} members exceed cap {cap}")
    for bits in itertools.product((False, True), repeat=len(opn)):
        holds = {r: set(ts) for r, ts in known.items()}
        on = []
        for b, (r, es) in zip(bits, opn):
            if b:
                holds.setdefault(r, set()).add(es)
                on.append([r, list(es)])
        T = (dom, const, holds)
        if all(sat(T, {}, c) for c in cons):
            yield ("open_on", on), T


def _canon(T):
    dom, const, holds = T
    return (tuple(sorted((k, tuple(v)) for k, v in dom.items())), tuple(sorted(const.items())),
            tuple(sorted((r, tuple(sorted(ts))) for r, ts in holds.items() if ts)))


def field(spec, cap=1 << 20, keep_witnesses=3):
    validate_spec(spec)
    q = spec["question"]
    poss, wit, n, distinct = set(), {}, 0, set()
    for label, T in members(spec, cap):
        n += 1
        distinct.add(_canon(T))
        a = answer(T, q)
        poss.add(a)
        w = wit.setdefault(a, [])
        if len(w) < keep_witnesses:
            w.append(label)
    if not poss:
        out = {"outcome": "noAdmissible", "possible": []}
    elif len(poss) == 1:
        out = {"outcome": "determined", "possible": sorted(poss)}
    else:
        out = {"outcome": "underdetermined", "possible": sorted(poss)}
    out["members"] = n                       # admissible subsets / listed tables
    out["distinct_interpretations"] = len(distinct)
    out["witnesses"] = wit
    return out


def well_typed(spec):
    """Transcription of N `Formula.wellTyped` for questions and constraints (sorts of terms)."""
    S = Spec(spec)

    def sort_of(t, gv):
        return S.const_sort.get(int(t["c"])) if "c" in t else gv.get(int(t["x"]))

    def wt(f, gv):
        if f in ("tt", "ff"):
            return True
        op = f[0]
        if op == "not":
            return wt(f[1], gv)
        if op in ("and", "or", "imp"):
            return wt(f[1], gv) and wt(f[2], gv)
        if op == "rel":
            ar = S.arity.get(int(f[1]), [])
            return len(ar) == len(f[2]) and all(sort_of(t, gv) == s for t, s in zip(f[2], ar))
        if op == "eq":
            a, b = sort_of(f[1], gv), sort_of(f[2], gv)
            return a is not None and a == b
        if op in ("ex", "all"):
            return wt(f[3], {**gv, int(f[1]): int(f[2])})
        return False

    q = spec["question"]
    return (wt(q.get("presup", "tt"), {}) and wt(q["body"], {})
            and all(wt(c, {}) for c in S.fam.get("constraints", [])))

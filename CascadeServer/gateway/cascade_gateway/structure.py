"""Structural comparison of statements (CASCADE-STRUCT-1): Loogle-style matching over Cascade's own declarations.

Input is the structural tree DeclTrace writes with CASCADELAB_STREE=1 (CASCADE-STREE-1; see DeclTrace.body.lean): a
constant is a string, a bound variable a de Bruijn index (int), and nodes are lists tagged "@" (application),
"A"/"L" (∀/λ with binder info), "Z" (let), "P"/"T" (sorts), "n"/"s" (literals), "p" (projection), "*" (an instance
argument, erased so statements compare modulo instances, as Loogle does), "?" and "…" (truncated).

A statement is split into its leading binders (variables and hypotheses alike) and its conclusion. Matching is
first-order and syntactic on these trees, nothing is unfolded or unified up to definitional equality, so:

  instance_of(G, S)   S follows from G by instantiating G's binders: G's conclusion matches S's conclusion with G's
                      binders as pattern variables, and every binder of G is then either determined by the match or
                      matched to a binder of S with the same (instantiated) type. G is a generalization of S, or the
                      same statement up to renaming and reordering of binders when the converse also holds.
                      Extra binders of S (hypotheses G does without) are reported.
  pattern search      a pattern (an elaborated term, or a declaration's own statement) matched against every
                      conclusion and every subterm of a statement.

A match is a lead for a mathematician to read: it establishes a syntactic relation between two printed statements,
not an equivalence of meaning, and no match says nothing about absence (definitional unfolding is not tried).

Pure functions only: the gateway, the sweep and the tests use this file unchanged.
"""
from __future__ import annotations

import hashlib
import json
from collections import defaultdict

SCHEMA = "CASCADE-STRUCT-1"
WILD = ("*",)
MAX_BACKTRACK = 2000


# ---------------------------------------------------------------------------------------------------- trees
def freeze(t):
    """JSON tree → hashable tuples (strings and ints unchanged)."""
    if isinstance(t, list):
        return tuple(freeze(x) for x in t)
    return t


def split(t):
    """Leading binders [(binder info, domain)] and the conclusion; each domain and the conclusion are closed over the
    peeled binders: a reference to peeled binder k becomes ("x", k)."""
    binders, depth_terms = [], []
    while isinstance(t, tuple) and t and t[0] == "A":
        binders.append((t[1], t[2]))
        t = t[3]
    n = len(binders)
    doms = [(bi, close(d, 0, k)) for k, (bi, d) in enumerate(binders)]
    return doms, close(t, 0, n)


def close(t, depth, nb):
    """Replace a bound variable that points past `depth` inner binders into the nb peeled binders by ("x", level)."""
    if isinstance(t, int):
        if t < depth:
            return t
        return ("x", nb - 1 - (t - depth))
    if not isinstance(t, tuple) or not t:
        return t
    tag = t[0]
    if tag in ("A", "L"):
        return (tag, t[1], close(t[2], depth, nb), close(t[3], depth + 1, nb))
    if tag == "Z":
        return (tag, close(t[1], depth, nb), close(t[2], depth, nb), close(t[3], depth + 1, nb))
    if tag == "x":
        return t
    return (tag,) + tuple(close(x, depth, nb) for x in t[1:])


def has_loose(t, depth=0):
    """Does t mention an inner bound variable that is not bound inside t (relative to `depth`)?"""
    if isinstance(t, int):
        return t >= depth
    if not isinstance(t, tuple) or not t:
        return False
    tag = t[0]
    if tag in ("A", "L"):
        return has_loose(t[2], depth) or has_loose(t[3], depth + 1)
    if tag == "Z":
        return has_loose(t[1], depth) or has_loose(t[2], depth) or has_loose(t[3], depth + 1)
    if tag == "x":
        return False
    return any(has_loose(x, depth) for x in t[1:])


def consts(t, acc=None):
    """Constants mentioned (strings), instance arguments excluded."""
    acc = set() if acc is None else acc
    if isinstance(t, str):
        acc.add(t)
    elif isinstance(t, tuple) and t:
        tag = t[0]
        if tag in ("@", "@~", "Z"):
            for x in t[1:]:
                consts(x, acc)
        elif tag in ("A", "L"):
            consts(t[2], acc); consts(t[3], acc)
        elif tag == "p":
            consts(t[3], acc)
    return acc


def head(t):
    """The head constant of a term (through applications), or None for a variable/binder head."""
    while isinstance(t, tuple) and t and t[0] == "@":
        t = t[1]
    return t if isinstance(t, str) else None


def digest(t) -> str:
    return hashlib.sha256(json.dumps(t, separators=(",", ":"), ensure_ascii=False).encode()).hexdigest()[:16]


def subterms(t, depth=0, open_=False):
    """Every application node of t that is closed w.r.t. inner binders; with open_, also those that mention a
    variable bound inside t (the body of ∀ x, ∃ x, fun x, a set-builder), as Loogle matches them."""
    if isinstance(t, tuple) and t:
        tag = t[0]
        if tag == "@" and (open_ or not has_loose(t, depth)):
            yield t
        if tag in ("A", "L"):
            yield from subterms(t[2], depth, open_)
            yield from subterms(t[3], depth + 1, open_)
        elif tag == "Z":
            yield from subterms(t[1], depth, open_); yield from subterms(t[2], depth, open_)
            yield from subterms(t[3], depth + 1, open_)
        elif tag in ("@", "p"):
            for x in t[1:]:
                yield from subterms(x, depth, open_)


# ---------------------------------------------------------------------------------------------------- matching
def match(p, t, sub, pvars, open_=False):
    """Match pattern p against term t, extending `sub` (pattern var → term) in place; pattern variables are ("x", k)
    with k in pvars. Returns True/False; on False `sub` may hold partial bindings (callers copy). With open_ (a
    written pattern against a subterm, pattern search only), a pattern variable may stand for a term that mentions a
    variable bound inside the statement, as Loogle's does."""
    if p == WILD or t == WILD:
        return True
    if isinstance(p, tuple) and len(p) == 2 and p[0] == "x" and p[1] in pvars:
        k = p[1]
        if k in sub:
            return sub[k] == t
        if has_loose(t) and not open_:
            return False
        sub[k] = t
        return True
    if isinstance(p, tuple) and p and p[0] == "@~":
        # a written application f a₁ … aₖ: matches f applied to n ≥ k arguments, a₁ … aₖ against the last k
        # (implicit and instance arguments, which a written pattern omits, come first). A pattern variable in head
        # position (?P a) stands for the whole function part: the head with the arguments before the last k.
        if isinstance(t, tuple) and t and t[0] == "@" and len(t) - 2 >= len(p) - 2:
            k = len(p) - 2
            fn = t[1]
            if isinstance(p[1], tuple) and len(p[1]) == 2 and p[1][0] == "x" and p[1][1] in pvars and len(t) - 2 > k:
                fn = t[:len(t) - k]
            return match(p[1], fn, sub, pvars, open_) and \
                all(match(a, b, sub, pvars, open_) for a, b in zip(p[2:], t[len(t) - k:]))
        if len(p) == 2:
            return match(p[1], t, sub, pvars, open_)
        return False
    if isinstance(p, tuple):
        if not isinstance(t, tuple) or len(p) != len(t) or (p and p[0] != t[0]):
            return False
        return all(match(a, b, sub, pvars, open_) for a, b in zip(p[1:], t[1:])) if p else True
    return p == t


def subst(t, sub):
    if isinstance(t, tuple):
        if len(t) == 2 and t[0] == "x" and t[1] in sub:
            return sub[t[1]]
        return tuple(subst(x, sub) for x in t)
    return t


class Stmt:
    """A declaration's statement, prepared for matching."""
    __slots__ = ("name", "binders", "concl", "consts", "head", "key", "nb")

    def __init__(self, name, tree):
        self.name = name
        self.binders, self.concl = split(freeze(tree))
        self.nb = len(self.binders)
        self.consts = frozenset(consts(self.concl).union(*[consts(d) for _, d in self.binders]))
        self.head = head(self.concl)
        self.key = digest([self.binders, self.concl])


def instance_of(g: Stmt, s: Stmt):
    """Does S follow from G by instantiation? Returns None, or {"binding": G binder → S term (printed),
    "extra": S binders unused by G} where extra binders are S hypotheses or variables G does without."""
    pvars = set(range(g.nb))
    sub = {}
    if not match(g.concl, s.concl, sub, pvars):
        return None
    # S's own binders are rigid ("x", j); a G binder bound to ("x", j) must have the type of S binder j.
    used = set()
    for k, j in list(sub.items()):
        if isinstance(j, tuple) and len(j) == 2 and j[0] == "x":
            used.add(j[1])
    todo = [k for k in range(g.nb) if k not in sub]
    budget = [MAX_BACKTRACK]

    def assign(i, sub, used):
        if budget[0] <= 0:
            return None
        budget[0] -= 1
        if i == len(todo):
            # bound binders: types must agree
            for k, t in sub.items():
                if isinstance(t, tuple) and len(t) == 2 and t[0] == "x" and k < g.nb:
                    want = subst(g.binders[k][1], sub)
                    if not match(want, s.binders[t[1]][1], dict(sub), set()) and want != s.binders[t[1]][1]:
                        return None
            return sub, used
        k = todo[i]
        want_raw = g.binders[k][1]
        for j in range(s.nb):
            if j in used:
                continue
            sub2 = dict(sub)
            if match(want_raw, s.binders[j][1], sub2, pvars):
                sub2[k] = ("x", j)
                r = assign(i + 1, sub2, used | {j})
                if r:
                    return r
        return None

    r = assign(0, sub, used)
    if not r:
        return None
    sub, used = r
    # every remaining S binder the conclusion (via the substitution) does not mention is extra
    mentioned = set()

    def collect(t):
        if isinstance(t, tuple):
            if len(t) == 2 and t[0] == "x":
                mentioned.add(t[1])
            else:
                for x in t:
                    collect(x)
    for t in sub.values():
        collect(t)
    extra = [j for j in range(s.nb) if j not in mentioned and j not in used]
    return {"binding": {k: show(t) for k, t in sorted(sub.items())}, "extra": extra}


def show(t) -> str:
    """Compact printing of a closed tree, for reports (not Lean syntax)."""
    if isinstance(t, str):
        return t
    if isinstance(t, int):
        return f"#{t}"
    if isinstance(t, tuple) and t:
        if t[0] == "x":
            return f"x{t[1]}"
        if t == WILD:
            return "_"
        if t[0] == "@":
            return "(" + " ".join(show(x) for x in t[1:]) + ")"
        if t[0] in ("A", "L"):
            return f"({'∀' if t[0] == 'A' else 'λ'} {show(t[2])}, {show(t[3])})"
        if t[0] in ("P", "T"):
            return {"P": "Prop", "T": "Type"}[t[0]]
        if t[0] in ("n", "s"):
            return t[1]
        return "(" + " ".join(show(x) for x in t) + ")"
    return str(t)


# ---------------------------------------------------------------------------------------------------- index
class StructIndex:
    """Statements of one corpus (a build's own declarations, or an experimental overlay), with an inverted index on
    constants for candidate pruning."""

    def __init__(self, records):
        """records: iterable of (name, tree, meta dict)."""
        self.stmts, self.meta = {}, {}
        self.by_const = defaultdict(set)
        self.by_key = defaultdict(list)
        for name, tree, meta in records:
            try:
                st = Stmt(name, tree)
            except RecursionError:
                continue
            self.stmts[name], self.meta[name] = st, meta
            self.by_key[st.key].append(name)
            for c in st.consts:
                self.by_const[c].add(name)

    def candidates(self, need):
        """Names whose statements mention every constant in `need`."""
        if not need:
            return set(self.stmts)
        ordered = sorted(need, key=lambda c: len(self.by_const.get(c, ())))
        out = set(self.by_const.get(ordered[0], ()))
        for c in ordered[1:]:
            out &= self.by_const.get(c, set())
            if not out:
                break
        return out

    def specializations(self, g: Stmt, limit=50):
        """Statements S (here) that follow from G by instantiation."""
        out = []
        for n in sorted(self.candidates(g.consts)):
            s = self.stmts[n]
            if n == g.name or s.nb < 0:
                continue
            r = instance_of(g, s)
            if r is not None:
                out.append((n, r))
                if len(out) >= limit:
                    break
        return out

    def generalizations(self, s: Stmt, limit=50):
        """Statements G (here) from which S follows by instantiation: G's constants ⊆ S's constants."""
        cands = set()
        for c in s.consts:
            cands |= self.by_const.get(c, set())
        out = []
        for n in sorted(cands):
            g = self.stmts[n]
            if n == s.name or not g.consts <= s.consts:
                continue
            r = instance_of(g, s)
            if r is not None:
                out.append((n, r))
                if len(out) >= limit:
                    break
        return out

    def pattern(self, pat_tree, nvars, limit=50, where="anywhere"):
        """Statements matching a pattern whose free pattern variables are ("x", 0..nvars-1). A pattern P₁ → … → Q
        matches a statement whose conclusion matches Q and whose hypotheses include matches of P₁ …, in any order;
        any other pattern matches the conclusion, or (where="anywhere") a hypothesis or any subterm."""
        pat = freeze(pat_tree)
        prem = []
        while isinstance(pat, tuple) and pat and pat[0] == "A":
            prem.append(pat[2])
            pat = pat[3]
        need = consts(pat).union(*[consts(q) for q in prem])
        pvars = set(range(nvars))
        out = []
        for n in sorted(self.candidates(need)):
            st = self.stmts[n]
            hit = None
            sub = {}
            if match(pat, st.concl, sub, pvars) and _premises(prem, st, sub, pvars, set()):
                hit = "conclusion"
            elif not prem and where == "anywhere":
                for _, d in st.binders:
                    if any(match(pat, u, {}, pvars, True) for u in [d, *subterms(d, 0, True)]):
                        hit = "hypothesis"
                        break
                if not hit and any(match(pat, u, {}, pvars, True) for u in subterms(st.concl, 0, True)):
                    hit = "subterm"
            if hit:
                out.append((n, hit))
                if len(out) >= limit:
                    break
        return out


def _premises(prem, st, sub, pvars, used):
    if not prem:
        return True
    for j, (_, d) in enumerate(st.binders):
        if j in used:
            continue
        s2 = dict(sub)
        if match(prem[0], d, s2, pvars) and _premises(prem[1:], st, s2, pvars, used | {j}):
            sub.update(s2)
            return True
    return False


# ---------------------------------------------------------------------------------------------------- written patterns
INFIX = [  # (token, constant, precedence, right-assoc, swap arguments)
    ("↔", "Iff", 20, False, False), ("→", None, 25, True, False),
    ("∨", "Or", 30, True, False), ("∧", "And", 35, True, False),
    ("=", "Eq", 50, False, False), ("≠", "Ne", 50, False, False), ("≤", "LE.le", 50, False, False),
    ("<", "LT.lt", 50, False, False), ("≥", "GE.ge", 50, False, False), (">", "GT.gt", 50, False, False),
    ("∈", "Membership.mem", 50, False, True), ("∉", "∉", 50, False, True), ("⊆", "HasSubset.Subset", 50, False, False),
    ("++", "HAppend.hAppend", 65, True, False), ("+", "HAdd.hAdd", 65, False, False),
    ("-", "HSub.hSub", 65, False, False), ("*", "HMul.hMul", 70, False, False), ("/", "HDiv.hDiv", 70, False, False),
    ("∘", "Function.comp", 90, True, False),
]
OPS = {t: (c, p, r, sw) for t, c, p, r, sw in INFIX}
_TOK = None


def _tokens(text):
    import re
    global _TOK
    if _TOK is None:
        ops = "|".join(re.escape(t) for t in sorted(OPS, key=len, reverse=True))
        _TOK = re.compile(rf"\s+|(?P<num>\d+)|(?P<var>\?[A-Za-z_][\w']*)|(?P<op>{ops}|[()¬_])|"
                          rf"(?P<id>[^\s()¬?\d][^\s()]*?)(?=\s|$|[()]|{ops})", re.U)
    out, i = [], 0
    while i < len(text):
        m = _TOK.match(text, i)
        if not m or m.end() == i:
            raise ValueError(f"cannot read the pattern at: {text[i:i + 20]!r}")
        i = m.end()
        for k in ("num", "var", "op", "id"):
            if m.group(k):
                out.append((k, m.group(k)))
                break
    return out


def parse_pattern(text, resolve):
    """A pattern written as Lean-like text → (tree, number of pattern variables). `?x` names a pattern variable
    (repeated occurrences must agree), `_` matches anything, a constant is written by its full name or a unique
    dotted suffix (resolve(name) → full name, or raises ValueError), application is juxtaposition (implicit and
    instance arguments omitted, as in Lean source), and the usual infix connectives and relations
    (= ≠ ↔ → ∧ ∨ ¬ ≤ < ∈ ∉ ⊆ + - * / ++ ∘) and numerals are understood. No binders (∀ ∃ fun) in v1: write the
    conclusion's shape, or search for a declaration's own statement with match="related"."""
    toks, pos, names = _tokens(text), [0], {}

    def peek():
        return toks[pos[0]] if pos[0] < len(toks) else (None, None)

    def take():
        t = peek(); pos[0] += 1; return t

    def atom():
        k, v = peek()
        if k == "var":
            take()
            return ("x", names.setdefault(v, len(names)))
        if k == "num":
            take()
            return ("@~", "OfNat.ofNat", ("n", v), WILD)
        if k == "op" and v == "_":
            take()
            return WILD
        if k == "op" and v == "(":
            take()
            e = expr(0)
            if take() != ("op", ")"):
                raise ValueError("unbalanced parentheses")
            return e
        if k == "op" and v == "¬":
            take()
            return ("@~", "Not", app())
        if k == "id":
            take()
            return resolve(v)
        raise ValueError(f"unexpected {v!r}")

    def starts_atom():
        k, v = peek()
        return k in ("var", "num", "id") or (k == "op" and v in ("(", "_", "¬"))

    def app():
        f = atom()
        args = []
        while starts_atom() and not (peek() == ("op", "¬") and args == [] and False):
            args.append(atom())
        return ("@~", f, *args) if args else f

    def expr(minp):
        lhs = app()
        while True:
            k, v = peek()
            if k != "op" or v not in OPS:
                return lhs
            c, p, right, swap = OPS[v]
            if p < minp:
                return lhs
            take()
            rhs = expr(p if right else p + 1)
            if c is None:
                lhs = ("A", "d", lhs, rhs)
            elif c == "∉":
                lhs = ("@~", "Not", ("@~", "Membership.mem", rhs, lhs))
            else:
                a, b = (rhs, lhs) if swap else (lhs, rhs)
                lhs = ("@~", c, a, b)

    tree = expr(0)
    if pos[0] != len(toks):
        raise ValueError(f"unexpected {toks[pos[0]][1]!r}")
    return tree, len(names)

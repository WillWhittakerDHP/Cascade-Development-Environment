#!/usr/bin/env python3
"""Explicit equivalence proofs between definitions (CE-36 finder, class 3) and lower-ranked leads (class 5).

What counts as an equivalence between two definitions here, all read from elaborated statements:

  iff / eq / heq / and_conv   a theorem `∀ …, P xs ↔ Q ys` (or `=`, `HEq`, `(A → B) ∧ (B → A)`) whose two sides
                              are two different constants applied to distinct bound variables of the theorem
                              (instance arguments aside), one side's variables among the other's
  converse_pair               two theorems `∀ …, P xs → Q ys` and `∀ …, Q ys → P xs` (the second's statement is
                              exactly the first's converse, digest for digest)
  unfolded_body               a theorem `P xs ↔ E` (or `=`) where `E` is, structurally, the body of another
                              definition `Q` with its parameters renamed
  equiv_value                 a value of an `Equiv`/`Iso`-like type (by its head's name: …Equiv, …Iso, ≃) between
                              two types or structures of the population
  alias_definition            a definition whose body is another population constant applied to its own
                              parameters (no theorem needed: it unfolds to the other)

Scope is `unconditional` when the statement has no hypothesis (a binder whose type is a proposition, instance
binders aside) and `conditional` otherwise, with the hypotheses listed by head constant.

A family is an unordered pair of canonical classes (so the copies of either side are members) with every piece
of evidence found for it.
"""
import re

from families import h, what_kind

EQUIV_HEAD = re.compile(r"(Equiv|Iso|Homeomorph|Equivalence|≃\w*)$")
MIN_BODY = 5          # an unfolded body smaller than this matches by accident
MIN_CONCLUSION = 3    # special cases are sought among conclusions of at least this many distinct applications


def last(name):
    return name.rsplit(".", 1)[-1]


class Finder:
    def __init__(self, an):
        self.an = an
        self.pop = an.pop
        self.D = an.pop.decls
        self.by_canon = {}
        for d in self.D:
            if an.top(d):
                self.by_canon.setdefault(an.B.dig[d["i"]], []).append(d["i"])
        self.pairs = {}        # (keyP, keyQ) -> {"evidence": [...], "sides": {key: {...}}}

    # -- sides

    def applied(self, side, unit):
        """`side` as a constant applied to distinct variables: (key, decl index or None, name, variables)."""
        if not side or side.get("shape") != "const" or not side.get("head"):
            return None
        name = side["head"]
        i = self.pop.resolve(name, unit)
        binders = self.D[i].get("binders", "") if i is not None else None
        vs = []
        for k, a in enumerate(side["args"]):
            if a[0] == "v" and a[1:].isdigit():
                v = int(a[1:])
                if v in vs:
                    return None
                vs.append(v)
            elif binders is not None and k < len(binders) and binders[k] == "c":
                continue                                    # an instance argument of a population constant
            elif binders is None and a[:2] in ("k:", "a:") and last(a[2:]).startswith("inst"):
                continue                                    # … of a Mathlib or core constant
            else:
                return None
        if i is not None and not self.an.top(self.D[i]):
            return None                                     # a constructor, a projection, a generated helper
        key = self.an.B.dig[i] if i is not None else "n:" + name
        return key, i, name, vs

    def hyps(self, d, drop_last=False):
        hs = d.get("hyps", [])
        if drop_last and hs:
            hs = hs[:-1]
        return [{"head": x.get("head") or x.get("core_head"), "shape": x.get("shape"), "dependent": x.get("dep")}
                for x in hs]

    def add(self, a, b, form, th, hyps, note=None):
        (ka, ia, na, va), (kb, ib, nb, vb) = a, b
        if ia is None and ib is None:
            return                                          # two Mathlib constants: not ours to consolidate
        if (ka, na) > (kb, nb):
            (ka, ia, na, va), (kb, ib, nb, vb) = (kb, ib, nb, vb), (ka, ia, na, va)
        p = self.pairs.setdefault((ka, kb), {"evidence": [], "names": [set(), set()], "idx": [set(), set()], "seen": set()})
        p["names"][0].add(na); p["names"][1].add(nb)
        if ia is not None:
            p["idx"][0].add(ia)
        if ib is not None:
            p["idx"][1].add(ib)
        ev = self.pop.where(th)
        ev.update({"form": form, "scope": "conditional" if hyps else "unconditional", "hypotheses": hyps,
                   "between": [na, nb], "pointwise": bool(va or vb), "sorry": self.an.sorry[th["i"]]})
        if note:
            ev["note"] = note
        if (th["i"], form) not in p["seen"]:
            p["seen"].add((th["i"], form))
            p["evidence"].append(ev)

    # -- the forms

    def scan(self):
        an, D = self.an, self.D
        # bodies of definitions, by canonical digest of the open expression
        bodies = {}
        for d in D:
            if d["kind"] in ("definition", "abbrev") and an.top(d) and "body" in d and d["body"]["n"] >= MIN_BODY \
                    and not d.get("type_is_prop"):
                bodies.setdefault(an.B.expr(d["body"], d["unit"]), []).append(d["i"])
        statements = {}
        for d in D:
            if d["kind"] == "theorem" and an.top(d):
                statements.setdefault(an.B.dig[d["i"]], []).append(d["i"])
        self.statements = statements
        self.halves, self.flips, self.converses = [], [], []
        for d in D:
            if not an.top(d):
                continue
            unit = d["unit"]
            c = d.get("concl") or {}
            kind = c.get("kind")
            if d["kind"] == "theorem" or d.get("type_is_prop"):
                if kind in ("iff", "eq", "heq", "and_conv"):
                    a, b = self.applied(c["lhs"], unit), self.applied(c["rhs"], unit)
                    if a and b and a[2] != b[2] and nested(a[3], b[3]):
                        note = "the two sides are also definitional copies" if a[0] == b[0] else None
                        self.add(a, b, kind, d, self.hyps(d), note)
                    elif kind in ("iff", "eq"):
                        for x, other in ((a, c["rhs"]), (b, c["lhs"])):
                            if not x or x[1] is None or other.get("n", 0) < MIN_BODY:
                                continue
                            for q in bodies.get(an.B.expr(other, unit), ()):
                                if x[1] is not None and an.root[x[1]] == q:
                                    continue                # the definition's own unfolding
                                if len(other.get("v", [])) > D[q]["body"]["params"]:
                                    continue
                                y = (an.B.dig[q], q, D[q]["name"], list(range(D[q]["body"]["params"])))
                                if y[0] != x[0]:
                                    self.add(x, y, "unfolded_body", d, self.hyps(d),
                                             f"one side is the body of {D[q]['name']}")
                der = d.get("derived") or {}
                if d["kind"] == "theorem":
                    # the converse of an implication, as another theorem's statement
                    if "conv" in der and c.get("last_hyp"):
                        for t in statements.get(an.B.statement(der["conv"], unit), ()):
                            if t != d["i"]:
                                self.converses.append((d["i"], t))
                    for part in ("mp", "mpr"):
                        if part in der:
                            for t in statements.get(an.B.statement(der[part], unit), ()):
                                if t != d["i"]:
                                    self.halves.append((d["i"], t, part))
                    if "flip" in der:
                        for t in statements.get(an.B.statement(der["flip"], unit), ()):
                            if t != d["i"] and an.B.dig[t] != an.B.dig[d["i"]]:
                                self.flips.append((d["i"], t))
            if d["kind"] in ("definition", "abbrev") and "body" in d and not d.get("type_is_prop"):
                # an alias: the body is another population constant applied to the definition's own parameters
                b = self.applied(d["body"], unit)
                # … every parameter passed on, once (a constant function returning another constant is no alias)
                if b and b[1] is not None and an.root[b[1]] != d["i"] and sorted(b[3]) == list(range(d["body"]["params"])):
                    me = (an.B.dig[d["i"]], d["i"], d["name"], list(range(d["body"]["params"])))
                    if me[0] != b[0]:
                        self.add(me, b, "alias_definition", d, [], "unfolds to the other by definition")
            if d["kind"] in ("definition", "abbrev", "instance", "theorem") and kind == "other":
                s = c.get("self") or {}
                if s.get("shape") == "const" and s.get("head") and EQUIV_HEAD.search(last(s["head"])):
                    ends = [x for x in s["args"] if x[:2] in ("k:", "a:")][:2]
                    if len(ends) == 2:
                        sides = []
                        for x in ends:
                            i = self.pop.resolve(x[2:], unit)
                            if i is not None and an.top(D[i]) and what_kind(D[i]) in ("type", "structure"):
                                sides.append((an.B.dig[i], i, x[2:], []))
                        if len(sides) == 2 and sides[0][1] != sides[1][1]:
                            self.add(sides[0], sides[1], "equiv_value", d, self.hyps(d), f"a value of {s['head']}")
        # converse pairs: between definitions when both ends are constants applied to variables
        seen = set()
        self.general_converses = []
        for i, t in self.converses:
            key = tuple(sorted((an.B.dig[i], an.B.dig[t])))
            d = D[i]
            c = d["concl"]
            a, b = self.applied(c["last_hyp"], d["unit"]), self.applied(c["concl_lowered"], d["unit"])
            if a and b and a[2] != b[2] and nested(a[3], b[3]):
                if (i, t) in seen or (t, i) in seen:
                    continue
                seen.add((i, t))
                self.add(a, b, "converse_pair", d, self.hyps(d, drop_last=True),
                         f"with its converse {D[t]['name']} ({self.pop.file[D[t]['unit']]})")
            elif key not in seen:
                seen.add(key)
                self.general_converses.append(key)

    # -- families

    def families(self):
        an, D = self.an, self.D
        out = []
        for (ka, kb), p in self.pairs.items():
            idxs, side_of = [], {}
            for s, k in enumerate((ka, kb)):
                for i in self.by_canon.get(k, sorted(p["idx"][s])):
                    if i not in side_of:
                        side_of[i] = s; idxs.append(i)
            if not idxs:
                continue
            ev = sorted(p["evidence"], key=lambda e: (e["scope"] != "unconditional", e["form"], e["file"], e["name"]))
            scope = "unconditional" if any(e["scope"] == "unconditional" for e in ev) else "conditional"
            forms = sorted({e["form"] for e in ev})
            sides = []
            for s, k in enumerate((ka, kb)):
                ms = [i for i in idxs if side_of[i] == s]
                sides.append({"names": sorted(p["names"][s]), "external": k.startswith("n:"),
                              "what": what_kind(D[ms[0]]) if ms else "external"})
            whats = sorted({s["what"] for s in sides if s["what"] != "external"})
            evidence = {"kind": "explicit equivalence between two definitions", "forms": forms, "theorems": ev,
                        "sides": sides, "theorem_count": len(ev),
                        "any_sorry": any(e["sorry"] for e in ev),
                        "also_definitional_copy": ka == kb}
            fam = an.family(("E", "equivalence_proof"), h("EQ", ka, kb), idxs, evidence,
                            {i: {"side": side_of[i]} for i in idxs}, scope=scope, forms=forms,
                            what="+".join(whats) if whats else "external")
            for e in ev:                                    # the evidence lives in files a migration would touch
                if e["file"] not in fam["touch_files"]:
                    fam["touch_files"].append(e["file"])
            fam["touch_files"].sort()
            fam["with_external"] = any(s["external"] for s in sides)     # the other side is Mathlib or core
            if forms == ["alias_definition"]:
                fam["class"] = "alias_definition"
                fam["id"] = "A" + fam["id"][1:]
            out.append(fam)
        # converse implications that are not between two definitions: two theorems that are one iff
        for a, b in self.general_converses:
            idxs = self.statements[a] + (self.statements[b] if b != a else [])
            ev = {"kind": "each statement is the converse of the other", "size": D[idxs[0]]["type"]["n"]}
            out.append(an.family(("C", "converse_implications"), h("CONV", a, b), idxs, ev,
                                 {i: {"direction": 0 if an.B.dig[i] == a else 1} for i in idxs},
                                 scope="unconditional" if len(D[idxs[0]].get("hyps", [])) <= 1 else "conditional",
                                 what="statement", rank="lead"))
        return out

    # -- class 5: leads

    def leads(self):
        an, D = self.an, self.D
        out = []
        # a half of an existing iff, restated
        groups = {}
        for i, t, part in self.halves:
            groups.setdefault((an.B.dig[i], an.B.dig[t]), set()).update([(i, "iff"), (t, part)])
        for (a, b), ms in groups.items():
            idxs = sorted({i for i, _ in ms})
            role = {i: r for i, r in ms}
            ev = {"kind": "one statement is a direction (mp or mpr) of the other, an iff"}
            out.append(an.family(("H", "half_of_iff"), h("HALF", a, b), idxs, ev,
                                 {i: {"role": role[i]} for i in idxs}, what="statement", rank="lead"))
        # the same statement with the two sides of its iff or equation swapped
        groups = {}
        for i, t in self.flips:
            key = tuple(sorted((an.B.dig[i], an.B.dig[t])))
            groups.setdefault(key, set()).update([i, t])
        for (a, b), ms in groups.items():
            ev = {"kind": "the same iff or equation with its sides swapped"}
            out.append(an.family(("F", "duplicate_statement_swapped"), h("FLIP", a, b), sorted(ms), ev,
                                 {i: {"orientation": 0 if an.B.dig[i] == a else 1} for i in ms},
                                 what="statement", rank="lead"))
        # the same statement up to binder info and universe levels (the loose digest), or up to binder order
        stm0, reord = {}, {}
        for d in D:
            if d["kind"] == "theorem" and an.top(d):
                stm0.setdefault(an.B.statement0(d["type"], d["unit"]), []).append(d["i"])
                c = d.get("concl", {}).get("self")
                if c:
                    key = h("RO", an.B.expr(c, d["unit"]), str(len(d.get("binders", "")) - len(d.get("hyps", []))),
                            *sorted(an.B.expr(x, d["unit"]) for x in d.get("hyps", [])))
                    reord.setdefault(key, []).append(d["i"])
        loose_sets = set()
        for dig, idxs in stm0.items():
            exact = sorted({an.B.dig[i] for i in idxs})
            if len(exact) < 2:
                continue
            loose_sets.add(tuple(exact))
            ev = {"kind": "the same statement once binder info (implicit against explicit) and universe levels are erased",
                  "exact_statements": len(exact)}
            out.append(an.family(("B", "duplicate_statement_loose"), dig, idxs, ev,
                                 {i: {"statement": exact.index(an.B.dig[i])} for i in idxs}, what="statement", rank="lead"))
        for key, idxs in reord.items():
            exact = sorted({an.B.dig[i] for i in idxs})
            if len(exact) < 2 or tuple(exact) in loose_sets:
                continue
            ev = {"kind": "same conclusion, same hypotheses as a multiset, same number of variables: the same statement "
                          "up to binder order if the variables correspond (to be read)",
                  "exact_statements": len(exact)}
            out.append(an.family(("O", "duplicate_statement_reordered"), key, idxs, ev,
                                 {i: {"statement": exact.index(an.B.dig[i])} for i in idxs}, what="statement", rank="lead"))
        # one conclusion under nested hypothesis sets
        by_concl = {}
        for d in D:
            if d["kind"] == "theorem" and an.top(d) and d.get("concl", {}).get("self", {}).get("n", 0) >= MIN_CONCLUSION:
                by_concl.setdefault(an.B.expr(d["concl"]["self"], d["unit"]), []).append(d["i"])
        for cdig, idxs in by_concl.items():
            stm = {}
            for i in idxs:
                stm.setdefault(an.B.dig[i], []).append(i)
            if len(stm) < 2:
                continue
            hy = {}
            for s, group in stm.items():
                d = D[group[0]]
                hy[s] = sorted(an.B.expr(x, d["unit"]) for x in d.get("hyps", []))
            nested = []
            keys = sorted(stm)
            for x in keys:
                for y in keys:
                    if x != y and len(hy[x]) < len(hy[y]) and multisubset(hy[x], hy[y]):
                        nested.append((x, y))
            if not nested:
                continue
            involved = sorted({s for pair in nested for s in pair})
            members = [i for s in involved for i in stm[s]]
            level = {s: len(hy[s]) for s in involved}
            ev = {"kind": "one conclusion under nested hypothesis sets (variables of hypotheses are compared one "
                          "hypothesis at a time, so this is a lead, not a proof of implication)",
                  "statements": len(involved), "pairs": len(nested)}
            out.append(an.family(("G", "special_case"), h("SPEC", cdig, *involved), members, ev,
                                 {i: {"hypotheses": level[an.B.dig[i]]} for i in members},
                                 what="statement", rank="lead"))
        return out


def nested(va, vb):
    """Two sides speak of the same variables: one's among the other's, and not a function against a bare
    constant (`f x = true` equates nothing)."""
    if bool(va) != bool(vb):
        return False
    return set(va) <= set(vb) or set(vb) <= set(va)


def multisubset(a, b):
    b = list(b)
    for x in a:
        if x in b:
            b.remove(x)
        else:
            return False
    return True


def find(an):
    f = Finder(an)
    f.scan()
    return f.families() + f.leads()

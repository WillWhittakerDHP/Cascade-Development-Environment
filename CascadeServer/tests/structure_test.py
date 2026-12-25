#!/usr/bin/env python3
"""Tests for gateway/cascade_gateway/structure.py and sweep.py (CASCADE-STRUCT-1 / CASCADE-SWEEP-1) on hand-built
CASCADE-STREE-1 trees. Run: python3 CascadeServer/tests/structure_test.py"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gateway"))
from cascade_gateway import structure as ST  # noqa: E402
from cascade_gateway import sweep as SW  # noqa: E402

fails = 0


def check(cond, label):
    global fails
    print(("PASS " if cond else "FAIL ") + label)
    fails += 0 if cond else 1


def app(*xs):
    return ["@", *xs]


def A(dom, body, bi="d"):
    return ["A", bi, dom, body]


# ∀ (a b : ℕ), a + b = b + a          (G: commutativity)
G = A("Nat", A("Nat", app("Eq", "Nat", app("HAdd.hAdd", "Nat", "Nat", "Nat", ["*"], 1, 0),
                                       app("HAdd.hAdd", "Nat", "Nat", "Nat", ["*"], 0, 1))))
# ∀ (n : ℕ), n + 2 = 2 + n            (S: an instance)
two = app("OfNat.ofNat", "Nat", ["n", "2"], ["*"])
S = A("Nat", app("Eq", "Nat", app("HAdd.hAdd", "Nat", "Nat", "Nat", ["*"], 0, two),
                 app("HAdd.hAdd", "Nat", "Nat", "Nat", ["*"], two, 0)))
# ∀ (n : ℕ), 0 < n → n + 2 = 2 + n    (S2: an instance with an extra hypothesis)
lt = app("LT.lt", "Nat", ["*"], app("OfNat.ofNat", "Nat", ["n", "0"], ["*"]), 0)
S2 = A("Nat", A(lt, app("Eq", "Nat", app("HAdd.hAdd", "Nat", "Nat", "Nat", ["*"], 1, two),
                        app("HAdd.hAdd", "Nat", "Nat", "Nat", ["*"], two, 1))))
# ∀ (x y : ℕ), x + y = y + x  — G with binders renamed only (same tree)
G2 = G
# ∀ (a b : ℕ), b + a = a + b  — G with binder order swapped
Gs = A("Nat", A("Nat", app("Eq", "Nat", app("HAdd.hAdd", "Nat", "Nat", "Nat", ["*"], 0, 1),
                                        app("HAdd.hAdd", "Nat", "Nat", "Nat", ["*"], 1, 0))))
# ∀ (a b : ℕ), a * b = b * a          (unrelated head constant inside)
M = A("Nat", A("Nat", app("Eq", "Nat", app("HMul.hMul", "Nat", "Nat", "Nat", ["*"], 1, 0),
                                       app("HMul.hMul", "Nat", "Nat", "Nat", ["*"], 0, 1))))

g, s, s2, gs, m = (ST.Stmt(n, t) for n, t in (("G", G), ("S", S), ("S2", S2), ("Gs", Gs), ("M", M)))
check(ST.instance_of(g, s) is not None, "S is an instance of G")
check(ST.instance_of(s, g) is None, "G is not an instance of S")
r = ST.instance_of(g, s2)
check(r is not None and r["extra"] == [1], "S2 is an instance of G with one extra binder (the hypothesis)")
check(ST.instance_of(g, m) is None, "commutativity of + does not match commutativity of *")
check(ST.instance_of(g, gs) is not None and ST.instance_of(gs, g) is not None, "binder-swapped G is equivalent")
check(ST.Stmt("G2", G2).key == g.key, "same tree → same statement key")
check(gs.key != g.key, "binder order changes the key (equivalence is found by matching, not keys)")

# nonlinear pattern: ?x + ?x does not match n + 2
pat = app("HAdd.hAdd", "Nat", "Nat", "Nat", ["*"], ["x", 0], ["x", 0])
check(not ST.match(ST.freeze(pat), s.concl[3], {}, {0}), "non-linear pattern respects repeated variables")
pat2 = app("HAdd.hAdd", "Nat", "Nat", "Nat", ["*"], ["x", 0], ["x", 1])
check(ST.match(ST.freeze(pat2), s.concl[3], {}, {0, 1}), "linear pattern matches n + 2")

ix = ST.StructIndex([("G", G, {}), ("S", S, {}), ("S2", S2, {}), ("M", M, {})])
names = [n for n, _ in ix.specializations(g)]
check(names == ["S", "S2"], f"specializations of G: {names}")
check([n for n, _ in ix.generalizations(s)] == ["G"], "generalizations of S")
hits = ix.pattern(["@", "HMul.hMul", "Nat", "Nat", "Nat", ["*"], ["x", 0], ["x", 1]], 2)
check(hits == [("M", "subterm")], f"pattern ?a * ?b found only in M: {hits}")

# hypothesis matching: a hypothesis of G must be among S's hypotheses
H = A("Nat", A(app("LT.lt", "Nat", ["*"], app("OfNat.ofNat", "Nat", ["n", "0"], ["*"]), 0),
               app("Eq", "Nat", app("HAdd.hAdd", "Nat", "Nat", "Nat", ["*"], 1, two),
                   app("HAdd.hAdd", "Nat", "Nat", "Nat", ["*"], two, 1))))
h = ST.Stmt("H", H)
check(ST.instance_of(h, s) is None, "a hypothesis of the general statement missing from the specific one blocks the match")
check(ST.instance_of(h, s2) is not None, "...and is found when the specific statement has it")

# inner binders stay bound: ∀ n, (∀ k, k = n) is not matched by ?x = ?y with ?x := k (k is bound inside)
inner = A("Nat", A("Nat", app("Eq", "Nat", 0, 1)))
st_in = ST.Stmt("I", ["A", "d", "Nat", ["@", "Not", A("Nat", app("Eq", "Nat", 0, 1))]])
check(not any(ST.match(ST.freeze(app("Eq", "Nat", ["x", 0], ["x", 1])), u, {}, {0, 1})
              for u in ST.subterms(st_in.concl)), "a pattern variable never captures an inner bound variable")

# ...but a written pattern searched anywhere reaches inside binders, as Loogle does: ?x = ?y finds k = n
ix_in = ST.StructIndex([("I", st_in.tree if hasattr(st_in, "tree") else ["A", "d", "Nat", ["@", "Not",
                        A("Nat", app("Eq", "Nat", 0, 1))]], {})])
check([w for _, w in ix_in.pattern(app("Eq", "Nat", ["x", 0], ["x", 1]), 2)] == ["subterm"],
      "pattern search matches a subterm under an inner binder (k = n inside ∀ k)")
check(ST.instance_of(ST.Stmt("E", A("Nat", A("Nat", app("Eq", "Nat", 1, 0)))), st_in) is None,
      "related (instance_of) is unchanged: no instance through an inner binder")
# a pattern variable in head position stands for the function part: ?P ?x against R c d binds ?P := R c, ?x := d
sub = {}
check(ST.match(("@~", ("x", 0), ("x", 1)), ("@", "R", "c", "d"), sub, {0, 1}) and sub == {0: ("@", "R", "c"), 1: "d"},
      "?P ?x matches R c d with ?P := R c (before: ?P := R, then d against ?x only)")
sub = {}
check(ST.match(("@~", "R", ("x", 1)), ("@", "R", "c", "d"), sub, {1}) and sub == {1: "d"},
      "a constant head still skips the leading (implicit) arguments")

# written patterns
res = lambda n: {"mul": "HMul.hMul"}.get(n, n)
pt, nv = ST.parse_pattern("?a + ?b = ?b + ?a", res)
ix2 = ST.StructIndex([("G", G, {}), ("S", S, {}), ("M", M, {}), ("H", H, {})])
check([n for n, _ in ix2.pattern(pt, nv)] == ["G", "H", "S"], "written pattern ?a + ?b = ?b + ?a finds G and its instances, not M")
pt, nv = ST.parse_pattern("?n + 2 = 2 + ?n", res)
check([n for n, _ in ix2.pattern(pt, nv)] == ["H", "S"], "numerals and nonlinear variables: n + 2 = 2 + n")
pt, nv = ST.parse_pattern("0 < ?n → ?n + 2 = _", res)
check([n for n, _ in ix2.pattern(pt, nv)] == ["H"], "premise patterns must match a hypothesis")
pt, nv = ST.parse_pattern("?a * ?b", res)
check([(n, w) for n, w in ix2.pattern(pt, nv)] == [("M", "subterm")], "a subterm pattern reports where it matched")
try:
    ST.parse_pattern("(?a + ", res)
    check(False, "unbalanced pattern rejected")
except ValueError:
    check(True, "unbalanced pattern rejected")

# sweep over a tiny corpus
def rec(name, tree, kind="theorem", module="Cascade.A", refs=()):
    return {"name": name, "kind": kind, "module": module, "type": name, "stree": tree, "unused": [],
            "value_refs": list(refs), "corpus": "adopted:test"}


decls = [rec("Cascade.comm", G), rec("Cascade.inst", S, module="Cascade.B"),
         rec("Cascade.inst_cited", S2, module="Cascade.C", refs=["Cascade.comm"]),
         rec("Cascade.dup", G, module="Organization.X"), rec("Cascade.mul", M)]
# binders 0 and 1 are unused; only binder 1 is a proposition. `_h` is marked unused by its author, `inst` is an instance
decls[4].update(unused=[[0, "n", "d"], [1, "h", "d"]], props="01")
decls += [rec("Cascade.marked", M, module="Cascade.D") | {"unused": [[1, "_h", "d"]], "props": "01"},
          rec("Cascade.inst_unused", M, module="Cascade.E") | {"unused": [[1, "inst", "c"]], "props": "01"},
          rec("Cascade.written_eq_1", M, module="Cascade.F") | {"written": False}]
big = [f"c{i}" for i in range(6)]
decls += [rec("Cascade.small1", "T", "def", "Cascade.G", big) | {"stree": ["@", *big, "x", "y"], "body": 12},
          rec("Cascade.small2", "T", "def", "Cascade.H", big) | {"stree": ["@", *big, "x", "z"], "body": 12}]
asked = [{"id": "Cascade.asked", "title": "a + b = b + a", "tree": G, "known": ["Cascade.comm", "Cascade.dup"]}]
decls.append(rec("Cascade.no_comm", M, module="Cascade.L") | {"denies": G})
decls.append(rec("Cascade.with_hyp", H, module="Cascade.K") | {"props": "01"})
res = SW.run(decls, {"Cascade", "Organization"}, log=lambda m: None, questions=asked)
kinds = sorted((c["kind"], tuple(m["name"] for m in c["members"])) for c in res["candidates"])
check(("duplicate", ("Cascade.comm", "Cascade.dup")) in kinds, "sweep: duplicate statements found")
check(any(k == "generalization" and "Cascade.inst" in ms for k, ms in kinds), "sweep: generalization found")
check(not any(k == "generalization" and "Cascade.inst_cited" in ms and "Cascade.comm" in ms for k, ms in kinds),
      "sweep: a specialization whose proof already cites the general result is not reported")
unused = [c for c in res["candidates"] if c["kind"] == "unused_assumption"]
check([(c["members"][0]["name"], c["detail"]["binders"]) for c in unused] == [("Cascade.mul", [[1, "h", "d"]])],
      "sweep: an unused hypothesis is reported; a variable, an instance and a binder marked `_` are not")
check(not any("Cascade.written_eq_1" in ms for _, ms in kinds), "sweep: a declaration nobody wrote is left out")
check(not any(k == "repeated_construction" for k, _ in kinds), "sweep: a small repeated body is not a construction")
hit = {c["members"][0]["name"] for c in res["candidates"] if c["kind"] == "answers_question"}
check("Cascade.inst" in hit and not hit & {"Cascade.comm", "Cascade.dup", "Cascade.mul"},
      "sweep: instances of an open statement are leads on it; what is known to bear on it is not repeated")
lim = [[m["name"] for m in c["members"]] for c in res["candidates"] if c["kind"] == "limit_on_hypothesis"]
check(lim == [["Cascade.no_comm", "Cascade.with_hyp"]], f"sweep: a limit is matched to a theorem's extra hypothesis {lim}")
fp1 = {c["fingerprint"] for c in res["candidates"]}
fp2 = {c["fingerprint"] for c in SW.run(list(reversed(decls)), {"Cascade", "Organization"}, log=lambda m: None, questions=asked)["candidates"]}
check(fp1 == fp2, "fingerprints do not depend on input order")
print("fails:", fails)
sys.exit(1 if fails else 0)

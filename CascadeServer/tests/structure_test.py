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
decls[4]["unused"] = [[1, "h", "d"]]
res = SW.run(decls, {"Cascade", "Organization"}, log=lambda m: None)
kinds = sorted((c["kind"], tuple(m["name"] for m in c["members"])) for c in res["candidates"])
check(("duplicate", ("Cascade.comm", "Cascade.dup")) in kinds, "sweep: duplicate statements found")
check(any(k == "generalization" and "Cascade.inst" in ms for k, ms in kinds), "sweep: generalization found")
check(not any(k == "generalization" and "Cascade.inst_cited" in ms and "Cascade.comm" in ms for k, ms in kinds),
      "sweep: a specialization whose proof already cites the general result is not reported")
check(("unused_assumption", ("Cascade.mul",)) in kinds, "sweep: unused assumption reported")
fp1 = {c["fingerprint"] for c in res["candidates"]}
fp2 = {c["fingerprint"] for c in SW.run(list(reversed(decls)), {"Cascade", "Organization"}, log=lambda m: None)["candidates"]}
check(fp1 == fp2, "fingerprints do not depend on input order")
print("fails:", fails)
sys.exit(1 if fails else 0)

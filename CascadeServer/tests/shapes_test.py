"""CE-16 Tier 1: statement shapes and search_theorems(match="shape"). Runs without a server."""
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gateway"))
from cascade_gateway import inspect as I, shapes as S  # noqa: E402

fails = 0


def check(cond, label):
    global fails
    print(("PASS " if cond else "FAIL ") + label)
    fails += 0 if cond else 1


sh = lambda t: S.shape(t)[0]
# names abstracted, consistently; structure kept
a = "∀ {β : Type} {φ φ_1 : Form.PF β}, φ.not = φ_1.not → φ = φ_1"
b = "∀ {γ : Type} {x y : Other.Q γ}, x.neg = y.neg → x = y"
check(sh(a) == sh(b), "renaming bound variables, constants and fields keeps the shape")
check(sh(a) != sh("∀ {γ : Type} {x y : Other.Q γ}, x.neg = y.neg → y = x"), "argument order is kept")
check(sh("∀ (n : ℕ), f n = f n") != sh("∀ (n : ℕ), f n = g n"), "repeated occurrences are kept (f f vs f g)")
check(sh("∀ (n : ℕ), P n ∧ Q n") != sh("∀ (n : ℕ), P n ∨ Q n"), "connectives are kept")
check(sh("∀ (n : ℕ), n + 0 = n") != sh("∀ (n : ℕ), n + 1 = n"), "numerals are kept")
check(sh("∀ {α : Type u_1} (s : Set α), {x | x ∈ s} = s") == sh("∀ {β : Type v} (t : Finset β), {y | y ∈ t} = t"),
      "universes and set-builder binders abstracted")
check(sh("∃ a ∈ G.leaves, P a") == sh("∃ b ∈ H.roots, Q b"), "bounded ∃ binder")
check("C3 V1 . C4" in sh("∀ (I : Inp), (F I (T I.org).val).work ≤ 3"),
      "projection on a bound name splits into variable and field")
check(S.is_generated({"name": "X.Y.injEq"}) and S.is_generated({"name": "X.sizeOf_spec"}) and
      S.is_generated({"name": "X.f", "aux": True}) and not S.is_generated({"name": "X.inj_lemma"}),
      "generated lemmas excluded by name and by the index's aux flag")
check(S.is_generated({"name": "T.F.brecOn.go"}) and S.is_generated({"name": "T.F.brecOn.eq"}) and
      S.is_generated({"name": "T.R.answered.elim"}, {"T.R.answered"}) and
      not S.is_generated({"name": "T.R.elim"}, {"T.R.answered"}), "brecOn helpers and per-constructor elim excluded")

# search over a small index
long = lambda c, v: (f"∀ ({v} : {c}.T) ({v}2 : {c}.T), {c}.f {v} {v}2 = {c}.f {v}2 {v} ∧ {c}.g {v} = {c}.g {v} ∧ "
                     f"{c}.h {v} ≤ {c}.h {v}2")
decls = {
    "A.comm": {"name": "A.comm", "kind": "theorem", "module": "A", "type": long("A", "x"), "typeHash": "1"},
    "B.comm": {"name": "B.comm", "kind": "theorem", "module": "B", "type": long("B", "y"), "typeHash": "2"},
    "B.dup": {"name": "B.dup", "kind": "theorem", "module": "B", "type": long("A", "x"), "typeHash": "1"},
    "C.other": {"name": "C.other", "kind": "theorem", "module": "C", "type": "∀ (n : ℕ), n = n", "typeHash": "3"},
    "A.comm.injEq": {"name": "A.comm.injEq", "kind": "theorem", "module": "A", "type": long("Z", "z"), "typeHash": "4"},
}
idx = object.__new__(I.RefIndex)
idx.decls, idx._shapes = decls, None
I.ref_index = lambda ident: (idx, {"state": "served", "build_id": "b"})
r = I.search_shapes("A.comm", "b", {"build_id": "b", "release": "9"}, 20)
names = {x["name"]: x for x in r["results"]}
check(set(names) == {"B.comm", "B.dup"} and names["B.dup"]["same_type"] and not names["B.comm"]["same_type"],
      "declaration query: mates found, exact duplicate marked, generated lemma excluded")
check(r["group"]["qualifies"] and r["group"]["modules"] == 2 and r["tokens"] >= 20, "Tier 1 group filters evaluated")
check("establishes no equivalence" in r["note"] and r["comparison"].startswith("text-level"), "labels and limits stated")
r2 = I.search_shapes(long("Q", "w"), "b", {"build_id": "b", "release": "9"}, 20)
check(r2["query_kind"] == "statement" and r2["count"] == 3, "statement query with arbitrary names")
r3 = I.search_shapes("C.other", "b", {"build_id": "b", "release": "9"}, 20)
check(r3["count"] == 0 and not r3["group"]["qualifies"], "no mates: empty, not qualifying")
# the dossier block: cited declaration with qualifying mates; mates the card already cites are not offered
I.resolve_build = lambda build=None, release=None: ("b", {"build_id": "b", "release": "9"})
lb = I.shape_leads({"card1": ["A.comm", "Exp.notIndexed"], "card2": ["C.other"]})
check(len(lb["leads"]) == 1 and lb["leads"][0]["cited"] == "A.comm" and
      {x["name"] for x in lb["leads"][0]["read_with"]} == {"B.comm", "B.dup"}, "dossier lead for a qualifying group")
check(lb["not_indexed"] == ["Exp.notIndexed"] and "establishes no equivalence" in lb["note"],
      "unindexed citations labelled, limits stated")
lb2 = I.shape_leads({"card1": ["A.comm", "B.comm", "B.dup"]})
check(lb2["leads"] == [], "no lead when the card already cites every mate")
I.ref_index = lambda ident: (None, {"state": "unavailable", "why": "x"})
check(I.shape_leads({"c": ["A.comm"]})["state"] == "unavailable", "no index: says so, never raises")
check(I.SHAPE_LEADS is (os.environ.get("CASCADE_SHAPE_LEADS", "1") != "0"), "automatic leads on by default; CASCADE_SHAPE_LEADS=0 turns them off")
print(f"{'==' } {fails} failure(s)")
sys.exit(1 if fails else 0)

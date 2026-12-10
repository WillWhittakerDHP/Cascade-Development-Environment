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
    # a deliberate hash collision: same shape and the same typeHash as A.comm, but a different statement
    "D.clash": {"name": "D.clash", "kind": "theorem", "module": "D", "type": long("D", "x"), "typeHash": "1"},
    "A.comm.injEq": {"name": "A.comm.injEq", "kind": "theorem", "module": "A", "type": long("Z", "z"), "typeHash": "4"},
}
idx = object.__new__(I.RefIndex)
idx.decls, idx._shapes = decls, None
I.ref_index = lambda ident: (idx, {"state": "served", "build_id": "b"})
r = I.search_shapes("A.comm", "b", {"build_id": "b", "release": "9"}, 20)
names = {x["name"]: x for x in r["results"]}
check(set(names) == {"B.comm", "B.dup", "D.clash"} and names["B.dup"]["same_type"] and not names["B.comm"]["same_type"],
      "declaration query: mates found, hash agreement marked, generated lemma excluded")
# CE-19: same_type is hash agreement, and the output must not certify identity
check(names["D.clash"]["same_type"] and names["D.clash"]["statement"] != decls["A.comm"]["type"],
      "fixture: a shared hash with a distinct statement is still marked same_type (the field is unchanged)")
check("exact duplicate" not in r["note"] and "hash" in r["note"] and "not a check that the statements are identical" in r["note"]
      and "not the body" in r["note"], "note: same_type described as hash agreement, definitions as signatures")
check("compare_unfolded" in r.get("next", "") and "Optional" in r["next"], "nonempty result: one optional compare_unfolded pointer")
check("establishes no equivalence" in r["note"] and "experimental" in r["note"], "nonempty result keeps limits and coverage")
check(r["group"]["qualifies"] and r["group"]["modules"] == 3 and r["tokens"] >= 20, "Tier 1 group filters evaluated")
check("establishes no equivalence" in r["note"] and r["comparison"].startswith("text-level"), "labels and limits stated")
r2 = I.search_shapes(long("Q", "w"), "b", {"build_id": "b", "release": "9"}, 20)
check(r2["query_kind"] == "statement" and r2["count"] == 4, "statement query with arbitrary names")
check(all("same_type" not in x for x in r2["results"]), "statement query: no same_type (nothing to hash against)")
r3 = I.search_shapes("C.other", "b", {"build_id": "b", "release": "9"}, 20)
check(r3["count"] == 0 and not r3["group"]["qualifies"], "no mates: empty, not qualifying")
check("next" not in r3 and "An empty result says only" in r3["note"], "empty result: explanation kept, no next-comparison hint")
# the dossier block: cited declaration with qualifying mates; mates the card already cites are not offered
I.resolve_build = lambda build=None, release=None: ("b", {"build_id": "b", "release": "9"})
lb = I.shape_leads({"card1": ["A.comm", "Exp.notIndexed"], "card2": ["C.other"]})
check(len(lb["leads"]) == 1 and lb["leads"][0]["cited"] == "A.comm" and
      {x["name"] for x in lb["leads"][0]["read_with"]} == {"B.comm", "B.dup", "D.clash"}, "dossier lead for a qualifying group")
check(lb["not_indexed"] == ["Exp.notIndexed"] and "establishes no equivalence" in lb["note"],
      "unindexed citations labelled, limits stated")
check("compare_unfolded" in lb.get("next", "") and "not that the statements are identical" in lb["note"],
      "dossier leads: optional compare_unfolded pointer; same_type described as hash agreement")
lb2 = I.shape_leads({"card1": ["A.comm", "B.comm", "B.dup", "D.clash"]})
check(lb2["leads"] == [] and "next" not in lb2, "no lead (and no pointer) when the card already cites every mate")
I.ref_index = lambda ident: (None, {"state": "unavailable", "why": "x"})
lb3 = I.shape_leads({"c": ["A.comm"]})
check(lb3["state"] == "unavailable" and "next" not in lb3, "no index: says so, never raises, no pointer")
check(I.SHAPE_LEADS is (os.environ.get("CASCADE_SHAPE_LEADS", "1") != "0"), "automatic leads on by default; CASCADE_SHAPE_LEADS=0 turns them off")
print(f"{'==' } {fails} failure(s)")
sys.exit(1 if fails else 0)

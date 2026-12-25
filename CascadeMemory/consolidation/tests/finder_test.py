#!/usr/bin/env python3
"""The finder on a synthetic population: every class it reports is exercised, and the near-misses are
not reported.  Tiny Lean files (core Lean only) are compiled in a temporary directory, read with the real dump
tool, and analysed with the real families code.

    python3 CascadeMemory/consolidation/tests/finder_test.py
"""
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import families  # noqa: E402
import finder  # noqa: E402

FILES = {
    # the "adopted" original
    "F/Base.lean": """
namespace F
def double (n : Nat) : Nat := n + n
end F
""",
    # a research file with a copy of the adopted definition, and material of its own
    "T/A.lean": """
namespace A
def double (n : Nat) : Nat := n + n
def IsEven (n : Nat) : Prop := ∃ k, n = k + k
structure Pt where
  x : Nat
  y : Nat
theorem double_even (n : Nat) : IsEven (double n) := ⟨n, rfl⟩
inductive Color where
  | red | green
theorem unproved (n : Nat) : double n = n := sorry
theorem rests_on_it (n : Nat) : double n = n := unproved n
end A
""",
    # the same file under another namespace: copies
    "T/B.lean": """
namespace B
def double (n : Nat) : Nat := n + n
def IsEven (n : Nat) : Prop := ∃ k, n = k + k
structure Pt where
  x : Nat
  y : Nat
theorem double_even (n : Nat) : IsEven (double n) := ⟨n, rfl⟩
inductive Side where
  | left | right
theorem unproved (n : Nat) : double n = n := sorry
theorem rests_on_it (n : Nat) : double n = n := unproved n
end B
""",
    # built on the copies: copies of copies
    "T/A2.lean": """
import T.A
namespace A2
def quad (n : Nat) : Nat := A.double (A.double n)
theorem quad_even (n : Nat) : A.IsEven (quad n) := ⟨A.double n, rfl⟩
end A2
""",
    "T/B2.lean": """
import T.B
namespace B2
def quad (n : Nat) : Nat := B.double (B.double n)
theorem quad_even (n : Nat) : B.IsEven (quad n) := ⟨B.double n, rfl⟩
end B2
""",
    # near misses: the same type with another body; the same statement shape over another definition
    "T/N.lean": """
namespace N
def double (n : Nat) : Nat := 2 * n
def IsEven (n : Nat) : Prop := ∃ k, n = 2 * k
theorem double_even (n : Nat) : IsEven (double n) := ⟨n, rfl⟩
end N
""",
    # explicit equivalences
    "T/E.lean": """
import T.A
namespace E
def P (n : Nat) : Prop := n = 0
def Q (n : Nat) : Prop := 0 = n
def R (n : Nat) : Prop := n + 0 = 0
def S (n : Nat) : Prop := n = 1
def T (n : Nat) : Prop := 1 = n
def W (n : Nat) : Prop := A.IsEven n ∧ True
def U (n : Nat) : Prop := n = 2
def V (n : Nat) : Prop := 2 = n
def f (n : Nat) : Nat := n + 1
def g (n : Nat) : Nat := Nat.succ n
def D (n : Nat) : Nat := A.double n
def pick {α : Type} (a _b : α) : α := a
def pick' {α : Type 1} (a _b : α) : α := a

theorem p_iff_q (n : Nat) : P n ↔ Q n := Iff.intro (fun (h : n = 0) => h.symm) (fun (h : 0 = n) => h.symm)
theorem p_iff_r_of (n : Nat) (hn : n ≤ 5) : P n ↔ R n := Iff.intro (fun (h : n = 0) => h) (fun (h : n + 0 = 0) => h)
theorem s_of_t (n : Nat) (h : T n) : S n := Eq.symm h
theorem t_of_s (n : Nat) (h : S n) : T n := Eq.symm h
theorem w_iff (n : Nat) : W n ↔ ∃ k, n = k + k := Iff.intro (fun h => h.1) (fun h => ⟨h, trivial⟩)
theorem u_and_v (n : Nat) : (U n → V n) ∧ (V n → U n) := ⟨fun (h : n = 2) => h.symm, fun (h : 2 = n) => h.symm⟩
theorem f_eq_g : f = g := rfl
theorem f_zero : f 0 = 1 := rfl

-- leads
theorem p_to_q (n : Nat) : P n → Q n := fun (h : n = 0) => h.symm
theorem q_iff_p (n : Nat) : Q n ↔ P n := Iff.intro (fun (h : 0 = n) => h.symm) (fun (h : n = 0) => h.symm)
theorem p_iff_q' {n : Nat} : P n ↔ Q n := p_iff_q n
theorem two (a b : Nat) (h : P a) (k : Q b) : a = b := Eq.trans (h : a = 0) (k : 0 = b)
theorem two' (b a : Nat) (k : Q b) (h : P a) : a = b := Eq.trans (h : a = 0) (k : 0 = b)
theorem big (n : Nat) (h : P n) : Q n ∧ (Q n ∧ (Q n ∧ Q n)) :=
  have q : Q n := Eq.symm (h : n = 0); ⟨q, q, q, q⟩
theorem big_of (n : Nat) (h : P n) (_h2 : R n) : Q n ∧ (Q n ∧ (Q n ∧ Q n)) := big n h

structure Pt2 where
  both : Nat × Nat
structure TEquiv (α β : Type) where
  toFun : α → β
  invFun : β → α
def ptEquiv : TEquiv A.Pt Pt2 := ⟨fun p => ⟨(p.x, p.y)⟩, fun q => ⟨q.both.1, q.both.2⟩⟩
end E
""",
    # the same things with an abbreviation and with it written out (`same_after_unfolding`)
    "T/W.lean": """
namespace W
abbrev Reading := Nat → Bool
abbrev holds (r : Reading) (n : Nat) : Prop := r n = true
def allOn (r : Reading) : Prop := ∀ n, holds r n
def onAll (r : Nat → Bool) : Prop := ∀ n, r n = true
theorem allOn_zero (r : Reading) (h : allOn r) : r 0 = true := h 0
theorem onAll_zero (r : Nat → Bool) (h : onAll r) : r 0 = true := h 0
structure Kept where
  reading : Reading
structure Held where
  reading : Nat → Bool

-- near misses: another body, and a definition that is not reducible
def allOff (r : Reading) : Prop := ∀ n, r n = false
def Record := Nat → Bool
def allKept (r : Record) : Prop := ∀ n, r n = true
-- not written out: a class instance, and a structure written out
class Dial (α : Type) where
  at0 : α
@[reducible] def dial : Dial Nat := ⟨3⟩
def turned : Dial Nat := dial
def turned' : Dial Nat := ⟨3⟩
-- joined already by a proved equivalence
def someOn (r : Reading) : Prop := ∃ n, r n = true
def onSome (r : Nat → Bool) : Prop := ∃ n, r n = true
theorem someOn_iff (r : Reading) : someOn r ↔ onSome r := Iff.rfl
end W
""",
}


class FinderTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory(prefix="finder-test-")
        root = pathlib.Path(cls.tmp.name)
        src, out, cls.dump = root / "src", root / "olean", root / "dump"
        env, paths, foundation, project = finder.lean_setup()
        exe, key = finder.build_tool(env, foundation)
        env["LEAN_PATH"] = os.pathsep.join([str(out), paths[-1]])           # core Lean only
        units = []
        for rel in ["F/Base.lean", "T/A.lean", "T/B.lean", "T/N.lean", "T/A2.lean", "T/B2.lean", "T/E.lean", "T/W.lean"]:
            (src / rel).parent.mkdir(parents=True, exist_ok=True)
            (src / rel).write_text(FILES[rel].lstrip("\n"), encoding="utf-8")
            olean = out / (rel[:-5] + ".olean")
            olean.parent.mkdir(parents=True, exist_ok=True)
            p = subprocess.run(["lean", f"--root={src}", "-o", str(olean), str(src / rel)], env=env,
                               capture_output=True, text=True)
            if p.returncode or ": error" in p.stdout:
                raise AssertionError(f"{rel} does not elaborate:\n{p.stdout}{p.stderr}")
            tier = "foundation" if rel.startswith("F/") else "research"
            units.append({"id": f"{tier}:{rel[:-5]}", "tier": tier, "modpath": rel[:-5], "module": rel[:-5].replace("/", "."),
                          "olean": str(olean), "file": rel, "state": "ok"})
        cls.units = units
        cls.args = (env, exe, key, {"lean": foundation["lean"], "foundation": "test",
                                   "foundation_kind": "server-ordinary"})
        finder.read_units(units, *cls.args, dump=cls.dump, jobs=2, say=lambda m: None)
        cls.an, cls.fams, cls.clusters = families.build(cls.dump)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def named(self, cls, *names):
        """The families of class `cls` whose members include all of `names`."""
        return [f for f in self.fams if f["class"] == cls and set(names) <= {m["name"] for m in f["members"]}]

    def one(self, cls, *names):
        got = self.named(cls, *names)
        self.assertEqual(len(got), 1, f"{cls} {names}: {[f['id'] for f in got]}")
        return got[0]

    def test_definitional_copy_and_adopted_original(self):
        f = self.one("definitional_copy", "A.double", "B.double", "F.double")
        self.assertEqual({m["name"] for m in f["members"]}, {"A.double", "B.double", "F.double"})
        self.assertTrue(f["experimental_copy_of_adopted"])
        self.assertEqual(f["survivor"]["name"], "F.double")
        self.assertEqual(f["survivor"]["rule"], "adopted foundation member")
        self.assertNotIn("F/Base.lean", f["touch_files"])              # the survivor's file is not touched
        self.assertIn("T/A2.lean", f["touch_files"])                   # a caller of a member that goes
        a = next(m for m in f["members"] if m["name"] == "A.double")
        self.assertIn("A2.quad", a["callers"]["T/A2.lean"])
        self.assertEqual(a["lines"], [2, 2])

    def test_near_miss_same_type_other_body(self):
        self.assertEqual(self.named("definitional_copy", "N.double"), [])
        self.assertEqual(self.named("definitional_copy", "N.IsEven"), [])
        self.assertEqual(self.named("duplicate_statement", "N.double_even"), [])   # a statement over other definitions

    def test_copy_of_a_copy(self):
        f = self.one("definitional_copy", "A2.quad", "B2.quad")
        self.assertEqual(f["member_count"], 2)
        self.assertEqual(f["survivor"]["rule"], "earliest file by path")

    def test_structure_copy(self):
        f = self.one("definitional_copy", "A.Pt", "B.Pt")
        self.assertEqual(f["what"], "structure")
        self.assertEqual(self.named("definitional_copy", "A.Pt.x"), [])          # fields follow their structure

    def test_duplicate_statement_over_copies(self):
        f = self.one("duplicate_statement", "A.double_even", "B.double_even")
        self.assertEqual(f["evidence"]["proofs"], "coincide")
        f = self.one("duplicate_statement", "A2.quad_even", "B2.quad_even")
        self.assertEqual(f["evidence"]["proofs"], "coincide")

    def test_sorry_is_carried_to_what_rests_on_it(self):
        f = self.one("duplicate_statement", "A.unproved", "B.unproved")
        self.assertEqual({m["name"]: m["sorry"] for m in f["members"]},
                         {"A.unproved": True, "B.unproved": True, "A.rests_on_it": True, "B.rests_on_it": True})
        f = self.one("duplicate_statement", "A.double_even", "B.double_even")
        self.assertFalse(any(m["sorry"] for m in f["members"]))

    def test_relabelled_type_is_a_lead_not_a_copy(self):
        self.assertEqual(self.named("definitional_copy", "A.Color", "B.Side"), [])
        f = self.one("relabelled_type", "A.Color", "B.Side")
        self.assertEqual(f["rank"], "lead")
        self.assertTrue(f["evidence"]["enumeration"])

    def test_iff_between_definitions(self):
        f = self.one("equivalence_proof", "E.P", "E.Q")
        self.assertEqual(f["scope"], "unconditional")
        self.assertIn("iff", f["forms"])
        self.assertEqual(f["what"], "predicate")
        self.assertIn("E.p_iff_q", {t["name"] for t in f["evidence"]["theorems"]})

    def test_conditional_iff(self):
        f = self.one("equivalence_proof", "E.P", "E.R")
        self.assertEqual(f["scope"], "conditional")
        t = f["evidence"]["theorems"][0]
        self.assertEqual([x["head"] for x in t["hypotheses"]], ["LE.le"])

    def test_converse_implications(self):
        f = self.one("equivalence_proof", "E.S", "E.T")
        self.assertEqual(f["forms"], ["converse_pair"])
        self.assertEqual(f["scope"], "unconditional")

    def test_mutual_implication_in_one_theorem(self):
        f = self.one("equivalence_proof", "E.U", "E.V")
        self.assertEqual(f["forms"], ["and_conv"])

    def test_unfolded_body(self):
        f = self.one("equivalence_proof", "E.W", "A.IsEven")
        self.assertEqual(f["forms"], ["unfolded_body"])
        self.assertIn("B.IsEven", {m["name"] for m in f["members"]})             # the copy is of the same class

    def test_extensional_equality_and_no_instantiation(self):
        f = self.one("equivalence_proof", "E.f", "E.g")
        self.assertEqual(f["forms"], ["eq"])
        self.assertFalse(f["evidence"]["theorems"][0]["pointwise"])
        for fam in self.fams:                                                    # `f 0 = 1` equates nothing
            for t in fam["evidence"].get("theorems", []):
                self.assertNotEqual(t["name"], "E.f_zero")

    def test_alias_definition(self):
        f = self.one("alias_definition", "E.D", "A.double")
        self.assertEqual(f["scope"], "unconditional")

    def test_equiv_value(self):
        f = self.one("equivalence_proof", "A.Pt", "E.Pt2")
        self.assertEqual(f["forms"], ["equiv_value"])

    def test_leads(self):
        self.assertEqual(self.one("half_of_iff", "E.p_iff_q", "E.p_to_q")["rank"], "lead")
        self.one("duplicate_statement_swapped", "E.p_iff_q", "E.q_iff_p")
        self.one("duplicate_statement_loose", "E.p_iff_q", "E.p_iff_q'")
        self.one("duplicate_statement_reordered", "E.two", "E.two'")
        self.assertEqual(self.one("definitional_copy_loose", "E.pick", "E.pick'")["rank"], "lead")
        self.assertEqual(self.named("definitional_copy", "E.pick", "E.pick'"), [])
        f = self.one("special_case", "E.big", "E.big_of")
        self.assertEqual({m["name"]: m["hypotheses"] for m in f["members"]}, {"E.big": 1, "E.big_of": 2})
        self.assertEqual(self.named("duplicate_statement", "E.two", "E.two'"), [])

    def test_same_after_unfolding(self):
        f = self.one("same_after_unfolding", "W.allOn", "W.onAll")
        self.assertEqual({m["name"] for m in f["members"]}, {"W.allOn", "W.onAll"})       # neither near miss
        self.assertEqual((f["rank"], f["cluster"] if "cluster" in f else None), ("lead", None))
        self.assertEqual(f["evidence"]["abbreviations"], ["W.Reading", "W.holds"])
        self.assertEqual({m["construction"] for m in f["members"]}, {0, 1})
        self.assertEqual(self.named("definitional_copy", "W.allOn", "W.onAll"), [])
        self.assertEqual(self.one("same_after_unfolding", "W.allOn_zero", "W.onAll_zero")["what"], "statement")
        self.one("same_after_unfolding", "W.Kept", "W.Held")
        # and nothing else in the population
        self.assertEqual({m["name"] for f in self.fams if f["class"] == "same_after_unfolding" for m in f["members"]},
                         {"W.allOn", "W.onAll", "W.allOn_zero", "W.onAll_zero", "W.Kept", "W.Held"})
        self.one("equivalence_proof", "W.someOn", "W.onSome")                             # why that pair is not listed

    def test_the_unfolded_digest_enters_no_other_digest_or_family(self):
        """Control: with every `unfolded` field taken out, or made wrong, all else is the same."""
        rest = [f for f in self.fams if f["class"] != "same_after_unfolding"]
        for change in (lambda d: d.pop("unfolded", None),
                       lambda d: d.update(unfolded={"by": [], "type": {"d": "x", "c": []}, "value": {"d": "x", "c": []}})):
            with tempfile.TemporaryDirectory() as t:
                there = pathlib.Path(t) / "dump"
                shutil.copytree(self.dump, there)
                marked = 0
                for p in there.rglob("*.jsonl"):
                    rows = [json.loads(line) for line in p.read_text().splitlines()]
                    marked += sum("unfolded" in r for r in rows)
                    for r in rows:
                        change(r)
                    p.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rows))
                self.assertGreater(marked, 0)
                an, fams, clusters = families.build(there)
            for v in ("B", "A", "U"):
                self.assertEqual(getattr(an, v).dig, getattr(self.an, v).dig, v)
            self.assertNotEqual(an.W.dig, self.an.W.dig)
            self.assertEqual([f for f in fams if f["class"] != "same_after_unfolding"], rest)
            self.assertEqual(clusters, self.clusters)

    def test_clusters_cover_every_family_that_is_work(self):
        work = {f["id"] for f in self.fams if f.get("rank") != "lead"}
        self.assertEqual({fid for c in self.clusters for fid in c["families"]}, work)
        for f in self.fams:
            self.assertEqual(f.get("cluster") is not None, f["id"] in work)

    def test_rerun_is_identical(self):
        again = pathlib.Path(self.tmp.name) / "dump2"
        finder.read_units([dict(u) for u in self.units], *self.args, dump=again, jobs=1, say=lambda m: None)
        for u in self.units:
            a = finder.dump_path(u, self.dump).read_bytes()
            b = finder.dump_path(u, again).read_bytes()
            self.assertEqual(a, b, u["id"])
        _, fams2, clusters2 = families.build(again)
        self.assertEqual(json.dumps([self.fams, self.clusters], sort_keys=True), json.dumps([fams2, clusters2], sort_keys=True))



class SearchDirsTest(unittest.TestCase):
    """The destination layout: the tree's build and the maintained build both hold `CascadeMemory/`, and Lean
    takes a root package from the first search entry holding its directory.  The view joins them (no Lean)."""

    def test_view_joins_both_builds_and_follows_them(self):
        import tree
        with tempfile.TemporaryDirectory() as t:
            t = pathlib.Path(t)
            out, maint, view = t / "build", t / "maintained-build", t / "view"
            for f in (out / "CascadeMemory/Form/A.olean", out / "CascadeMemory/Inherited/X.olean",
                      maint / "CascadeMemory/Inherited/X.olean", maint / "CascadeMemory/bridges/B.olean"):
                f.parent.mkdir(parents=True, exist_ok=True); f.write_text(str(f))
            saved = (finder.MAINTAINED_BUILD, finder.VIEW, tree.layout)
            class Lay:
                legacy, prefix = False, ["CascadeMemory"]
            finder.MAINTAINED_BUILD, finder.VIEW, tree.layout = maint, view, lambda root=None: Lay()
            try:
                self.assertEqual(finder.search_dirs(out), [view, out, maint])
                link = lambda r: (view / "CascadeMemory" / r).resolve()
                self.assertEqual(link("Form/A.olean"), (out / "CascadeMemory/Form/A.olean").resolve())
                self.assertEqual(link("bridges/B.olean"), (maint / "CascadeMemory/bridges/B.olean").resolve())
                self.assertEqual(link("Inherited/X.olean"), (out / "CascadeMemory/Inherited/X.olean").resolve())
                (maint / "CascadeMemory/bridges/B.olean").unlink()           # a removed output leaves the view
                (out / "CascadeMemory/Form/C.olean").write_text("c")          # a new one joins it
                finder.search_dirs(out)
                self.assertFalse((view / "CascadeMemory/bridges/B.olean").is_symlink())
                self.assertTrue((view / "CascadeMemory/Form/C.olean").is_symlink())
                Lay.legacy = True
                self.assertEqual(finder.search_dirs(out), [maint, out])
            finally:
                finder.MAINTAINED_BUILD, finder.VIEW, tree.layout = saved


if __name__ == "__main__":
    unittest.main(verbosity=1)

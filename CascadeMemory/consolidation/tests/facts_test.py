#!/usr/bin/env python3
"""Facts, version 2, on a synthetic population: who owns each declaration, the attributes that change a
consumer's proofs, axioms, computability, complete binders, and the rows of the constants outside the population.

Tiny Lean files are compiled in a temporary directory and read with the real dump tool.  Two namespaces each hold
a structure `Slot`, declarations somebody wrote under names that look generated (`Slot.inst`, `Slot.elim`,
`Slot.ofNat`, `Slot._scratch`), and what Lean really generates for the structure and for an inductive type.

    python3 CascadeMemory/consolidation/tests/facts_test.py            (needs the portable Lean of the tools)
"""
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import time
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import families  # noqa: E402
import finder  # noqa: E402


def namespace(ns):
    return f"""
namespace {ns}
structure Slot where
  open_ : Bool
  size : Nat
  deriving Repr, DecidableEq

inductive Mode where
  | closed
  | absent (n : Nat)

/-! written by hand, under names that look generated -/
def Slot.inst : Slot := ⟨true, 0⟩
def Slot.conn (s : Slot) : Bool := s.open_
def Slot.body (s : Slot) : Nat := s.size
theorem Slot.elim (s : Slot) : s.body = s.size := rfl
def Slot.ofNat (n : Nat) : Slot := ⟨false, n⟩
def Slot._scratch : Nat := 3
theorem Slot.mk.sizeOf_spec' (b : Bool) (n : Nat) : (Slot.mk b n).size = n := rfl

/-! generated on demand: a matcher, equation lemmas -/
def Mode.rank : Mode → Nat
  | .closed => 0
  | .absent n => n + 1
theorem Mode.rank_closed : Mode.closed.rank = 0 := by simp [Mode.rank]
theorem Slot.mk_inj (a b : Bool) (m n : Nat) (h : Slot.mk a m = Slot.mk b n) : m = n := (Slot.mk.injEq a m b n ▸ h).2
def twice (n : Nat) : Nat := go n + go n
where
  go (k : Nat) : Nat := k

/-! attributes -/
@[simp] theorem Slot.body_mk (b : Bool) (n : Nat) : (Slot.mk b n).body = n := rfl
class Marked (α : Type) where
  mark : α
instance (priority := 50) slotMarked : Marked Slot := ⟨Slot.inst⟩
instance : Marked Nat := ⟨0⟩
def markedDef : Marked Bool := ⟨false⟩
@[ext] theorem Slot.ext' {{s t : Slot}} (h₁ : s.open_ = t.open_) (h₂ : s.size = t.size) : s = t := by
  cases s; cases t; simp_all
@[reducible] def SlotAlias : Type := Slot
@[ext] structure Pair where
  a : Nat
  b : Nat
namespace Local
scoped instance boolMarked : Marked Bool := ⟨true⟩
@[scoped simp] theorem conn_inst : Slot.inst.conn = true := rfl
end Local

/-! axioms, computability, binders, privacy -/
theorem uses_choice (p : Prop) : p ∨ ¬p := Classical.em p
theorem no_axioms (n : Nat) : n = n := rfl
theorem rests_on_choice (p : Prop) : ¬p ∨ p := (uses_choice p).symm
noncomputable def chosen : Nat := Classical.choice ⟨0⟩
def computed : Nat := 4
theorem needs {{α : Type}} [Nonempty α] (x : α) : x = x := rfl
theorem needs_not {{α : Type}} (x : α) : x = x := rfl
private def hidden : Nat := 7
theorem hidden_eq : hidden = 7 := rfl
end {ns}
"""


SYNTAX = """
namespace {ns}
syntax "twice! " term : term
macro_rules | `(twice! $x) => `($x + $x)
def four : Nat := twice! 2
local notation "dbl" => Nat.succ
def six : Nat := dbl 5
end {ns}
"""


# a derived `Repr` prints its constructors' full names as strings; a tactic macro's quotation names its namespaces
REPR = """
namespace {ns}
inductive T | a | b deriving Repr
def step (n : Nat) : Nat := n + 1
syntax "stp " term : tactic
macro_rules | `(tactic| stp $x) => `(tactic| exact (step $x))
def seven : Nat := by stp 6
end {ns}
"""


FILES = {
    "Own/A.lean": namespace("A"),
    "Own/B.lean": namespace("B"),
    # the context stops at Mathlib and at Lean's own library
    "Own/M.lean": """
import Mathlib.Order.Basic
namespace M
theorem over_mathlib {α : Type} [Preorder α] (a b : α) (h : a ≤ b) : ¬ b < a := not_lt_of_ge h
def over_core (n : Nat) : Nat := Nat.succ n
end M
""",
    # attributes another module attaches: its own additions, never the declarations' attributes
    "Own/Adds.lean": """
import Own.A
attribute [simp] A.Slot.body A.Slot.conn
attribute [instance 30] A.markedDef
attribute [ext] A.Slot.ext'
""",
    # an attribute erased after it is given: Lean's erasure lasts to the end of the file and is not exported, so
    # `Own/ErasedUse.lean`, which imports it, still has all three (it compiles only if it does); `kept` is the control
    "Own/Erased.lean": """
namespace Er
def f (n : Nat) : Nat := n
def g (n : Nat) : Nat := n
def h (n : Nat) : Nat := n
@[simp] theorem erased (n : Nat) : f n = n := rfl
@[simp] theorem kept (n : Nat) : g n = n := rfl
theorem never (n : Nat) : h n = n := rfl
attribute [-simp] erased
example : f 3 = 3 := by fail_if_success simp
                        rfl
class K (α : Type) where
  k : α
instance erasedInst : K Nat := ⟨0⟩
attribute [-instance] erasedInst
example : True := by fail_if_success have : K Nat := inferInstance
                     trivial
structure P where
  a : Nat
@[ext] theorem erasedExt {p q : P} (e : p.a = q.a) : p = q := by cases p; cases q; simp_all
attribute [-ext] erasedExt
end Er
""",
    "Own/ErasedUse.lean": """
import Own.Erased
example : Er.f 3 = 3 := by simp
example : Er.g 3 = 3 := by simp
example : Er.h 3 = 3 := by fail_if_success simp
                           rfl
example : Er.K Nat := inferInstance
example (p q : Er.P) (e : p.a = q.a) : p = q := by ext; exact e
""",
    # a syntax kind's name is a literal in its parser, macro and unexpander: under a rename it is a reference
    "Own/S1.lean": SYNTAX.format(ns="Mac"),
    "Own/S2.lean": SYNTAX.format(ns="Cascade.Mac"),
    "Own/R1.lean": REPR.format(ns="Old.Ns"),
    "Own/R2.lean": REPR.format(ns="New.Deeper.Ns"),
    "Own/M2.lean": """
import Own.M
namespace M2
def again (n : Nat) : Nat := M.over_core (Nat.succ n)
end M2
""",
}


class FactsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory(prefix="facts-test-")
        root = pathlib.Path(cls.tmp.name)
        src, out, cls.dump = root / "src", root / "olean", root / "dump"
        env, paths, foundation, project = finder.lean_setup()
        exe, key = finder.build_tool(env, foundation)
        env["LEAN_PATH"] = os.pathsep.join([str(out), *paths])
        units = []
        for rel in FILES:
            (src / rel).parent.mkdir(parents=True, exist_ok=True)
            (src / rel).write_text(FILES[rel].lstrip("\n"), encoding="utf-8")
            olean = out / (rel[:-5] + ".olean")
            olean.parent.mkdir(parents=True, exist_ok=True)
            p = subprocess.run(["lean", f"--root={src}", "-o", str(olean), str(src / rel)], env=env,
                               capture_output=True, text=True)
            if p.returncode or ": error" in p.stdout:
                raise AssertionError(f"{rel} does not elaborate:\n{p.stdout}{p.stderr}")
            units.append({"id": f"research:{rel[:-5]}", "tier": "research", "modpath": rel[:-5],
                          "module": rel[:-5].replace("/", "."), "olean": str(olean), "file": rel, "state": "ok"})
        cls.units = units
        cls.args = (env, exe, key, {"lean": foundation["lean"], "foundation": "test",
                                   "foundation_kind": "server-ordinary"})
        t0 = time.time()
        finder.read_units(units, *cls.args, dump=cls.dump, jobs=2, say=lambda m: None)
        cls.read_seconds = time.time() - t0
        cls.index = json.loads((cls.dump / "INDEX.json").read_text())
        cls.rows = {}
        for u in cls.index["units"].values():
            with open(cls.dump / u["dump"], encoding="utf-8") as f:
                for line in f:
                    d = json.loads(line)
                    cls.rows[d["name"]] = d
        cls.externals = {json.loads(line)["name"]: json.loads(line)
                         for line in (cls.dump / "externals.jsonl").read_text().splitlines()}

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def own(self, name):
        return self.rows[name]["own"]

    def assertOwn(self, name, kind, parent=None, by=None):
        o = self.own(name)
        self.assertEqual(o["kind"], kind, f"{name}: {o}")
        self.assertEqual(o["parent"], parent, f"{name}: {o}")
        if by is not None:
            self.assertIn(by, o["by"], f"{name}: {o}")
        # the legacy fields are derived from `own`
        self.assertEqual(self.rows[name]["auxiliary"], kind == "generated", name)
        self.assertEqual(self.rows[name]["parent"], parent, name)

    # -- ownership

    def test_schema(self):
        self.assertEqual(self.index["schema"], "CASCADE-CONSOLIDATION-DUMP-2")
        self.assertEqual(self.index["externals"]["file"], "externals.jsonl")
        self.assertEqual(self.index["externals"]["rows"], len(self.externals))

    def test_authored_under_generated_looking_names(self):
        for ns in ("A", "B"):
            for short in ("Slot.inst", "Slot.conn", "Slot.body", "Slot.elim", "Slot.ofNat", "Slot._scratch",
                          "Slot.mk.sizeOf_spec'", "Slot.mk_inj", "Mode.rank", "Slot"):
                n = f"{ns}.{short}"
                self.assertOwn(n, "authored", None, "independent_range")
                self.assertTrue(self.own(n)["range_independent"], n)
        # the name that would once have decided is recorded as a name, not as evidence of parentage
        self.assertIn("name:lean_scheme:ofNat", self.own("A.Slot.ofNat")["by"])
        self.assertIn("name:internal_name", self.own("A.Slot._scratch")["by"])

    def test_generated_components(self):
        for ns in ("A", "B"):
            cases = [
                ("Slot.mk", "Slot", "constructor"), ("Slot.open_", "Slot", "projection"),
                ("Slot.size", "Slot", "projection"), ("Slot.rec", "Slot", "recursor"),
                ("Slot.casesOn", "Slot", "aux_recursor"), ("Slot.recOn", "Slot", "aux_recursor"),
                ("Slot.noConfusion", "Slot", "no_confusion"), ("Slot.noConfusionType", "Slot",
                                                                  "lean_scheme:noConfusionType"),
                ("Slot.mk.injEq", "Slot.mk", "lean_scheme:injEq"), ("Slot.mk.inj", "Slot.mk", "lean_scheme:inj"),
                ("Slot.mk.sizeOf_spec", "Slot.mk", "lean_scheme:sizeOf_spec"),
                ("Slot.ctorIdx", "Slot", "ctor_idx"),
                ("Mode.closed.elim", "Mode.closed", "aux_recursor"), ("Mode.ctorElim", "Mode", "aux_recursor"),
                ("Mode.rank.match_1", "Mode.rank", "matcher"), ("Mode.rank.eq_1", "Mode.rank", "reserved_name"),
                ("instDecidableEqSlot", "Slot", "range_within_parent"),
                ("instReprSlot", "Slot", "range_within_parent"),
                ("twice.go", "twice", "range_within_parent"),
                ("Pair.ext", "Pair", "range_within_parent"),
                ("Slot.ext'_iff", "Slot.ext'", "range_within_parent"),
                ("chosen._proof_1", "chosen", "internal_name"),
            ]
            for short, parent, by in cases:
                self.assertOwn(f"{ns}.{short}", "generated", f"{ns}.{parent}", by)
        self.assertFalse(self.own("A.instReprSlot")["range_independent"])
        self.assertIsNone(self.own("A.Slot.rec")["range_independent"])

    def test_each_namespace_owns_its_own(self):
        # nothing of one namespace is attributed to the other's `Slot`
        for name, d in self.rows.items():
            p = d["own"]["parent"]
            if p and name.split(".")[0] in ("A", "B"):
                self.assertEqual(p.split(".")[0], name.split(".")[0], name)

    def test_private(self):
        [hidden] = [n for n in self.rows if n.endswith(".A.hidden")]
        self.assertTrue(self.rows[hidden]["private"])
        self.assertOwn(hidden, "authored", None, "independent_range")

    # -- attributes, axioms, computability, binders

    def attrs(self, name):
        return self.rows[name]["attrs"]

    def test_attributes(self):
        self.assertTrue(self.attrs("A.Slot.body_mk")["simp"])
        self.assertFalse(self.attrs("A.Slot.body")["simp"])
        self.assertTrue(self.attrs("A.slotMarked")["instance"])
        self.assertEqual(self.attrs("A.slotMarked")["inst_prio"], 50)
        self.assertEqual(self.attrs("A.instMarkedNat")["inst_prio"], 1000)
        self.assertIsNone(self.attrs("A.Slot.inst")["inst_prio"])
        self.assertFalse(self.attrs("A.Slot.inst")["instance"])
        self.assertTrue(self.attrs("A.Slot.ext'")["ext"])
        self.assertTrue(self.attrs("A.Pair.ext")["ext"])
        self.assertFalse(self.attrs("A.Pair.ext_iff")["ext"])
        self.assertEqual(self.attrs("A.SlotAlias")["reducibility"], "reducible")
        self.assertEqual(self.attrs("A.computed")["reducibility"], "semireducible")
        # scoped attributes are in force inside their namespace, and say which
        self.assertTrue(self.attrs("A.Local.boolMarked")["instance"])
        self.assertEqual(self.attrs("A.Local.boolMarked")["scoped"], {"instance": "A.Local"})
        self.assertEqual(self.attrs("A.Local.conn_inst")["scoped"], {"simp": "A.Local"})
        self.assertNotIn("scoped", self.attrs("A.Slot.body_mk"))
        self.assertEqual(self.rows["A.Local.boolMarked"]["kind"], "definition")    # an instance only in A.Local
        self.assertEqual(self.rows["A.slotMarked"]["kind"], "instance")

    def test_erased_attributes_are_what_an_importer_gets(self):
        """`attribute [-simp]` after the declaration changes the rest of that file only (`Own/Erased.lean` proves it
        there, `Own/ErasedUse.lean` that an importer still has the attribute), so the fact keeps it."""
        self.assertTrue(self.attrs("Er.kept")["simp"])
        self.assertTrue(self.attrs("Er.erased")["simp"])
        self.assertTrue(self.attrs("Er.erasedInst")["instance"])
        self.assertTrue(self.attrs("Er.erasedExt")["ext"])
        self.assertFalse(self.attrs("Er.never")["simp"])

    def test_axioms(self):
        self.assertEqual(self.rows["A.uses_choice"]["axioms"], ["Classical.choice", "Quot.sound", "propext"])
        self.assertEqual(self.rows["A.rests_on_choice"]["axioms"], ["Classical.choice", "Quot.sound", "propext"])
        self.assertEqual(self.rows["A.no_axioms"]["axioms"], [])
        self.assertEqual(self.rows["A.chosen"]["axioms"], ["Classical.choice"])

    def test_computability(self):
        self.assertEqual(self.rows["A.chosen"]["comp"], "noncomputable")
        self.assertEqual(self.rows["A.computed"]["comp"], "computable")
        self.assertEqual(self.rows["A.no_axioms"]["comp"], "na")
        self.assertEqual(self.rows["A.Slot"]["comp"], "na")

    def test_binders(self):
        needs, needs_not = self.rows["A.needs"]["bind"], self.rows["A.needs_not"]["bind"]
        self.assertEqual([b["bi"] for b in needs], ["i", "c", "d"])
        self.assertEqual([b["bi"] for b in needs_not], ["i", "d"])
        self.assertEqual(needs[1]["t"]["c"], ["Nonempty"])
        self.assertEqual(needs[1]["t"]["v"], [0])            # `[Nonempty α]` names the binder before it
        self.assertNotEqual(self.rows["A.needs"]["type"]["d"], self.rows["A.needs_not"]["type"]["d"])
        for b in needs:
            self.assertEqual(set(b["t"]), {"d", "c", "v"})

    # -- where the defining context stops

    def test_externals(self):
        lt = self.externals["LT.lt"]
        self.assertEqual(lt["root"], "Init")
        self.assertEqual(set(lt), {"name", "root", "module", "kind", "type", "value_d"})
        self.assertEqual(set(lt["type"]), {"d", "c"})
        succ = self.externals["Nat.succ"]
        self.assertEqual((succ["root"], succ["kind"]), ("Init", "constructor"))
        pre = self.externals["Preorder"]
        self.assertEqual(pre["root"], "Mathlib")
        self.assertIsNotNone(pre["value_d"])                 # a structure: its constructor is digested
        thm = self.externals["not_lt_of_ge"]
        self.assertEqual((thm["root"], thm["kind"], thm["value_d"]), ("Mathlib", "theorem", None))
        # constants inside the population are never external, even when another module of it names them
        self.assertNotIn("M.over_core", self.externals)
        self.assertTrue(all(not n.startswith(("A.", "B.", "M.", "M2.")) for n in self.externals))
        # every constant a row names is in the population or in externals.jsonl
        for d in self.rows.values():
            for part in [d["type"], d.get("value") or {"c": []}] + [b["t"] for b in d["bind"]]:
                for c in part["c"]:
                    self.assertTrue(c in self.rows or c in self.externals, f"{d['name']} names {c}")

    def test_population_changes_and_reuse(self):
        # a unit read once is reused; what is external follows the population of each read
        dump = pathlib.Path(self.tmp.name) / "dump-sub"
        only_m2 = [u for u in self.units if u["modpath"] == "Own/M2"]
        finder.read_units(only_m2, *self.args, dump=dump, jobs=1, say=lambda m: None)
        ext = {json.loads(line)["name"] for line in (dump / "externals.jsonl").read_text().splitlines()}
        self.assertIn("M.over_core", ext)                    # Own.M is not read here: outside
        finder.read_units(self.units, *self.args, dump=dump, jobs=2, say=lambda m: None)
        self.assertEqual((dump / "externals.jsonl").read_text(), (self.dump / "externals.jsonl").read_text())
        finder.read_units(only_m2, *self.args, dump=dump, jobs=1, say=lambda m: None)
        ext2 = {json.loads(line)["name"] for line in (dump / "externals.jsonl").read_text().splitlines()}
        self.assertEqual(ext2, ext)

    def test_attributes_do_not_depend_on_what_is_imported_beside(self):
        # the module that attaches `simp` elsewhere does not change A's rows, read with it or without it
        self.assertFalse(self.attrs("A.Slot.body")["simp"])
        self.assertFalse(self.attrs("A.markedDef")["instance"])
        self.assertEqual(self.rows["A.markedDef"]["kind"], "definition")
        added = [json.loads(line) for line in (self.dump / "attributes_added.jsonl").read_text().splitlines()]
        self.assertIn({"name": "A.Slot.body", "attr": "simp", "module": "Own.Adds", "scoped": None, "prio": None},
                      added)
        self.assertIn({"name": "A.markedDef", "attr": "instance", "module": "Own.Adds", "scoped": None, "prio": 30},
                      added)
        self.assertEqual(self.index["attributes_added"]["rows"], len(added))
        dump = pathlib.Path(self.tmp.name) / "dump-without-adds"
        without = [u for u in self.units if u["modpath"] != "Own/Adds"]
        finder.read_units(without, *self.args, dump=dump, jobs=2, say=lambda m: None)
        index = json.loads((dump / "INDEX.json").read_text())
        for uid, u in index["units"].items():
            self.assertEqual((dump / u["dump"]).read_text(), (self.dump / self.index["units"][uid]["dump"]).read_text(),
                             uid)
        alone = pathlib.Path(self.tmp.name) / "dump-alone"           # each unit in a group of its own
        for u in self.units:
            finder.read_units([u], *self.args, dump=alone / u["modpath"], jobs=1, say=lambda m: None)
            idx = json.loads((alone / u["modpath"] / "INDEX.json").read_text())
            self.assertEqual((alone / u["modpath"] / idx["units"][u["id"]]["dump"]).read_text(),
                             (self.dump / self.index["units"][u["id"]]["dump"]).read_text(), u["id"])

    def test_name_literals_are_references(self):
        kind = self.rows["Mac.termTwice!_"]
        self.assertEqual(kind["value"]["nl"], ["Mac.termTwice!_"])          # the parser names its own kind
        macro = [d for n, d in self.rows.items() if "macroRules_Mac_termTwice" in n and d["module"] == "Own.S1"]
        self.assertEqual(len(macro), 1)
        self.assertIn("Mac.termTwice!_", macro[0]["value"]["nl"])
        dbl = [n for n, d in self.rows.items() if n.startswith("_private.Own.S1.0.Mac.") and "termDbl" in n
               and d["kind"] != "theorem"]
        self.assertTrue(dbl, [n for n in self.rows if "S1" in n])
        self.assertTrue(any(n in (d.get("value") or {}).get("nl", []) for d in self.rows.values() for n in dbl))
        # a literal that names no constant stays as it is: no `nl` on a row without one
        self.assertNotIn("nl", self.rows["A.computed"]["value"])
        # the same text under another namespace: the same canonical digests, declaration for declaration
        an = families.Analysis(self.dump)
        digs = {}
        for d in an.pop.decls:
            if d["module"] in ("Own.S1", "Own.S2"):
                digs.setdefault(d["module"], []).append(an.B.dig[d["i"]])
        self.assertEqual(sorted(digs["Own.S1"]), sorted(digs["Own.S2"]))

    def test_printed_names_are_references(self):
        # a derived `Repr` prints each constructor's full name: a string that is exactly a constant's name is a
        # reference (`sl`), apart from the name literals
        printed = [d for d in self.rows.values() if d["module"] == "Own.R1" and (d.get("value") or {}).get("sl")]
        self.assertTrue(printed)
        self.assertTrue(all(d["own"]["kind"] == "generated" for d in printed), [d["name"] for d in printed])
        self.assertEqual(sorted({x for d in printed for x in d["value"]["sl"]}), ["Old.Ns.T.a", "Old.Ns.T.b"])
        # a tactic macro's quotation names its namespace: a reference to the namespace (`ns`), and neither the
        # namespace's nor the kind's literal leaves its builder (`Name.mkStr2`, `mkStr3`) among the constants
        macro = [d for d in self.rows.values() if d["module"] == "Own.R1" and "macroRules" in d["name"]]
        self.assertEqual(len(macro), 1)
        self.assertEqual(macro[0]["value"]["ns"], ["Old.Ns"])
        self.assertIn("Old.Ns.tacticStp_", macro[0]["value"]["nl"])
        self.assertFalse({"Lean.Name.mkStr2", "Lean.Name.mkStr3"} & set(macro[0]["value"]["c"]), macro[0]["value"]["c"])
        # the strings inside a literal that names nothing stay as they are; no row prints a constant it should not
        self.assertNotIn("sl", self.rows["A.computed"]["value"])
        # renamed into a deeper namespace: the same canonical digests, declaration for declaration
        an = families.Analysis(self.dump)
        for variant in (an.B, an.U):
            digs = {}
            for d in an.pop.decls:
                if d["module"] in ("Own.R1", "Own.R2"):
                    digs.setdefault(d["module"], []).append(variant.dig[d["i"]])
            self.assertEqual(sorted(digs["Own.R1"]), sorted(digs["Own.R2"]))

    def test_reread_is_stable(self):
        before = (self.dump / "externals.jsonl").read_text()
        finder.read_units(self.units, *self.args, dump=self.dump, jobs=2, say=lambda m: None)
        self.assertEqual((self.dump / "externals.jsonl").read_text(), before)

    def test_families_read_own(self):
        self.assertTrue(families.Analysis.generated(self.rows["A.Slot.mk.injEq"]))
        self.assertFalse(families.Analysis.generated(self.rows["A.Slot.inst"]))
        self.assertIsNone(families.Analysis.owner(self.rows["A.Slot.inst"]))
        self.assertEqual(families.Analysis.owner(self.rows["A.instReprSlot"]), "A.Slot")
        # an older dump: the legacy fields
        self.assertTrue(families.Analysis.generated({"auxiliary": True}))
        self.assertEqual(families.Analysis.owner({"parent": "X"}), "X")



if __name__ == "__main__":
    if os.environ.get("FACTS_SHOW"):
        FactsTest.setUpClass()
        for n, d in sorted(FactsTest.rows.items()):
            if d["module"] in os.environ["FACTS_SHOW"].split(","):
                print(n, "|", d["kind"], "|", json.dumps(d["own"]), "|", d["range"], "|", json.dumps(d["attrs"]),
                      d["axioms"], d["comp"])
        print(FactsTest.read_seconds, len(FactsTest.externals))
        sys.exit(0)
    unittest.main()

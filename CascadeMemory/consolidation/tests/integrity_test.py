#!/usr/bin/env python3
"""Positive and negative controls of the corpus integrity checks (integrity.py).

    python3 CascadeMemory/consolidation/tests/integrity_test.py

`LabelsTest`, `FactsTest`, `RecordTest`, `FinalNamesTest` and `ModesTest` need no Lean: they build a small repository
in a temporary directory (tree, maintained directory, labels file, CE-37's labels module) and a synthetic dump.
`LeanTest` compiles a tiny tree with a `sorry`, a non-standard axiom used directly and through a lemma in another
file, reads it with the real dump tool and runs the checks on that dump; it skips where there is no Lean foundation.

`final_name_check` here is a stand-in for engineer relocate's `relocate.final_name_check(corpus_facts,
foundation_facts, plan)`, used only by these tests until that function exists: it maps `CascadeMemory.` (and a bare
module) to `Cascade.` and compares with the plan's planned names.
"""
import contextlib
import io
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
sys.path.insert(0, str(HERE))
import integrity  # noqa: E402
import tree  # noqa: E402

LABELS = ["A001", "A011", "B023", "B3-A13", "CE-38", "RR-14"]


def stand_in_final_name_check(corpus, foundation, plan):
    """TEST STAND-IN for relocate.final_name_check (same call and result shape: rows of {name, module, own, parent,
    private}, a document with `problems`); used only when relocate.py does not provide the function."""
    def final_module(m):
        return "Cascade" + m[len("CascadeMemory"):] if m.split(".")[0] == "CascadeMemory" else m
    pm, pd = plan.get("modules", {}), plan.get("declarations", {})
    mods, decls, problems = {}, {}, []
    for side, rows in (("foundation", foundation), ("corpus", corpus)):
        for r in rows:
            fm = pm.get(r["module"], r["module"]) if side == "foundation" else final_module(r["module"])
            mods.setdefault(fm, set()).add((side, r["module"]))
            fd = pd.get(r["name"], r["name"]) if side == "foundation" else r["name"]
            decls.setdefault(fd, set()).add((side, r["name"]))
    for kind, table in (("module vs module", mods), ("declaration vs declaration", decls)):
        for final, srcs in sorted(table.items()):
            if len({s for s, _ in srcs}) > 1:
                problems.append({"kind": kind, "final": final, "sources": sorted(srcs)})
    return {"problems": problems, "verdict": "refused" if problems else "clean"}


FINAL_NAME_CHECK = integrity.final_name_check_fn() or stand_in_final_name_check


def row(name, kind="theorem", deps=(), sorry=False, axioms=None, generated=False, doc=False):
    r = {"name": name, "kind": kind, "auxiliary": generated, "sorry": sorry, "doc": doc,
         "type": {"c": list(deps)}, "value": {"c": []}}
    if axioms is not None:
        r["axioms"] = axioms
    return r


class Fixture:
    """A repository in a temporary directory with a tree, a maintained directory and the labels."""

    def __init__(self, files, labels=LABELS, commissions=()):
        self.tmp = pathlib.Path(tempfile.mkdtemp(prefix="integrity-test-"))
        self.repo = self.tmp / "repo"
        for rel in files:
            p = self.repo / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(files[rel] if isinstance(files, dict) else "-- fixture\n")
        tool = self.repo / "CascadeServer/research/commission_labels.py"
        tool.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(tree.REPO / "CascadeServer/research/commission_labels.py", tool)
        for c in commissions:
            (self.repo / "COMMISSIONS" / c).mkdir(parents=True, exist_ok=True)
        self.write_labels(labels)
        self.cfg = integrity.settings()
        self.cfg.update(tree_root="CascadeMemory/Successor", maintained_dirs=["CascadeMemory/Corpus"],
                        enforce={c: False for c in integrity.CHECKS})

    def write_labels(self, labels, **extra):
        doc = {"schema": "CASCADE-COMMISSION-LABELS-1", "generated_at": "2026-12-18T14:23:47Z", "source": "test",
               "count": len(labels), "labels": sorted(labels), "fixed_names": ["COMMISSIONS", "RECOVERIES"], **extra}
        (self.repo / "ci").mkdir(exist_ok=True)
        (self.repo / "ci" / "commission-labels.json").write_text(json.dumps(doc))

    def dump(self, units):
        """units: {repo path: (tier, module, state, [rows])} -> a dump directory."""
        d = self.tmp / "dump"
        d.mkdir(exist_ok=True)
        index = {"schema": "CASCADE-CONSOLIDATION-DUMP-1", "units": {}}
        for i, (f, (tier, module, state, rows)) in enumerate(sorted(units.items())):
            entry = {"file": f, "tier": tier, "module": module, "state": state}
            if state == "ok":
                entry["dump"] = f"u{i}.jsonl"
                (d / entry["dump"]).write_text("".join(json.dumps(r) + "\n" for r in rows))
            index["units"][f"{tier}:{i}"] = entry
        (d / "INDEX.json").write_text(json.dumps(index))
        return d

    def run(self, **kw):
        kw.setdefault("final_fn", FINAL_NAME_CHECK)
        kw.setdefault("plan", {"modules": {}, "declarations": {}})
        kw.setdefault("check_dump", False)
        return integrity.run(repo=self.repo, cfg=self.cfg, **kw)

    def close(self):
        shutil.rmtree(self.tmp, ignore_errors=True)


S = "CascadeMemory/Successor/"


class LabelsTest(unittest.TestCase):
    def setUp(self):
        self.L = integrity.Labels(LABELS, ["COMMISSIONS", "RECOVERIES"])

    def test_each_spelling_of_a_registered_id_is_refused(self):
        for comp, lab in [("B3-A13", "B3-A13"), ("B3A13", "B3-A13"), ("b3a13", "B3-A13"), ("b3-a13", "B3-A13"),
                          ("B3_A13", "B3-A13"), ("«B3-A13»", "B3-A13"), ("CE-38", "CE-38"), ("CE38", "CE-38"),
                          ("ce38", "CE-38"), ("rr14", "RR-14"), ("COMMISSIONS", "COMMISSIONS"),
                          ("Recoveries", "RECOVERIES")]:
            self.assertEqual(self.L.match(comp), lab, comp)

    def test_a_label_followed_by_a_word_is_refused(self):
        for comp, lab in [("B023Bridge", "B023"), ("A011_RankedRuns", "A011"), ("B3A13Change", "B3-A13"),
                          ("CE38Lex", "CE-38"), ("RR14_C2", "RR-14")]:
            self.assertEqual(self.L.match(comp), lab, comp)

    def test_a_mathematical_name_with_the_same_letters_passes(self):
        for comp in ["PriceB023", "SubA001Lift", "Bridge", "CriticB023", "Cert", "RRelation", "Ascent"]:
            self.assertIsNone(self.L.match(comp), comp)

    def test_a_label_followed_by_further_digits_passes(self):
        for comp in ["A0011", "B0231", "CE381", "RR140", "B3A131"]:
            self.assertIsNone(self.L.match(comp), comp)


class ModesTest(unittest.TestCase):
    """The label check on a fixture tree: report mode, enforce mode, staleness, the clean tree."""

    LABELLED = [S + "COMMISSIONS/B3-A13/Change.lean", S + "B023Bridge/Core.lean", S + "Ranked/A011_RankedRuns.lean",
                S + "Order/Chains.lean", S + "Order/A0011.lean", "CascadeMemory/Corpus/ce38/Lex.lean"]

    def tearDown(self):
        self.f.close()

    def facts_for(self, files, names):
        units = {f: ("research", tree.module_of(f[len(S):]) if f.startswith(S) else tree.module_of(f), "ok",
                     [row(n) for n in names.get(f, [])]) for f in files}
        return self.f.dump(units)

    def test_report_mode_lists_and_does_not_fail(self):
        self.f = Fixture(self.LABELLED)
        d = self.facts_for(self.LABELLED, {S + "Order/Chains.lean": ["Research.B023.lemma", "B3A13.Change.x",
                                                                       "Order.Chains.price_B023"]})
        r = self.f.run(dump=d)
        lab = r["checks"]["labels"]
        self.assertEqual(lab["execution"]["state"], "completed")
        self.assertFalse(r["failed"])
        found = {(i["label"], i["component"]) for i in lab["finding"]["items"]}
        self.assertEqual(found, {("COMMISSIONS", "COMMISSIONS"), ("B3-A13", "B3-A13"), ("B023", "B023Bridge"),
                                 ("A011", "A011_RankedRuns"), ("CE-38", "ce38"), ("B023", "B023"),
                                 ("B3-A13", "B3A13")})
        grouped = integrity.label_report(r)["labels"]
        self.assertEqual(grouped["B023"], {"module_paths": [S + "B023Bridge"], "namespaces": ["Research.B023"]})
        self.assertIn("VERDICT:", integrity.human(r).splitlines()[-1])

    def test_enforce_mode_refuses_with_component_label_and_file(self):
        self.f = Fixture(self.LABELLED)
        r = self.f.run(dump=self.facts_for(self.LABELLED, {}), enforce_all=True)
        self.assertIn("labels", r["failed"])
        last = integrity.human(r).splitlines()
        self.assertTrue(last[-1].startswith("VERDICT: FAIL"))
        self.assertTrue(any("component 'B023Bridge' is commission label B023" in l for l in last))

    def test_clean_tree_passes_in_enforce_mode(self):
        clean = [S + "Order/Chains.lean", S + "Order/A0011.lean", S + "Price/PriceB023.lean"]
        self.f = Fixture(clean)
        r = self.f.run(dump=self.facts_for(clean, {S + "Order/Chains.lean": ["Order.Chains.lt_trans",
                                                                              "PriceB023.mk_eq"]}),
                       enforce_all=True)
        self.assertEqual(r["failed"], [], json.dumps(r["checks"], indent=1)[:2000])
        self.assertEqual(integrity.human(r).splitlines()[-1], "VERDICT: pass")

    def test_stale_labels_file_could_not_run(self):
        files = [S + "Order/Chains.lean", S + "COMMISSIONS/CE-40/Probe.lean"]
        self.f = Fixture(files, commissions=["CE-39"])
        r = self.f.run(dump=self.facts_for(files, {}))
        lab = r["checks"]["labels"]
        self.assertEqual(lab["execution"]["state"], "could not run")
        self.assertIn("CE-39", lab["execution"]["reason"]); self.assertIn("CE-40", lab["execution"]["reason"])
        self.assertEqual(lab["finding"]["count"], 0)
        self.assertNotIn("labels", r["failed"])                     # reported: not enforced
        r = self.f.run(dump=self.facts_for(files, {}), enforce_all=True)
        self.assertIn("labels", r["failed"])                        # enforced: could not run is a failure

    def test_missing_labels_file_could_not_run(self):
        self.f = Fixture([S + "Order/Chains.lean"])
        (self.f.repo / "ci" / "commission-labels.json").unlink()
        r = self.f.run(dump=self.facts_for([S + "Order/Chains.lean"], {}), enforce_all=True)
        self.assertEqual(r["checks"]["labels"]["execution"]["state"], "could not run")
        self.assertIn("labels", r["failed"])

    def test_role_words_are_leads_not_refusals(self):
        files = [S + "Order/Critic.lean", S + "Lexicographer/Probe.lean"]
        self.f = Fixture(files)
        self.f.cfg["role_words"] = ["Critic", "Lexicographer"]
        r = self.f.run(dump=self.facts_for(files, {}), enforce_all=True)
        lab = r["checks"]["labels"]
        self.assertEqual(lab["finding"]["count"], 0)
        self.assertEqual(set(lab["finding"]["lexicographer_leads"]), {"Critic", "Lexicographer"})


    def test_historical_dirs_are_identified_not_refused(self):
        hist = S + "History/RECOVERIES/RR-92/N.lean"
        files = [S + "Order/Chains.lean", hist]
        self.f = Fixture(files)
        r = self.f.run(dump=self.facts_for(files, {}), enforce_all=True)
        self.assertIn("labels", r["failed"])                        # control: without the setting it is refused
        self.f.cfg["historical_dirs"] = [S + "History"]
        r = self.f.run(dump=self.facts_for(files, {hist: ["RR92.N.x"]}), enforce_all=True)
        lab = r["checks"]["labels"]
        self.assertEqual(lab["finding"]["count"], 0)
        self.assertEqual(lab["finding"]["historical"], {S + "History": 1})
        self.assertNotIn("labels", r["failed"])
        self.assertIn("historical material", integrity.human(r))


class ExcludedTest(unittest.TestCase):
    """negative_controls.json names a file under the tree, or with the tree's prefix written: both are read."""

    def test_both_spellings(self):
        with tempfile.TemporaryDirectory() as t:
            t = pathlib.Path(t)
            (t / "nc.json").write_text(json.dumps({"controls": [{"file": "Controls/X_INVERTED.lean"}],
                                                   "history": [{"file": "TR/bridges/Old.lean"}]}))
            got = integrity.excluded_files(t, {"tree_root": "TR", "negative_controls": "nc.json"})
            self.assertEqual(set(got), {"TR/Controls/X_INVERTED.lean", "TR/bridges/Old.lean"})
            self.assertTrue(got["TR/bridges/Old.lean"].startswith("history"))


class FactsTest(unittest.TestCase):
    """sorry, axioms and duplicate homes on a synthetic dump."""

    FILES = [S + "Base/Ax.lean", S + "Base/Mid.lean", S + "Use/Top.lean", S + "Use/Clean.lean",
             "CascadeMemory/Corpus/Use/Clean.lean"]

    def setUp(self):
        self.f = Fixture(self.FILES)

    def tearDown(self):
        self.f.close()

    def units(self, with_axioms):
        A = (lambda xs: xs) if with_axioms else (lambda xs: None)
        return {
            S + "Base/Ax.lean": ("research", "Base.Ax", "ok", [
                row("Base.weird", kind="axiom", axioms=A(["Base.weird"])),
                row("Base.hole", sorry=True, axioms=A(["sorryAx"])),
                row("Base.direct", deps=["Base.weird"], axioms=A(["Base.weird"]))]),
            S + "Base/Mid.lean": ("research", "Base.Mid", "ok", [
                row("Mid.lemma", deps=["Base.direct", "Classical.choice"], axioms=A(["Base.weird", "Classical.choice"]))]),
            S + "Use/Top.lean": ("research", "Use.Top", "ok", [
                row("Top.through", deps=["Mid.lemma"], axioms=A(["Base.weird", "Classical.choice"])),
                row("Top.holey", deps=["Base.hole"], axioms=A(["sorryAx"])),
                row("Top.through.match_1", deps=["Base.hole"], axioms=A(["sorryAx"]), generated=True)]),
            S + "Use/Clean.lean": ("research", "Use.Clean", "ok", [
                row("Clean.fine", deps=["propext"], axioms=A(["propext"])),
                row("Shared.twice", axioms=A([]))]),
            "CascadeMemory/Corpus/Use/Clean.lean": ("maintained", "CascadeMemory.Corpus.Use.Clean", "ok", [
                row("Shared.twice", axioms=A([]))]),
            "Cascade:NATIVE/LEAN/Form/Base.lean": ("foundation", "Form.Base", "ok", [row("Form.base", axioms=A([]))]),
        }

    def check(self, with_axioms):
        r = self.f.run(dump=self.f.dump(self.units(with_axioms)), enforce_all=True)
        sorry = {(i["declaration"], tuple(i["path"])) for i in r["checks"]["sorry"]["finding"]["items"]}
        self.assertEqual(sorry, {("Base.hole", ("Base.hole", "sorryAx")),
                                 ("Top.holey", ("Top.holey", "Base.hole", "sorryAx"))})
        ax = {(i["declaration"], i["axiom"], tuple(i["path"])) for i in r["checks"]["axioms"]["finding"]["items"]}
        self.assertEqual(ax, {("Base.weird", "Base.weird", ("Base.weird",)),
                              ("Base.direct", "Base.weird", ("Base.direct", "Base.weird")),
                              ("Mid.lemma", "Base.weird", ("Mid.lemma", "Base.direct", "Base.weird")),
                              ("Top.through", "Base.weird", ("Top.through", "Mid.lemma", "Base.direct", "Base.weird"))})
        dup = r["checks"]["duplicates"]["finding"]["items"]
        self.assertIn({"kind": "declaration with more than one home", "declaration": "Shared.twice",
                       "files": ["CascadeMemory/Corpus/Use/Clean.lean", S + "Use/Clean.lean"]}, dup)
        self.assertEqual(set(r["failed"]), {"sorry", "axioms", "duplicates"})
        return r

    def test_transitive_sorry_and_axioms_from_the_dumps_axioms(self):
        self.check(with_axioms=True)

    def test_transitive_sorry_and_axioms_from_sorry_flags_and_axiom_declarations(self):
        self.check(with_axioms=False)

    def test_clean_facts_pass(self):
        units = {k: v for k, v in self.units(True).items() if "Clean" in k or "NATIVE" in k}
        units = {k: (t, m, s, [r for r in rows if r["name"] != "Shared.twice"]) for k, (t, m, s, rows) in units.items()}
        files = [k for k in units if k.startswith("CascadeMemory/")]
        f = Fixture(files)
        try:
            r = f.run(dump=f.dump(units), enforce_all=True)
            self.assertEqual(r["failed"], [], json.dumps(r["checks"], indent=1)[:2000])
        finally:
            f.close()

    def test_module_with_two_files_is_a_duplicate_home(self):
        f = Fixture([S + "Order/Chain.lean", S + "order/chain.lean", S + "Order/Other.lean"])
        try:
            r = f.run(dump=f.dump({}), enforce_all=True)
            items = r["checks"]["duplicates"]["finding"]["items"]
            self.assertEqual([i["kind"] for i in items], ["module with more than one file"])
            self.assertIn("duplicates", r["failed"])
        finally:
            f.close()

    def test_a_file_that_did_not_compile_leaves_the_check_incomplete(self):
        units = self.units(True)
        units[S + "Use/Top.lean"] = ("research", "Use.Top", "failed", [])
        r = self.f.run(dump=self.f.dump(units))
        self.assertEqual(r["checks"]["sorry"]["execution"]["state"], "incomplete")
        r = self.f.run(dump=self.f.dump(units), enforce_all=True)
        self.assertIn("sorry", r["failed"])


class WithoutLeanTest(unittest.TestCase):
    """Without a dump the files decide what they can, and the rest is left to the check with Lean, never passed."""

    def setUp(self):
        self.f = Fixture([S + "Order/Chains.lean", S + "Order/A0011.lean"])

    def tearDown(self):
        self.f.close()

    def test_declaration_checks_are_left_and_an_ordinary_edit_needs_nothing_regenerated(self):
        for text in ("-- fixture\n", "-- edited\n"):
            (self.f.repo / S / "Order/Chains.lean").write_text(text)
            r = self.f.run(enforce_all=True)
            self.assertEqual(r["failed"], [])
            for c in ("sorry", "axioms", "final_names"):
                self.assertEqual(r["checks"][c]["execution"]["state"], integrity.LEFT, c)
            self.assertIn("left to the check with Lean", integrity.human(r).splitlines()[-1])
            self.assertNotIn("VERDICT: pass", integrity.human(r))

    def test_what_the_files_decide_is_still_refused(self):
        f = Fixture([S + "Order/Chain.lean", S + "order/chain.lean", S + "B023Bridge/Core.lean"])
        try:
            self.assertEqual(set(f.run(enforce_all=True)["failed"]), {"duplicates", "labels"})
        finally:
            f.close()

    def test_a_labels_file_that_lacks_a_commission_still_fails(self):
        (self.f.repo / "COMMISSIONS/CE-39").mkdir(parents=True)
        self.assertEqual(self.f.run(enforce_all=True)["failed"], ["labels"])

    def test_a_dump_that_is_not_current_could_not_run(self):
        r = self.f.run(dump=self.f.dump({}), check_dump=True, enforce_all=True)
        self.assertEqual(r["checks"]["sorry"]["execution"]["state"], "could not run")
        self.assertTrue({"sorry", "axioms", "final_names", "duplicates"} <= set(r["failed"]))


class ProseTest(unittest.TestCase):
    """Docstrings of theorems are refused, and every other word a change adds is listed."""

    TOLD = "zqtold7f3a the first route was abandoned"

    def refused(self, text, **kw):
        f = Fixture({S + "Order/Chains.lean": text})
        try:
            r = f.run(enforce_all=True, **({"dump": f.dump(kw["units"])} if kw else {}))
            self.assertEqual("theorem_docs" in r["failed"], bool(r["checks"]["theorem_docs"]["finding"]["items"]))
            return [i["declaration"] for i in r["checks"]["theorem_docs"]["finding"]["items"]]
        finally:
            f.close()

    def test_a_docstring_on_a_theorem_is_refused_however_it_is_written(self):
        t = self.TOLD
        for text in (f"/-- {t} -/\ntheorem a.b : True := trivial", f"/-- {t} -/ lemma b (h : True) : True := h",
                     f"/-- {t} /- inner -/ -/ @[simp, foo [x]] private theorem b : True := trivial",
                     f"/-- {t} -/\n-- between\n/- and /- again -/ -/\nprotected\n  theorem b : True := trivial",
                     f"@[to_additive /-- {t} -/] theorem b : True := trivial",
                     f"omit [X] in\n/-- {t} -/\n@[deprecated \"]\" (since := \"x\")] theorem b : True := trivial",
                     f"def q := '\"'\n/-- {t} -/ theorem b : True := trivial -- \"",
                     f"theorem b : True := trivial\n/-- {t} -/\nadd_decl_doc b"):
            self.assertEqual([n.split(".")[-1] for n in self.refused(text)], ["b"], text)

    def test_glosses_headers_and_mentions_of_theorems_pass(self):
        self.assertEqual(self.refused("""/-! # Chains\n/-- theorem x -/ -/
/-- What a step denotes; see theorem `a`. -/
def step := 1
theorem a : True := trivial
/-- a structure -/ structure S where /-- a field -/ x : Nat
def s := "/-- no -/ theorem c"
theorem h' : True := trivial -- /-- no -/
theorem d : True := trivial
/-- a check -/ example : True := trivial"""), [])

    def test_the_compiled_environment_shows_a_docstring_the_text_does_not(self):
        units = {S + "Order/Chains.lean": ("research", "Order.Chains", "ok", [
            row("Order.told", axioms=[], doc=True), row("Order.plain", axioms=[]), row("Order.step", kind="definition", axioms=[], doc=True),
            row("Order.S.field", axioms=[], doc=True, generated=True)])}
        self.assertEqual(self.refused("alias told := plain", units=units), ["Order.told"])

    def test_every_word_a_change_adds_is_listed_and_a_moved_one_is_not(self):
        f = Fixture({S + "Order/Old.lean": "/-! # Chains -/\n/-- A step. -/\ndef step := 1\n"})
        git = lambda *a: subprocess.run(["git", "-C", str(f.repo), "-c", "user.name=t", "-c", "user.email=t@t", *a], check=True, capture_output=True)  # noqa: E731
        try:
            git("init", "-q"); git("add", "-A"); git("commit", "-qm", "x")
            t = self.TOLD
            (f.repo / S / "Order/Old.lean").rename(f.repo / S / "Order/New.lean")
            with open(f.repo / S / "Order/New.lean", "a") as out:
                out.write(f"/-! {t} 1 -/\n/-- {t} 2 -/\ndef a := \"{t} 3\"\n-- {t} 4\n/- {t} 5 -/\ndef b := \"code\"\n")
            git("add", "-A")
            got = integrity.new_prose(f.repo, f.cfg, "HEAD")
            self.assertEqual([(k, w) for _, _, k, w in got],
                             [(k, f"{t} {i + 1}") for i, k in enumerate(("header", "gloss", "string", "comment", "comment"))])
            self.assertEqual(got[0][:2], (S + "Order/New.lean", 4))
        finally:
            f.close()


class FinalNamesTest(unittest.TestCase):
    """Each kind of final-name collision through `relocate.final_name_check` (its stand-in where relocate.py is
    absent): module vs module, declaration vs declaration, and a corpus declaration vs a generated child of a
    foundation declaration."""
    FILES = [S + "Order/Chains.lean", "CascadeMemory/Corpus/Form/Typed.lean"]

    def setUp(self):
        self.f = Fixture(self.FILES)
        self.d = self.f.dump({
            S + "Order/Chains.lean": ("research", "Order.Chains", "ok", [row("Cascade.Order.lt_trans", axioms=[]),
                                                                        row("Cascade.Geo.Pt.mk", axioms=[])]),
            "CascadeMemory/Corpus/Form/Typed.lean": ("maintained", "CascadeMemory.Corpus.Form.Typed", "ok",
                                                     [row("Cascade.Corpus.sum", axioms=[])]),
            "Cascade:NATIVE/LEAN/Form/Typed.lean": ("foundation", "Form.Typed", "ok", [
                row("Form.typed", axioms=[]), row("Form.Pt", kind="structure", axioms=[]),
                dict(row("Form.Pt.mk", kind="constructor", axioms=[], generated=True), parent="Form.Pt")])})

    def tearDown(self):
        self.f.close()

    def finals(self, plan):
        res = self.f.run(dump=self.d, plan=plan, enforce_all=True)["checks"]["final_names"]
        self.assertEqual(res["execution"]["state"], "completed", res["execution"])
        return {i["final"]: i["kind"] for i in res["finding"]["items"]}

    def test_disjoint_names_pass(self):
        self.assertEqual(self.finals({"modules": {"Form.Typed": "Cascade.Form.Typed"},
                                      "declarations": {"Form.typed": "Cascade.Form.typed", "Form.Pt": "Cascade.Form.Pt"}}),
                         {})

    def test_module_collision_is_refused(self):
        found = self.finals({"modules": {"Form.Typed": "Cascade.Corpus.Form.Typed"}, "declarations": {}})
        self.assertEqual(found, {"Cascade.Corpus.Form.Typed": "module vs module"})

    def test_declaration_collision_is_refused(self):
        found = self.finals({"modules": {}, "declarations": {"Form.typed": "Cascade.Order.lt_trans"}})
        self.assertEqual(found, {"Cascade.Order.lt_trans": "declaration vs declaration"})

    def test_collision_with_a_generated_child_is_refused(self):
        if FINAL_NAME_CHECK is stand_in_final_name_check:
            self.skipTest("children follow their parents only in relocate.final_name_check")
        found = self.finals({"modules": {}, "declarations": {"Form.Pt": "Cascade.Geo.Pt"}})
        self.assertIn("Cascade.Geo.Pt.mk", found)
        self.assertIn("generated", found["Cascade.Geo.Pt.mk"])

    def test_without_relocate_or_plan_could_not_run(self):
        res = integrity.check_final_names(self.f.repo, self.f.cfg, {}, {"corpus": {}, "foundation": {}}, True,
                                          fn=None, plan=None)
        if integrity.final_name_check_fn() is None:
            self.assertIn("relocate.final_name_check", res["execution"]["reason"])
        else:
            self.assertIn("plan", res["execution"]["reason"])
        res = integrity.check_final_names(self.f.repo, self.f.cfg, {}, {"corpus": {}, "foundation": {}}, True,
                                          fn=FINAL_NAME_CHECK, plan=None)
        self.assertIn("foundation-plan.json", res["execution"]["reason"])


LEAN = {
    "T/Ax.lean": """
axiom Weird : ∀ p : Prop, p ∨ ¬p
namespace Ax
theorem direct (p : Prop) : p ∨ ¬p := Weird p
end Ax
""",
    "T/Mid.lean": """
import T.Ax
namespace Mid
theorem through (p : Prop) : p ∨ ¬p := Ax.direct p
end Mid
""",
    "T/Hole.lean": """
namespace Hole
theorem holey : 1 = 2 := sorry
end Hole
""",
    "T/Use.lean": """
import T.Hole
namespace Use
theorem uses : 1 = 2 := Hole.holey
theorem fine : 1 = 1 := rfl
theorem classical (p : Prop) : p ∨ ¬p := Classical.em p
/-- A gloss. -/
def one := 1
@[inherit_doc one] theorem told : 1 = 1 := rfl
end Use
""",
}


class LeanTest(unittest.TestCase):
    """The checks on facts the real dump tool reads from compiled Lean (skipped without a Lean foundation)."""

    @classmethod
    def setUpClass(cls):
        import finder
        try:
            env, paths, foundation, project = finder.lean_setup()
        except SystemExit as e:
            raise unittest.SkipTest(f"no Lab foundation here: {e}")
        cls.f = Fixture([S + rel for rel in LEAN])
        src, out, data = cls.f.repo / S, cls.f.tmp / "olean", cls.f.tmp / "data"
        exe, key = finder.build_tool(env, foundation)
        env["LEAN_PATH"] = os.pathsep.join([str(out), paths[-1]])
        units = []
        for rel in ["T/Ax.lean", "T/Mid.lean", "T/Hole.lean", "T/Use.lean"]:
            (src / rel).write_text(LEAN[rel].lstrip("\n"), encoding="utf-8")
            olean = out / (rel[:-5] + ".olean")
            olean.parent.mkdir(parents=True, exist_ok=True)
            p = subprocess.run(["lean", f"--root={src}", "-o", str(olean), str(src / rel)], env=env,
                               capture_output=True, text=True)
            if p.returncode or ": error" in p.stdout:
                raise AssertionError(f"{rel} does not elaborate:\n{p.stdout}{p.stderr}")
            units.append({"id": f"research:{rel[:-5]}", "tier": "research", "modpath": rel[:-5],
                          "module": rel[:-5].replace("/", "."), "olean": str(olean), "state": "ok", "file": S + rel})
        with contextlib.redirect_stdout(io.StringIO()):
            finder.read_units(units, env, exe, key, {"lean": foundation["lean"], "foundation": foundation["build_id"],
                                                     "foundation_kind": "server-ordinary"},
                              dump=data / "dump", jobs=2, say=lambda m: None)
        cls.r = cls.f.run(dump=data / "dump", enforce_all=True)
        print(f"\nLeanTest: axioms from {cls.r['inputs']['facts']['axioms_from']}", file=sys.stderr)

    @classmethod
    def tearDownClass(cls):
        cls.f.close()

    def test_transitive_sorry_is_refused(self):
        found = {i["declaration"]: i["path"] for i in self.r["checks"]["sorry"]["finding"]["items"]}
        self.assertEqual(found.get("Use.uses"), ["Use.uses", "Hole.holey", "sorryAx"])
        self.assertIn("Hole.holey", found)

    def test_non_standard_axiom_refused_directly_and_through_a_lemma_in_another_file(self):
        found = {i["declaration"]: i["path"] for i in self.r["checks"]["axioms"]["finding"]["items"]
                 if i["axiom"] == "Weird"}
        self.assertEqual(found.get("Ax.direct"), ["Ax.direct", "Weird"])
        self.assertEqual(found.get("Mid.through"), ["Mid.through", "Ax.direct", "Weird"])

    def test_a_docstring_a_theorem_inherits_is_refused(self):
        self.assertEqual([i["declaration"] for i in self.r["checks"]["theorem_docs"]["finding"]["items"]], ["Use.told"])

    def test_standard_axioms_and_clean_declarations_pass(self):
        named = {i["declaration"] for c in ("sorry", "axioms") for i in self.r["checks"][c]["finding"]["items"]}
        self.assertFalse({"Use.fine", "Use.classical"} & named)


if __name__ == "__main__":
    unittest.main(verbosity=2)

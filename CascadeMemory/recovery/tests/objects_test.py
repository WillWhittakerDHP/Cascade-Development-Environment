"""Tests of the recovery map's Lean-object stage (CE-35). Synthetic Lean and synthetic records only.

    python3 CascadeMemory/recovery/tests/objects_test.py        (or: python3 -m pytest CascadeMemory/recovery/tests)

Each test builds a small Git repository, a small "adopted" tree and a snapshot in a temporary directory, runs the
stage on them and reads what it wrote. Nothing here touches the research server, the real snapshot or the network.
"""
import hashlib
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
import common            # noqa: E402
import lean_group as LG  # noqa: E402
import lean_read as LR   # noqa: E402
import objects           # noqa: E402

ADOPTED = """namespace Cascade.Support

/-- A catalogue excludes a set of answers. -/
def Excludes (base : Set Nat) (C : Set Nat) : Prop := ∀ m ∈ base, m ∉ C

theorem excludes_mono {base C D : Set Nat} (h : C ⊆ D) (hx : Excludes base D) : Excludes base C :=
  fun m hm hc => hx m hm (h hc)

end Cascade.Support
"""

ALPHA = """import Mathlib

namespace Alpha

/-- A state is viable when it is positive. -/
def Viab (n : Nat) : Prop := 0 < n ∧ n < 1000000

def formed (n : Nat) : Prop := Viab n ∧ Viab (n + 1)

theorem viab_succ (n : Nat) (h : Viab n) : Viab (n + 1) := sorry

theorem twice_positive_of_viable_state (n : Nat) (h : Viab n) : Viab (n + n) ∧ Viab (n + n + n) ∧ Viab (n * n) := by
  constructor <;> omega

theorem keeps_excluded {base C D E : Set Nat} (h : C ⊆ D) (h' : D ⊆ E) (hx : Cascade.Support.Excludes base E) :
    Cascade.Support.Excludes base C ∧ Cascade.Support.Excludes base D :=
  ⟨Cascade.Support.excludes_mono (h.trans h') hx, Cascade.Support.excludes_mono h' hx⟩

theorem same_words_same_objects {base C D E : Set Nat} (h : C ⊆ D) (h' : D ⊆ E)
    (hx : Cascade.Support.Excludes base E) :
    Cascade.Support.Excludes base C ∧ Cascade.Support.Excludes base D :=
  ⟨Cascade.Support.excludes_mono (h.trans h') hx, Cascade.Support.excludes_mono h' hx⟩

end Alpha
"""

BETA = """import Mathlib

namespace Beta

def Viab (n : Nat) : Prop := 0 < n ∧ n < 1000000

theorem excludes_mono_again {base C D : Set Nat} (h : C ⊆ D) (hx : Cascade.Support.Excludes base D) :
    Cascade.Support.Excludes base C := Cascade.Support.excludes_mono h hx

theorem twice_positive_of_viable_state (n : Nat) (h : Viab n) : Viab (n + n) ∧ Viab (n + n + n) ∧ Viab (n * n) := by
  constructor <;> omega

theorem twice_positive_when_large (n : Nat) (h : Viab n) (big : 10 < n) : Viab (n + n) ∧ Viab (n + n + n) ∧ Viab (n * n) := by
  constructor <;> omega

end Beta
"""

GAMMA = """namespace Gamma

def Viab (n : Nat) : Prop := n = 7

theorem viab_is_seven (n : Nat) (h : Viab n) : n = 7 := h

end Gamma
"""

CLASH_ONE = """namespace Clash

def Replacement (n : Nat) : Nat := n + 1

end Clash
"""

CLASH_TWO = """namespace Clash

def Replacement (n : Nat) : Nat := n + 2

end Clash
"""

RECOVERS = """import Cascade.Support

namespace Corpus.Demo.Recovers
open Cascade.Support

def SameStatement {α : Sort _} (_ _ : α) : Prop := True

/-- recovers: Alpha.keeps_excluded @ exp:%s -/
theorem alpha_keeps_excluded {base C D E : Set Nat} (h : C ⊆ D) (h' : D ⊆ E) (hx : Excludes base E) :
    Excludes base C ∧ Excludes base D := ⟨excludes_mono (h.trans h') hx, excludes_mono h' hx⟩

/-- recovers: Alpha.viab_succ @ exp:%s -/
theorem unchecked_claim (n : Nat) (h : 0 < n) : 0 < n + 1 := Nat.succ_pos n

example : SameStatement (@alpha_keeps_excluded) (@Alpha.keeps_excluded) := trivial

end Corpus.Demo.Recovers
"""


def git(repo, *args, when="2026-01-01T00:00:00Z"):
    env = dict(os.environ, GIT_AUTHOR_DATE=when, GIT_COMMITTER_DATE=when, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t",
               GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@t", GIT_CONFIG_GLOBAL=os.devnull,
               GIT_CONFIG_SYSTEM=os.devnull)
    r = subprocess.run(["git", "-C", str(repo), *args], capture_output=True, text=True, env=env)
    if r.returncode:
        raise RuntimeError(r.stderr)
    return r.stdout.strip()


class Fixture:
    """A repository, an adopted tree and a data directory under one temporary root."""

    def __init__(self):
        self.root = pathlib.Path(tempfile.mkdtemp(prefix="ce35-objects-"))
        self.repo, self.found, self.data = self.root / "repo", self.root / "1.0.1-test", self.root / "data"
        self.repo.mkdir()
        self.data.mkdir(mode=0o700)
        git(self.repo, "init", "-q", "-b", "main")
        (self.found / "NATIVE" / "LEAN" / "Cascade").mkdir(parents=True)
        (self.found / "NATIVE" / "LEAN" / "Cascade" / "Support.lean").write_text(ADOPTED, encoding="utf-8")
        self.day = 1

    def commit(self, files, message="c"):
        for path, text in files.items():
            p = self.repo / path
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(text, encoding="utf-8")
        git(self.repo, "add", "-A")
        self.day += 1
        git(self.repo, "commit", "-q", "-m", message, when=f"2026-01-{self.day:02d}T00:00:00Z")
        return git(self.repo, "rev-parse", "HEAD")

    def snapshot(self, records, name="snap1", sweep=None, expindex=None):
        d = self.data / "snapshot" / name
        d.mkdir(parents=True, exist_ok=True)
        common.write_jsonl(d / "records.jsonl", records)
        (d / "pins.json").write_text(json.dumps({"pulled_at": name}), encoding="utf-8")
        if sweep is not None:
            common.write_jsonl(d / "sweep.jsonl", sweep, key="fingerprint")
        if expindex is not None:
            (d / "expindex.json").write_text(json.dumps(expindex), encoding="utf-8")
        return name

    def run(self, name="snap1", out=None):
        old = os.environ.get("CASCADE_RECOVERY_DATA")
        os.environ["CASCADE_RECOVERY_DATA"] = str(self.data)
        try:
            counts = objects.run(name, out=out, repo=self.repo, foundation=self.found, log=lambda *a: None)
        finally:
            if old is None:
                del os.environ["CASCADE_RECOVERY_DATA"]
            else:
                os.environ["CASCADE_RECOVERY_DATA"] = old
        out = pathlib.Path(out) if out else self.data / "map" / name
        doc = json.loads((out / "objects.json").read_text(encoding="utf-8"))
        findings = common.read_jsonl(out / "findings" / "objects.jsonl")
        return counts, doc, findings, out

    def close(self):
        shutil.rmtree(self.root, ignore_errors=True)


def base_fixture():
    fx = Fixture()
    c1 = fx.commit({"Research/Alpha/Core.lean": ALPHA, "Research/Beta/Core.lean": BETA,
                    "Research/Gamma/Core.lean": GAMMA, "Research/Clash/One.lean": CLASH_ONE,
                    "Research/Clash/Two.lean": CLASH_TWO})
    records = [
        {"id": "card-a", "current": True, "citations": [
            {"decl": "Alpha.twice_positive_of_viable_state", "source": "exp:" + c1, "path": "Research/Alpha/Core.lean"},
            {"decl": "Alpha.viab_succ", "build": c1},
            {"decl": "Cascade.Support.excludes_mono", "build": "1.0.1+lean4"},
            {"decl": "Clash.Replacement", "source": "exp:" + c1, "path": "Research/Clash/One.lean"}]},
        {"id": "card-b", "current": True, "citations": [
            {"decl": "Beta.twice_positive_of_viable_state", "source": "exp:" + c1, "path": "Research/Beta/Core.lean"},
            {"decl": "Beta.twice_positive_when_large", "source": "exp:" + c1},
            {"decl": "Clash.Replacement", "source": "exp:" + c1, "path": "Research/Clash/Two.lean"}]},
        {"id": "card-c", "current": True, "citations": [
            {"decl": "Gamma.viab_is_seven", "source": "exp:" + c1, "path": "Research/Gamma/Core.lean"},
            {"decl": "Gamma.never_written", "source": "exp:" + c1, "path": "Research/Gamma/Core.lean"},
            {"decl": "Lost.theorem", "source": "exp:" + "0" * 39 + "1", "path": "Lost.lean"},
            {"decl": "Ws.only_here", "workspace": "ws-unpublished", "path": "Ws/Only.lean", "build": "1.0.1-x"},
            {"decl": "Nowhere.at_all", "build": "1.0.1+lean4"}]},
        {"id": "card-d", "current": True, "citations": []},
    ]
    return fx, c1, records


def of_kind(findings, kind, cls=None):
    return [f for f in findings if f["kind"] == kind and (cls is None or f["class"] == cls)]


def names(f):
    return sorted(m["key"] for m in f["members"] if m["type"] == "decl")


class Reader(unittest.TestCase):
    def test_statement_and_body_are_separated(self):
        r = LR.extract(ALPHA)
        d = {x["name"]: x for x in r["decls"]}
        self.assertEqual(sorted(d), ["Alpha.Viab", "Alpha.formed", "Alpha.keeps_excluded",
                                     "Alpha.same_words_same_objects", "Alpha.twice_positive_of_viable_state",
                                     "Alpha.viab_succ"])
        self.assertEqual(d["Alpha.Viab"]["stmt_norm"], "( n : Nat ) : Prop")
        self.assertEqual(d["Alpha.Viab"]["body_raw"], "0 < n ∧ n < 1000000")
        self.assertTrue(d["Alpha.viab_succ"]["sorry"])
        self.assertEqual(d["Alpha.viab_succ"]["kind"], "theorem")
        self.assertIn("Viab", d["Alpha.viab_succ"]["stmt_toks"])
        self.assertNotIn("Nat.succ_pos", d["Alpha.viab_succ"]["stmt_toks"])
        self.assertEqual(d["Alpha.Viab"]["doc"], "A state is viable when it is positive.")

    def test_whitespace_and_comments_do_not_enter_the_normal_form(self):
        a = LR.extract("theorem t (n : Nat) : n = n := rfl\n")["decls"][0]
        b = LR.extract("theorem t (n : Nat) :\n    n = n -- note\n  := rfl\n")["decls"][0]
        self.assertEqual(a["stmt_hash"], b["stmt_hash"])

    def test_section_variables_enter_only_statements_that_name_them(self):
        src = ("section\nvariable {α : Type} (x : α) (unused : Nat)\n"
               "theorem uses_x : x = x := rfl\ntheorem closed : (1 : Nat) = 1 := rfl\nend\n"
               "theorem after_end : (2 : Nat) = 2 := rfl\n")
        d = {x["name"]: x for x in LR.extract(src)["decls"]}
        self.assertEqual(d["uses_x"]["context"], "{ α : Type } ( x : α )")
        self.assertEqual(d["closed"]["context"], "")
        self.assertEqual(d["after_end"]["context"], "")

    def test_namespaces_close(self):
        src = "namespace A.B\ndef x : Nat := 1\nend A.B\nnamespace C\ndef y : Nat := 2\nend C\ndef z : Nat := 3\n"
        self.assertEqual([d["name"] for d in LR.extract(src)["decls"]], ["A.B.x", "C.y", "z"])

    def test_conclusion_is_split_from_hypotheses(self):
        hyps, concl = LR.split_conclusion("(n : Nat) (h : 0 < n) : 1 < n → 0 < n + 1")
        self.assertEqual([h.strip() for h in hyps], ["(n : Nat)", "(h : 0 < n)", "1 < n"])
        self.assertEqual(concl.strip(), "0 < n + 1")


class Grouping(unittest.TestCase):
    def test_louvain_is_deterministic_and_separates_two_cliques(self):
        adj = {}
        for group in (("a", "b", "c"), ("x", "y", "z")):
            for u in group:
                for v in group:
                    if u != v:
                        adj.setdefault(u, {})[v] = 1.0
        adj["c"]["x"] = adj["x"]["c"] = 0.1
        first = LG.louvain(adj, 42)
        self.assertEqual(first, [["a", "b", "c"], ["x", "y", "z"]])
        self.assertEqual(first, LG.louvain(dict(reversed(list(adj.items()))), 42))


class StageRun(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.fx, cls.c1, cls.records = base_fixture()
        cls.fx.snapshot(cls.records)
        cls.counts, cls.doc, cls.findings, cls.out = cls.fx.run()

    @classmethod
    def tearDownClass(cls):
        cls.fx.close()

    def test_rerun_is_byte_identical(self):
        files = ["objects.json", "objects.decls.jsonl", "findings/objects.jsonl"]
        before = {f: (self.out / f).read_bytes() for f in files}
        self.fx.run()
        for f in files:
            self.assertEqual(before[f], (self.out / f).read_bytes(), f)
        other = self.fx.root / "elsewhere"
        self.fx.run(out=other)
        for f in files:
            self.assertEqual(before[f], (other / f).read_bytes(), f)

    def test_contract_shape(self):
        for key in ("stage", "snapshot", "inputs", "measures", "tables", "unknowns"):
            self.assertIn(key, self.doc)
        self.assertEqual(self.doc["stage"], "objects")
        for m in self.doc["measures"]:
            self.assertEqual(sorted(m), ["name", "note", "status", "unit", "value"])
            self.assertIn(m["status"], ("measured", "estimate", "unknown"))
            self.assertEqual(m["value"] is None, m["status"] == "unknown")
        for t in self.doc["tables"]:
            self.assertEqual(sorted(t), ["columns", "id", "note", "rows", "title"])
            self.assertTrue(all(len(r) == len(t["columns"]) for r in t["rows"]))
        for f in self.findings:
            self.assertEqual(f["id"], common.finding_id(f["kind"], f["members"]))
            self.assertEqual(f["grounds_digest"], common.grounds_digest(f["grounds"]))
            self.assertEqual(f["stage"], "objects")
            self.assertIn("group", f)
            self.assertIn("reach", f)

    def test_a_similarity_never_licenses_mechanical_work(self):
        for f in self.findings:
            if f["class"] == "similarity":
                self.assertIn(f["work"], ("specialist", "unexamined"), f["kind"])

    def test_identical_statements_under_two_names_are_one_identity_finding(self):
        found = [f for f in of_kind(self.findings, "identical-statement") if "Alpha.keeps_excluded" in names(f)]
        self.assertEqual(len(found), 1)
        f = found[0]
        self.assertEqual(f["class"], "identity")
        self.assertEqual(names(f), ["Alpha.keeps_excluded", "Alpha.same_words_same_objects"])
        self.assertIn("textual identity; not elaborated", f["grounds"]["basis"])
        self.assertTrue(all(":" in m["pin"] for m in f["members"]))

    def test_an_experimental_statement_identical_to_an_adopted_one(self):
        found = [f for f in of_kind(self.findings, "identical-statement") if "Beta.excludes_mono_again" in names(f)]
        self.assertEqual([names(f) for f in found], [["Beta.excludes_mono_again", "Cascade.Support.excludes_mono"]])
        self.assertEqual(found[0]["class"], "identity")
        self.assertIn("adopted:1.0.1:NATIVE/LEAN/Cascade/Support.lean", [m["pin"] for m in found[0]["members"]])
        self.assertEqual(len(of_kind(self.findings, "identical-statement")), 2)

    def test_same_words_about_copied_definitions_are_conditional_and_name_the_copies(self):
        found = of_kind(self.findings, "identical-statement-over-copies")
        self.assertEqual(len(found), 1)
        f = found[0]
        self.assertEqual(f["class"], "conditional")
        self.assertEqual(names(f), ["Alpha.twice_positive_of_viable_state", "Beta.twice_positive_of_viable_state"])
        self.assertEqual(f["grounds"]["copied_definitions"], [["Alpha.Viab", "Beta.Viab"]])
        self.assertEqual(f["reach"]["cards"], 2)

    def test_copied_definition(self):
        found = of_kind(self.findings, "copied-definition")
        self.assertEqual([names(f) for f in found], [["Alpha.Viab", "Beta.Viab"]])
        self.assertEqual(found[0]["class"], "identity")

    def test_one_name_with_different_bodies_is_a_collision(self):
        found = of_kind(self.findings, "same-name-different-definition")
        full = [f for f in found if f["grounds"]["scope"] == "full name"]
        self.assertEqual(len(full), 1)
        self.assertEqual(full[0]["class"], "naming")
        self.assertEqual(sorted(m["key"] for m in full[0]["members"]),
                         ["Clash.Replacement", "Research/Clash/One.lean", "Research/Clash/Two.lean"])
        self.assertEqual(full[0]["grounds"]["together_in"], "HEAD")
        short = [f for f in found if f["grounds"]["scope"] != "full name"]
        self.assertEqual([f["grounds"]["name"] for f in short], ["Viab"])
        self.assertEqual(names(short[0]), ["Alpha.Viab", "Beta.Viab", "Gamma.Viab"])
        self.assertEqual(len(set(short[0]["grounds"]["definitions"].values())), 2)

    def test_same_conclusion_from_different_hypotheses_names_them(self):
        found = of_kind(self.findings, "differing-hypotheses")
        self.assertEqual(len(found), 1)
        f = found[0]
        self.assertEqual(f["class"], "conditional")
        self.assertIn("Beta.twice_positive_when_large", names(f))
        extra = [e for e in f["evidence"] if e["what"].startswith("Beta.twice_positive_when_large")]
        self.assertEqual(extra[0]["excerpt"], "(big : 10 < n)")
        self.assertIn("special cases", f["summary"])

    def test_every_citation_gets_one_status_and_missing_evidence_is_kept(self):
        rows = self.doc["citations"]
        self.assertEqual(len(rows), sum(len(r["citations"]) for r in self.records))
        status = {(r["card"], r["decl"], r.get("path")): r["status"] for r in rows}
        self.assertEqual(status[("card-a", "Alpha.viab_succ", "Research/Alpha/Core.lean")], "exp_ok")
        self.assertEqual(status[("card-a", "Cascade.Support.excludes_mono", None)], "adopted")
        self.assertEqual(status[("card-c", "Gamma.never_written", "Research/Gamma/Core.lean")],
                         "exp_decl_not_found_in_file")
        self.assertEqual(status[("card-c", "Lost.theorem", "Lost.lean")], "exp_commit_missing")
        self.assertEqual(status[("card-c", "Ws.only_here", "Ws/Only.lean")], "workspace_only")
        self.assertEqual(status[("card-c", "Nowhere.at_all", None)], "not_found_anywhere")
        missing = of_kind(self.findings, "unresolved-citation", "evidence")
        self.assertEqual(len(missing), 1)
        self.assertEqual(sorted(m["key"] for m in missing[0]["members"]),
                         ["Gamma.never_written", "Lost.theorem", "Nowhere.at_all", "card-c"])
        ws = of_kind(self.findings, "workspace-only-evidence", "evidence")
        self.assertEqual([m["key"] for m in ws[0]["members"] if m["type"] == "workspace"], ["ws-unpublished"])
        without = {d["name"]: d for d in self.doc["cited_without_lean"]}
        self.assertEqual(without["Ws.only_here"]["tier"], "workspace-only")
        self.assertEqual(without["Lost.theorem"]["tier"], "unresolved")

    def test_a_name_cited_in_two_files_with_different_text_is_reported(self):
        found = of_kind(self.findings, "statement-changed-between-pins")
        self.assertEqual([m["key"] for m in found[0]["members"]], ["card-a", "card-b", "Clash.Replacement"])

    def test_counts_for_the_baseline(self):
        m = {x["name"]: x["value"] for x in self.doc["measures"]}
        self.assertEqual(m["research_definitions"], 6)      # Viab under three names, formed, Replacement twice
        self.assertEqual(m["research_definition_names"], 5)
        self.assertEqual(m["research_theorem_statements"], 8)
        self.assertEqual(m["research_proofs"], 7)
        self.assertEqual(m["research_theorems_resting_on_sorry"], 1)
        self.assertEqual(m["adopted_definitions"], 1)
        self.assertEqual(m["adopted_theorem_statements"], 1)
        self.assertEqual(m["adopted_multiply_explained"], 0)
        self.assertEqual(m["research_unowned"] + m["research_explained_once"] + m["research_multiply_explained"], 14)
        self.assertEqual(m["research_multiply_explained"], 0)
        self.assertEqual(m["research_explained_once"], 7)
        self.assertEqual(m["citations"], 12)
        self.assertEqual(m["citations_missing_evidence"], 3)
        self.assertEqual(m["citations_not_in_git"], 1)
        self.assertEqual(m["sweep_candidates_carried"], None)

    def test_adopted_names_list_their_research_consumers(self):
        cons = {c["name"]: c for c in self.doc["adopted_consumers"]}
        self.assertEqual(cons["Cascade.Support.Excludes"]["research_statements"], 3)
        self.assertEqual(cons["Cascade.Support.Excludes"]["research_namespaces"], ["Alpha", "Beta"])
        self.assertEqual(cons["Cascade.Support.excludes_mono"]["cited_by"], ["card-a"])
        self.assertEqual(cons["Cascade.Support.excludes_mono"]["research_proofs"], 3)
        defs = {d["name"]: d for d in self.doc["definitions"]}
        self.assertEqual(defs["Alpha.Viab"]["namespaces"], {"Alpha": 2})
        self.assertEqual(defs["Alpha.Viab"]["callers"], 1)
        self.assertEqual(defs["Alpha.Viab"]["cards_citing_results_about_it"], ["card-a"])

    def test_declarations_carry_pin_statement_and_uses(self):
        decl = {d["name"]: d for d in self.doc["declarations"]}
        d = decl["Alpha.twice_positive_of_viable_state"]
        self.assertEqual(d["pin"], self.c1 + ":Research/Alpha/Core.lean")
        self.assertEqual(d["uses"], ["Alpha.Viab"])
        self.assertEqual(d["cited_by"], ["card-a"])
        self.assertEqual(d["proof"], "proved")
        self.assertEqual(decl["Cascade.Support.Excludes"]["tier"], "adopted")


class Changes(unittest.TestCase):
    def test_a_changed_statement_changes_only_the_findings_that_involve_it(self):
        fx, c1, records = base_fixture()
        try:
            fx.snapshot(records)
            _, _, before, _ = fx.run()
            changed = ALPHA.replace("    (hx : Cascade.Support.Excludes base E) :\n",
                                    "    (hx : Cascade.Support.Excludes base E) (extra : True) :\n")
            self.assertNotEqual(changed, ALPHA)
            fx.commit({"Research/Alpha/Core.lean": changed})
            _, _, after, _ = fx.run()
            b, a = {f["id"]: f for f in before}, {f["id"]: f for f in after}
            touched = {i for i in set(a) | set(b) if a.get(i) != b.get(i)}
            self.assertTrue(touched)
            for i in touched:
                f = a.get(i) or b[i]
                text = json.dumps(f, ensure_ascii=False)
                self.assertIn("Alpha.same_words_same_objects", text, f["kind"])
            # the identity is gone (the two statements now differ); the same pair is now a differing-hypotheses
            self.assertEqual([names(f) for f in of_kind(after, "identical-statement")],
                             [["Beta.excludes_mono_again", "Cascade.Support.excludes_mono"]])
            pair = [f for f in of_kind(after, "differing-hypotheses")
                    if names(f) == ["Alpha.keeps_excluded", "Alpha.same_words_same_objects"]]
            self.assertEqual(len(pair), 1)
            # a finding that stays and involves the changed file's commit keeps its id; one that does not involve the
            # changed statement keeps every byte
            untouched = [f for f in after if f["kind"] == "copied-definition"][0]
            self.assertEqual(untouched, b[untouched["id"]])
        finally:
            fx.close()

    def test_a_changed_definition_keeps_ids_and_changes_grounds(self):
        fx, c1, records = base_fixture()
        try:
            fx.snapshot(records)
            _, _, before, _ = fx.run()
            fx.commit({"Research/Gamma/Core.lean": GAMMA.replace("n = 7", "n = 8")})
            _, _, after, _ = fx.run()
            b, a = {f["id"]: f for f in before}, {f["id"]: f for f in after}
            self.assertEqual(set(a), set(b))
            changed = sorted(i for i in a if a[i] != b[i])
            self.assertEqual([a[i]["kind"] for i in changed], ["same-name-different-definition"])
            self.assertNotEqual(a[changed[0]]["grounds_digest"], b[changed[0]]["grounds_digest"])
        finally:
            fx.close()


class Recoveries(unittest.TestCase):
    def test_a_recovery_is_verified_identity_only_with_its_check_and_fresh_facts(self):
        fx, c1, records = base_fixture()
        try:
            text = RECOVERS % (c1, c1)
            path = "CascadeMemory/Corpus/Demo/Recovers.lean"
            facts = {"subject": "demo", "digest": "feedfacefeedface", "sources": {
                path: hashlib.sha256(text.encode()).hexdigest()}, "decls": [
                {"name": "Corpus.Demo.Recovers.alpha_keeps_excluded", "module": "CascadeMemory.Corpus.Demo.Recovers",
                 "signature": "Corpus.Demo.Recovers.alpha_keeps_excluded {base C D E : Set Nat} : X"},
                {"name": "Alpha.keeps_excluded", "module": "CascadeMemory.Inherited.Alpha",
                 "signature": "Alpha.keeps_excluded {base C D E : Set Nat} : X"}]}
            fx.commit({path: text, "CascadeMemory/subjects/demo/facts.json": json.dumps(facts)})
            fx.snapshot(records)
            _, doc, findings, _ = fx.run()
            rec = {tuple(f["grounds"]["recovers"][:2]): f for f in of_kind(findings, "recovered-statement")}
            good = rec[("Corpus.Demo.Recovers.alpha_keeps_excluded", "Alpha.keeps_excluded")]
            self.assertEqual(good["class"], "identity")
            self.assertIn("SameStatement", good["grounds"]["basis"])
            self.assertTrue(good["grounds"]["facts_signatures_agree"])
            self.assertIn({"type": "subject", "key": "demo"}, good["members"])
            bad = rec[("Corpus.Demo.Recovers.unchecked_claim", "Alpha.viab_succ")]
            self.assertEqual(bad["class"], "conditional")
            self.assertFalse(bad["grounds"]["check_present"])
            # stale facts: the same check is no longer verified identity
            (fx.repo / "CascadeMemory/subjects/demo/facts.json").write_text(
                json.dumps(dict(facts, sources={path: "0" * 64})), encoding="utf-8")
            _, _, findings, _ = fx.run()
            rec = {tuple(f["grounds"]["recovers"][:2]): f for f in of_kind(findings, "recovered-statement")}
            self.assertEqual(rec[("Corpus.Demo.Recovers.alpha_keeps_excluded", "Alpha.keeps_excluded")]["class"],
                             "conditional")
        finally:
            fx.close()


class Sweep(unittest.TestCase):
    def test_sweep_candidates_are_carried_with_fingerprint_and_state(self):
        fx, c1, records = base_fixture()
        try:
            exp = f"experimental:{c1}:Research/Alpha/Core.lean"
            sweep = [
                {"kind": "duplicate", "fingerprint": "fp-dup", "state": "examined", "score": 12,
                 "members": [{"name": "Alpha.keeps_excluded", "corpus": exp, "module": "Research.Alpha.Core",
                              "type": "…"},
                             {"name": "Alpha.same_words_same_objects", "corpus": exp, "module": "Research.Alpha.Core",
                              "type": "…"}], "detail": {"statement_key": "k1"}},
                {"kind": "generalization", "fingerprint": "fp-gen", "state": "new", "score": 8,
                 "members": [{"name": "Beta.twice_positive_of_viable_state", "corpus": exp, "module": "M"},
                             {"name": "Beta.twice_positive_when_large", "corpus": exp, "module": "M"}],
                 "detail": {"general": "Beta.twice_positive_of_viable_state",
                            "specific": "Beta.twice_positive_when_large", "extra_binders_of_specific": ["big"]}},
                {"kind": "repeated_construction", "fingerprint": "fp-rep", "state": "new", "score": 3,
                 "members": [{"name": "Alpha.formed", "corpus": exp, "module": "M"},
                             {"name": "Gamma.Viab", "corpus": exp, "module": "N"}], "detail": {"common_refs": ["x"]}},
                {"kind": "from_the_future", "fingerprint": "fp-new", "members": [], "detail": {}},
            ]
            fx.snapshot(records, sweep=sweep)
            _, doc, findings, _ = fx.run()
            same = [f for f in of_kind(findings, "identical-statement") if "Alpha.keeps_excluded" in names(f)]
            self.assertEqual(len(same), 1)                    # the text finding and the sweep's are one finding
            self.assertEqual(same[0]["grounds"]["sweep"]["fingerprint"], "fp-dup")
            self.assertEqual(same[0]["grounds"]["sweep"]["state"], "examined")
            gen = of_kind(findings, "generalization")[0]
            self.assertEqual((gen["class"], gen["work"]), ("conditional", "specialist"))
            self.assertEqual(gen["grounds"]["sweep"]["extra_binders_of_specific"], ["big"])
            rep = of_kind(findings, "repeated-construction")[0]
            self.assertEqual((rep["class"], rep["work"]), ("similarity", "unexamined"))
            m = {x["name"]: x["value"] for x in doc["measures"]}
            self.assertEqual(m["sweep_candidates_carried"], 3)
            self.assertTrue(any(u["what"].startswith("sweep rows of a kind") and u["count"] == 1
                                for u in doc["unknowns"]))
        finally:
            fx.close()


if __name__ == "__main__":
    unittest.main()

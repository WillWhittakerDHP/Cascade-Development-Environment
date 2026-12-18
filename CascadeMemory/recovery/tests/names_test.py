#!/usr/bin/env python3
"""Tests of the names stage (CE-35, design §13). Synthetic fixture tree only: nothing here reads the repository,
research memory or the server.

    python3 CascadeMemory/recovery/tests/names_test.py"""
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
import common                   # noqa: E402
import names                    # noqa: E402
import names_release as R       # noqa: E402
import names_scan as S          # noqa: E402
import names_table as T         # noqa: E402

RUNBOOK = """# Migration runbook
- **Cascade's versioning**:
| Compatible extension or new capability | Minor |
## Routine 1: Lean or Mathlib publishes a release
   - **Pins outside `VERSIONS.json`.** Find every one, ignoring `COMMISSIONS/`, `RESEARCH/` and `sources/`. Known places: `NATIVE/BENCH`.
## Routine 2: a Cascade candidate
Compare every declaration.
## Routine 3: the Owner adopts a release or build
2. **Deploy** the merged commit with steps 50 52 55 60 67, then e2e.
   - **Research memory.** Records carry `version_flag`.
   - **Library bridges.** List bridges whose `cascade` pin names the old tag.
## Routine 3a: stale workspaces after an adoption
     - **Migrate** continuing work: an existing branch is resumed.
     - **Commission still active:** leave the workspace alone.
## Routine 4: deploying an environment change
Steps.
## Routine 5: the backup drill
Weekly.
## Routine 6: watching upstream
Weekly.
## Routine 7: reconciling
Compare.
"""
AGENT = """# Migration assistant
For every declaration in the release, compare the statement before and after.
"""
MEMPY = '''ADOPTED_ROOTS = {"Cascade", "Organization"}
def review_state(self):
    state = "passage gone" if not s else "current" if self.version(s) == r.get("digest") else "outrun"
def section_digest(self, s):
    parts += [n + ":" + self.meaning.get(n, "absent") for n in v]
def make_facts(sid, args):
    release = (versions.get("cascade") or {}).get("active_release")
    facts = {"build": args.build or os.environ.get("CASCADE_BUILD_ID") or (ordinary or "unknown")}
def affected(base):
    every = bool(changed & {f"{rel}/tools/Facts.lean.in", "VERSIONS.json"})
def verify():
    if new["digest"] == old.get("digest") and new["sources"] == old.get("sources"):
        pass
def bridge():
    p = subprocess.run(["git", "-C", ROOT, "show", f"{sha}:{f}"], capture_output=True)
def begin():
    man = {"base": {"commit": commit, "dirty": dirty, "release": release}}
'''
MEMREADME = """# Mathematical memory: maintained subjects
The tree moved because `Research/` and `RESEARCH/` are one directory on a Mac.
memory.py impact toy thing        what falls and what stands if this goes
carries, beside it, `example : SameStatement (@new) (@Inherited.name) := trivial`.
One revision is open in a tree at a time.
memory.py changes toy --against REV     what changed since a commit: statements, definitions, and statements
                                        that read the same and now mean something else
`facts` prints a digest. The same sources on the same release give the same digest anywhere.
Inherited/<commission>/*.lean  unchanged copies of inherited files, kept so recoveries can be checked
bridges/*.lean                 checks against an inherited tree (memory.py bridge)
"""
ENGINEERING = """# Engineering
- **The card index goes live with any deploy; its reader only with step 60.**
- **Workspaces pin their build at creation.** Do not extend a stale one.
A Lab workspace publishes to lab/<workspace>; ask lab_status. The server is api.cascadelab.dev.
"""
PHASE_C = """# Phase C
The status says whether the replacement keeps it, rewords it, moves it, changes its meaning or drops it.
Write down what changed, which callers are broken, what each needs. Adoption is the Owner's.
A release check of a probe keeps, beside its receipt, the patch from the release tag to the tree it built.
The cards are in the working edition (store="edition:<name>"); the deck still works.
"""
SKILL = """# Phase C consolidator
Ask `trace_dependencies(name, direction="used_by", experimental=true)` before changing one.
"""
APP = '''"""Cascade Lab gateway."""
@mcp.tool(annotations=RO)
def lab_status() -> dict:
    return {}
@mcp.tool()
async def lab(args: list) -> dict:
    return {}
@mcp.tool()
def research_on(concept: str) -> dict:
    return {}
@mcp.tool()
def library_search(q: str) -> dict:
    return {}
@mcp.tool()
def atlas_info() -> dict:
    return {"url": "https://cascadelab.dev/atlas/e/abc/"}
'''
VERSIONS = {"schema": "CASCADE-ENV-VERSIONS-2",
            "foundations": {"9.9.9": {"source_commit": "a" * 40, "native_manifest_sha256": "b" * 64,
                                      "runtime": {"lock": "CascadeRuntime/locks/9.9.9.json",
                                                  "release": {"repository": "X/Cascade-Development-Environment", "tag": "cascade-9.9.9-foundation-1"}}}},
            "lab": {"path": "CascadeLab", "version": "0.1.0"}, "runtime": {"path": "CascadeRuntime", "version": "0.2.0"},
            "cascade": {"active_release": "9.9.9",
                        "releases": {"9.9.9": {"status": "adopted", "source": "9.9.9", "tag": "v9.9.9", "repository": "X/Cascade",
                                               "builds": ["9.9.9+lean4.0.0"], "ordinary_build": "9.9.9+lean4.0.0"}},
                        "builds": {"9.9.9+lean4.0.0": {"release": "9.9.9", "toolchain": "lean4.0.0", "status": "verified"}}}}
FACTS = {"subject": "toy", "release": "9.9.9", "build": "9.9.9+lean4.0.0", "digest": "d1",
         "decls": [{"name": "Corpus.Toy.thing", "module": "CascadeMemory.Corpus.Toy.Core", "origin": "subject", "refs": ["Cascade.Support.Excludes"]},
                   {"name": "Cascade.Support.Excludes", "module": "Cascade.Support", "origin": "outside", "refs": []},
                   {"name": "Organization.Lift.every", "module": "Organization.Lift", "origin": "outside", "refs": []}]}

FILES = {
    "VERSIONS.json": json.dumps(VERSIONS, indent=1),
    "README.md": "# Toy\nCascade 9.9.9 is adopted. CascadeLab runs instruments; research memory holds the cards.\n",
    "ENGINEERING.md": ENGINEERING,
    ".mcp.json": '{"mcpServers": {"Cascade_Lab": {"url": "x"}}}\n',
    ".github/workflows/memory.yml": "on:\n  pull_request:\n    paths:\n      - 'CascadeMemory/**'\n      - 'VERSIONS.json'\n",
    ".claude/specialists/MIGRATION_RUNBOOK.md": RUNBOOK,
    ".claude/agents/cascade-migration-assistant.md": AGENT,
    ".claude/specialists/SUBJECTS.md": "| A change to the adopted foundation | A probe. The corpus stays on the adopted release. |\n",
    ".claude/skills/phase-c-consolidator/SKILL.md": SKILL,
    "GUIDANCE/PHASE_C.md": PHASE_C,
    "scripts/cascade_versions.py": 'LIVE_DOCS = ["README.md"]\n',
    "scripts/run.sh": "#!/bin/sh\nexec CascadeLab/bin/cascadelab toy determine x.json\n",
    "CascadeLab/VERSION": "CascadeLab 0.1.0\n",
    "CascadeLab/cascadelab/cli.py": 'import cascadelab\nfrom cascadelab import toybox\n"""The Toy Box and implementation trials."""\n',
    "CascadeLab/receipts/9.9.9+lean4.0.0/r-CascadeLab-0.1.0-full.json": '{"lab": "CascadeLab-0.1.0", "build": "9.9.9+lean4.0.0"}\n',
    "CascadeLab/tests/run_tests.py": 'BUILD = "9.9.9+lean4.0.0"\n',
    "CascadeRuntime/locks/9.9.9.json": '{"cascade": "9.9.9"}\n',
    "COMMISSIONS/X-01/RETURN.md": "CascadeLab and CascadeResearch were used; CascadeLibrary too. Cascade 9.9.9.\n",
    "RESEARCH/records/R-1.md": "An early record in RESEARCH/ about CascadeLab.\n",
    "sources/N/readme.txt": "Cascade.Support in the source of N.\n",
    "sources/N/blob.zip": b"PK\x00\x00binary",
    "CascadeMemory/README.md": MEMREADME,
    "CascadeMemory/memory.py": MEMPY,
    "CascadeMemory/tools/Facts.lean.in": "  let body := match ci with\n    | .defnInfo d => some d.value.hash\n",
    "CascadeMemory/Corpus/Toy/Core.lean": "import Cascade.Support\nimport CascadeMemory.Corpus.Toy.Other\nnamespace Corpus.Toy\n/-- recovers: Cascade.Support.x @ adopted:9.9.9 -/\ntheorem thing : True := trivial\n/-- recovers: Z001.y @ exp:abc -/\nend Corpus.Toy\n",
    "CascadeMemory/Corpus/Toy/Other.lean": "import Organization.Lift\nnamespace Corpus.Toy\nend Corpus.Toy\n",
    "CascadeMemory/Inherited/Z001/Old.lean": "import Cascade.Support\nnamespace Z001\nend Z001\n",
    "CascadeMemory/subjects/toy/facts.json": json.dumps(FACTS),
    "CascadeMemory/subjects/toy/subject.json": json.dumps({"title": "Toy", "bridges": [{"name": "b", "file": "CascadeMemory/bridges/B.lean"}]}),
    "CascadeMemory/subjects/toy/reviews.json": json.dumps({"reviews": [{"section": "a"}, {"section": "b"}]}),
    "CascadeMemory/subjects/toy/views/mathematics.md": "research corpus · CascadeMemory.Corpus.Toy.Core\n",
    "CascadeMemory/subjects/cards.json": json.dumps({"format": "MEMORY-CARDS-1", "cards": {"aaaa1111": {}}, "subjects": {"toy": "Toy"}}),
    "CascadeMemory/recovery/names_table.py": "CascadeLab CascadeResearch MemoryDeck CascadeDev ToolBox Laboratory Bench CascadeLibrary\n",
    "CascadeServer/gateway/cascade_gateway/app.py": APP,
    "CascadeServer/gateway/cascade_gateway/maintained.py": 'INDEX = "CascadeMemory/subjects/cards.json"\n',
    "CascadeServer/sbin/cascade-job": '#!/usr/bin/env python3\nargs = ["--setenv", "CASCADE_BUILD_ID", ident["build_id"]]\n',
    "CascadeServer/deploy/files/cascade-research.service": "[Service]\nUser=cascade-research\n",
    "CascadeServer/research/cascade_research_service.py": '# CascadeResearch service: ANSWERED-FROM-DECK | deck open\n',
    "CascadeServer/tests/deps_check.py": 'X = {"name": "Cascade.Support.Excludes"}\n',
    "Lessons/README.md": "Lessons are served at https://cascadelab.dev with the card atlas at /atlas/ and a slide deck at /slides/.\n",
    "Lessons/index.html": "<html><head><title>Toy lessons</title></head><body>cascade-lessons</body></html>\n",
    "Lessons/toy/lesson.json": json.dumps({"teaches": {"foundation": "9.9.9"}}),
}
ATLAS = {"Atlas/app/index.html": "<title>Toy Atlas</title>\n", "Atlas/lessons/one/lesson.json": "{}\n"}
FOUNDATION = {
    "NATIVE/LEAN/lakefile.toml": '# Cascade, with the public entry `Cascade.Public`.\nname = "cascade"\n\n[[lean_lib]]\nname = "Cascade"\nroots = ["Cascade.Public"]\nglobs = ["Cascade.+"]\n\n[[lean_lib]]\nname = "Organization"\nglobs = ["Organization.+"]\n',
    "NATIVE/LEAN/Cascade/Public.lean": "import Cascade.Support\n",
    "NATIVE/LEAN/Cascade/Support.lean": "import Mathlib.Order.Basic\n",
    "NATIVE/LEAN/Cascade/Hidden.lean": "-- reached by nothing\n",
    "NATIVE/LEAN/Organization/Lift.lean": "-- not imported by the public entry\n",
    "NATIVE/BENCH/Bench.lean": "-- a benchmark\n",
}
RECORDS = [{"id": "aaaa1111", "revision": "r1", "title": "A card", "body": "Uses CascadeLab at lab/a001.", "citations": [], "current": True, "read": "ok"},
           {"id": "bbbb2222", "revision": "r1", "title": "Old", "body": "CascadeLab again.", "citations": [], "current": False, "read": "ok"},
           {"id": "cccc3333", "revision": "r1", "title": "Unread", "current": True, "read": "unread:timeout"}]


def write_tree(root, files):
    for rel, content in files.items():
        p = pathlib.Path(root, rel)
        p.parent.mkdir(parents=True, exist_ok=True)
        if isinstance(content, bytes):
            p.write_bytes(content)
        else:
            p.write_text(content, encoding="utf-8")


def by_key(findings):
    return {(f["kind"], f["members"][-1]["key"] if f["kind"] not in ("runbook-coverage", "release-presentation") else f["kind"]): f
            for f in findings}


class Fixture(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.mkdtemp(prefix="names-test-")
        self.root = os.path.join(self.tmp, "repo")
        self.atlas = os.path.join(self.tmp, "atlas")
        self.found = os.path.join(self.tmp, "9.9.9-bbbbbbbbbbbbbbbb")
        write_tree(self.root, FILES)
        write_tree(self.atlas, ATLAS)
        write_tree(self.found, FOUNDATION)
        self._env = os.environ.get("CASCADE_RECOVERY_DATA")
        os.environ["CASCADE_RECOVERY_DATA"] = os.path.join(self.tmp, "data")

    def tearDown(self):
        if self._env is None:
            os.environ.pop("CASCADE_RECOVERY_DATA", None)
        else:
            os.environ["CASCADE_RECOVERY_DATA"] = self._env
        shutil.rmtree(self.tmp, ignore_errors=True)

    def build(self, **kw):
        kw.setdefault("atlas", S.DirTree(self.atlas))
        kw.setdefault("foundation", self.found)
        return names.build(S.DirTree(self.root), **kw)

    def emit(self, out, **kw):
        doc, findings = self.build(**kw)
        common.write_json(pathlib.Path(out) / "names.json", doc)
        common.write_jsonl(pathlib.Path(out) / "findings" / "names.jsonl", findings)
        return doc, findings

    def edit(self, rel, content):
        write_tree(self.root, {rel: content})


class Rerun(Fixture):
    def test_unchanged_rerun_is_byte_identical(self):
        a, b = os.path.join(self.tmp, "a"), os.path.join(self.tmp, "b")
        self.emit(a)
        self.emit(b)
        for rel in ("names.json", "findings/names.jsonl"):
            self.assertEqual(pathlib.Path(a, rel).read_bytes(), pathlib.Path(b, rel).read_bytes(), rel)
        self.assertNotIn("pulled_at", pathlib.Path(a, "names.json").read_text())

    def test_findings_have_the_contract_shape(self):
        doc, findings = self.build()
        self.assertEqual(doc["stage"], "names")
        for key in ("snapshot", "inputs", "measures", "tables", "unknowns"):
            self.assertIn(key, doc)
        for m in doc["measures"]:
            self.assertIn(m["status"], ("measured", "estimate", "unknown"))
            self.assertEqual(m["value"] is None, m["status"] == "unknown", m["name"])
        ids = [f["id"] for f in findings]
        self.assertEqual(len(ids), len(set(ids)))
        for f in findings:
            self.assertEqual(f["stage"], "names")
            self.assertIn(f["class"], ("naming", "release"))
            self.assertIn(f["work"], common.WORK)
            self.assertEqual(f["grounds_digest"], common.grounds_digest(f["grounds"]))
            self.assertTrue(f["summary"] and f["group"] and f["members"])
            for e in f["evidence"]:
                self.assertIn("source", e)
                self.assertLessEqual(len(e.get("excerpt", "")), 200)
        kinds = {f["kind"] for f in findings}
        self.assertLessEqual({"env-name", "name-collision", "release-support-gap", "release-presentation", "public-surface",
                              "version-registry", "runbook-coverage"}, kinds)
        groups = {f["group"] for f in findings}
        for first in (g for g, d in T.DECISIONS.items() if d["first"]):
            self.assertIn(first, groups, "each first §13 decision has a finding group")
        self.assertEqual({r["group"] for r in T.REFERENTS} - set(T.DECISIONS), set())

    def test_git_tree_reads_the_commit_and_not_uncommitted_edits(self):
        if shutil.which("git") is None:
            self.skipTest("git is not installed")
        git = ["git", "-C", self.root, "-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "commit.gpgsign=false"]
        subprocess.run(git + ["init", "-q"], check=True)
        subprocess.run(git + ["add", "-A"], check=True)
        subprocess.run(git + ["commit", "-q", "-m", "fixture"], check=True)
        a, b = os.path.join(self.tmp, "ga"), os.path.join(self.tmp, "gb")
        args = ["--repo", self.root, "--atlas", "none", "--design", "none", "--foundation", self.found]
        with open(os.devnull, "w") as null:
            old, sys.stdout = sys.stdout, null
            try:
                self.assertEqual(names.main(args + ["--out", a]), 0)
                self.edit("scripts/uncommitted.sh", "MemoryDeck CascadeLab\n")
                self.edit("README.md", "edited and not committed: MemoryDeck\n")
                self.assertEqual(names.main(args + ["--out", b]), 0)
            finally:
                sys.stdout = old
        for rel in ("names.json", "findings/names.jsonl"):
            self.assertEqual(pathlib.Path(a, rel).read_bytes(), pathlib.Path(b, rel).read_bytes(), rel)
        doc = json.loads(pathlib.Path(a, "names.json").read_text())
        self.assertRegex(doc["inputs"]["repository"], r"^[0-9a-f]{40}$")
        self.assertEqual(doc["inputs"]["atlas"], "unread")
        self.assertTrue(any("atlas" in u["what"] for u in doc["unknowns"]))

    def test_without_a_snapshot_the_default_is_a_repo_directory(self):
        if shutil.which("git") is None:
            self.skipTest("git is not installed")
        git = ["git", "-C", self.root, "-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "commit.gpgsign=false"]
        for cmd in (["init", "-q"], ["add", "-A"], ["commit", "-q", "-m", "fixture"]):
            subprocess.run(git + cmd, check=True)
        import io
        buf, old = io.StringIO(), sys.stdout
        sys.stdout = buf
        try:
            names.main(["--repo", self.root, "--atlas", "none", "--design", "none", "--foundation", "none"])
        finally:
            sys.stdout = old
        self.assertIn("no snapshot of research memory yet", buf.getvalue())
        made = list(pathlib.Path(self.tmp, "data", "map").glob("_repo-*/names.json"))
        self.assertEqual(len(made), 1)


class Grounds(Fixture):
    def changed(self, before, after):
        a, b = by_key(before), by_key(after)
        self.assertEqual(set(a), set(b), "the same findings, by kind and member")
        return sorted(k for k in a if a[k]["grounds_digest"] != b[k]["grounds_digest"])

    def test_a_name_added_to_one_file_changes_only_that_names_finding(self):
        _, before = self.build()
        self.edit(".github/workflows/extra.yml", "run: echo CascadeLibrary\n")      # a consumer of a kind it did not have
        _, after = self.build()
        self.assertEqual(self.changed(before, after), [("env-name", "referent:library")])
        f = by_key(after)[("env-name", "referent:library")]
        self.assertIn("ci|live", f["grounds"]["names"]["lib.cascadelibrary"]["consumers"])
        self.assertEqual(by_key(before)[("env-name", "referent:library")]["id"], f["id"], "the finding keeps its id")

    def test_one_more_mention_where_the_name_already_is_changes_reach_not_grounds(self):
        _, before = self.build()
        self.edit("README.md", FILES["README.md"] + "CascadeLab again, and CascadeLab once more.\n")
        _, after = self.build()
        self.assertEqual(self.changed(before, after), [])
        k = ("env-name", "referent:laboratory")
        self.assertEqual(by_key(after)[k]["reach"]["occurrences_live"], by_key(before)[k]["reach"]["occurrences_live"] + 2)

    def test_a_proposed_name_appearing_reopens_its_referent_and_the_words_it_shares(self):
        _, before = self.build()
        self.assertIn("none of", next(m for m in self.build()[0]["measures"] if m["name"].startswith("proposed names"))["note"])
        self.edit("GUIDANCE/NEW.md", "MemoryDeck is the new name.\n")
        doc, after = self.build()
        self.assertEqual(self.changed(before, after),
                         [("env-name", "referent:research-store"), ("name-collision", "word:deck"), ("name-collision", "word:memory")])
        self.assertEqual(next(m for m in doc["measures"] if m["name"].startswith("proposed names"))["value"], 1)

    def test_a_changed_premise_reopens_only_its_gap(self):
        _, before = self.build()
        self.edit("ENGINEERING.md", ENGINEERING.replace("**Workspaces pin their build at creation.**", "Workspaces follow the active build."))
        _, after = self.build()
        self.assertEqual(self.changed(before, after), [("release-support-gap", "release-gap:workspaces-pinned-build")])
        g = by_key(after)[("release-support-gap", "release-gap:workspaces-pinned-build")]
        self.assertEqual((g["status"], g["work"]), ("re-examine", "unexamined"))
        self.assertNotIn("at_risk", g)

    def test_a_runbook_that_names_the_corpus_reopens_every_gap(self):
        _, before = self.build()
        self.assertTrue(all(f["status"] == "stands" for f in before if f["kind"] == "release-support-gap"))
        self.edit(".claude/specialists/MIGRATION_RUNBOOK.md", RUNBOOK.replace("Compare.", "Compare. Run `memory.py verify all` for CascadeMemory."))
        doc, after = self.build()
        gaps = [f for f in after if f["kind"] == "release-support-gap"]
        self.assertEqual(len(gaps), 5)
        self.assertTrue(all(f["status"] == "re-examine" for f in gaps))
        row = next(r for r in next(t for t in doc["tables"] if t["id"] == "routines")["rows"] if r[0] == "RECONCILE")
        self.assertEqual(row[4], 2)

    def test_a_missing_file_is_unresolved_never_a_standing_gap(self):
        os.remove(os.path.join(self.root, "CascadeServer/gateway/cascade_gateway/maintained.py"))
        doc, after = self.build()
        g = by_key(after)[("release-support-gap", "release-gap:cards-json-deployed-commit")]
        self.assertEqual(g["status"], "unresolved")
        self.assertIn("nothing is concluded", g["summary"])
        self.assertTrue(any("cards-json-deployed-commit" in u["what"] for u in doc["unknowns"]))


class Consumers(Fixture):
    def test_historical_paths_are_classed_immutable(self):
        for path in ("COMMISSIONS/B3-A01/ADOPTION.md", "RESEARCH/records/R-1.md", "sources/N/x.lean",
                     "CascadeLab/receipts/1.0.1+lean4.36.0/x.json", "CascadeLab/contracts/snapshots/a.json",
                     "CascadeRuntime/locks/1.0.1.json", "CascadeRuntime/RUNTIME_LOCK.json", "CascadeMemory/Inherited/A001/X.lean",
                     "CascadeMemory/subjects/matching/seed.json", "CascadeLab/CHANGES.md", "CascadeServer/MIGRATION_4.36.md",
                     "CascadeServer/proposals/mathematical-memory/DESIGN.md"):
            cat, standing, why = S.classify(path)
            self.assertEqual(standing, "immutable", path)
            self.assertTrue(why, f"{path}: an immutable class says why")
        for path, cat, standing in (("CascadeMemory/subjects/matching/views/lists.md", "generated-view", "generated"),
                                    ("CascadeMemory/subjects/cards.json", "generated-view", "generated"),
                                    (".github/workflows/memory.yml", "ci", "live"), ("CascadeServer/deploy/60-services.sh", "deploy", "live"),
                                    ("VERSIONS.json", "registry", "live"), (".claude/agents/cascade-critic.md", "agents", "live"),
                                    ("CascadeMemory/Corpus/Matching/Pairs.lean", "lean", "live"), ("scripts/foundation.py", "registry", "live"),
                                    ("CascadeLab/cascadelab/cli.py", "python", "live"), ("ENGINEERING.md", "guidance", "live")):
            self.assertEqual(S.classify(path)[:2], (cat, standing), path)

    def test_history_is_counted_apart_and_never_as_work_to_edit(self):
        doc, findings = self.build()
        rows = {r[0]: r for r in next(t for t in doc["tables"] if t["id"] == "names")["rows"]}
        lab = rows["lab.cascadelab"]
        cols = next(t for t in doc["tables"] if t["id"] == "names")["columns"]
        imm = lab[cols.index("immutable")]
        cons = {(r[1], r[2]): r[3] for r in next(t for t in doc["tables"] if t["id"] == "consumers")["rows"] if r[0] == "lab.cascadelab"}
        kept = {k: v for k, v in cons.items() if k[1] == "immutable"}
        self.assertEqual(kept, {("history:commissions", "immutable"): 1, ("history:register", "immutable"): 1,
                                ("receipt", "immutable"): 1, ("path", "immutable"): 1},
                         "COMMISSIONS, RESEARCH and the receipt each name CascadeLab once in their text, and the receipt "
                         "is kept at a path under CascadeLab/")
        self.assertEqual(imm, 4, "the immutable column is every place that keeps the spelling: three texts and one path")
        self.assertEqual(lab[cols.index("paths")], cons[("path", "live")], "paths to move are the live ones only")
        self.edit("COMMISSIONS/X-01/MORE.md", "CascadeLab CascadeLab CascadeLab\n")
        doc2, findings2 = self.build()
        lab2 = {r[0]: r for r in next(t for t in doc2["tables"] if t["id"] == "names")["rows"]}["lab.cascadelab"]
        self.assertEqual(lab2[cols.index("immutable")], imm + 3)
        for col in ("live: breaks if missed", "live: prose", "live files to edit", "paths"):
            self.assertEqual(lab2[cols.index(col)], lab[cols.index(col)], col)
        f = by_key(findings2)[("env-name", "referent:laboratory")]
        self.assertIn("must still resolve", f["at_risk"])

    def test_categories_separate_imports_paths_and_generated_views(self):
        doc, _ = self.build()
        cons = {(r[0], r[1], r[2]): r[3] for r in next(t for t in doc["tables"] if t["id"] == "consumers")["rows"]}
        self.assertEqual(cons[("maint.lean-modules", "lean:import", "live")], 1)
        self.assertEqual(cons[("maint.corpus-namespace", "lean:namespace", "live")], 4)
        self.assertEqual(cons[("lab.python", "python:import", "live")], 2)
        self.assertEqual(cons[("maint.lean-modules", "generated-view", "generated")], 1 + 1)   # the view and facts.json
        self.assertGreaterEqual(cons[("maint.cascadememory", "path", "live")], 6)
        self.assertEqual(cons[("lab.cascadelab", "path", "immutable")], 1)                     # the receipt's file name
        self.assertEqual(cons[("store.service", "deploy", "live")], 1)
        self.assertIn(("site.atlas-cap", "path", "live"), cons)                               # the atlas branch's tree

    def test_the_recovery_map_itself_is_not_a_consumer(self):
        doc, _ = self.build()
        rows = {r[0]: r for r in next(t for t in doc["tables"] if t["id"] == "names")["rows"]}
        for nid in ("env.cascadedev", "lab.toolbox", "lab.laboratory", "store.memorydeck"):
            self.assertEqual(rows[nid][4:9], [0, 0, 0, 0, 0], nid)
        self.assertIn("1 under CascadeMemory/recovery/ left out", doc["measures"][0]["note"])

    def test_binary_files_are_counted_unread(self):
        doc, _ = self.build()
        self.assertTrue(any(u["why"] == "binary" and u["count"] == 1 for u in doc["unknowns"]))

    def test_tools_are_found_from_registrations(self):
        tools = S.discover_tools(S.DirTree(self.root))
        self.assertEqual(sorted(tools), ["atlas_info", "lab", "lab_status", "library_search", "research_on"])
        fam = S.tool_families(tools)
        self.assertEqual(fam["lab"], ["lab"])
        self.assertEqual(fam["lab_"], ["lab_status"])
        self.assertEqual({r[0] for r in S.tool_names(fam)}, {"tools.atlas", "tools.library", "tools.research"})

    def test_site_titles_are_what_a_reader_sees(self):
        doc, findings = self.build()
        titles = {r[0] for r in next(t for t in doc["tables"] if t["id"] == "site-titles")["rows"]}
        self.assertEqual(titles, {"Toy lessons", "Toy Atlas"})
        site = by_key(findings)[("env-name", "referent:site")]
        self.assertTrue(any(e["what"] == "page title a reader sees" for e in site["evidence"]))
        # a title in a test's fixture is no page, and a template's placeholder is not a label readers meet
        self.edit("CascadeServer/tests/atlas_test.py", 'PAGE = "<title>Fixture atlas</title>"\n')
        self.edit("scripts/page.py", 'TEMPLATE = "<title>__TITLE__</title>"\n')
        doc2, _ = self.build()
        titles2 = {r[0] for r in next(t for t in doc2["tables"] if t["id"] == "site-titles")["rows"]}
        self.assertEqual(titles2, titles | {"__TITLE__"})
        cost = next(r[4] for r in next(t for t in doc2["tables"] if t["id"] == "decisions")["rows"] if r[3].startswith("Neither"))
        self.assertIn("Toy lessons", cost)
        self.assertNotIn("__TITLE__", cost)
        self.assertNotIn("Fixture atlas", cost)

    def test_records_are_counted_when_a_snapshot_gives_them(self):
        doc, findings = self.build(records=RECORDS)
        rows = {r[0]: r for r in next(t for t in doc["tables"] if t["id"] == "names")["rows"]}
        self.assertEqual(rows["lab.cascadelab"][-1], 1, "one current record names CascadeLab; the other is not current")
        self.assertEqual(rows["srv.lab-branches"][-1], 1)
        self.assertEqual(by_key(findings)[("env-name", "referent:laboratory")]["reach"]["cards"], 1)
        self.assertTrue(any("not read at the snapshot" in u["what"] and u["count"] == 1 for u in doc["unknowns"]))
        doc0, findings0 = self.build()
        self.assertNotIn("cards", by_key(findings0)[("env-name", "referent:laboratory")]["reach"])
        self.assertTrue(any("no snapshot" in u["why"] for u in doc0["unknowns"]))
        self.assertEqual([f["grounds_digest"] for f in findings], [f["grounds_digest"] for f in findings0],
                         "records change reach, not grounds")


class Collisions(Fixture):
    def words(self, findings):
        return {f["members"][0]["key"] for f in findings if f["kind"] == "name-collision"}

    def senses(self, doc, word):
        t = next(t for t in doc["tables"] if t["id"] == "collisions")
        c = t["columns"]
        return {r[c.index("sense")]: (r[c.index("counts as")], r[c.index("occurrences")]) for r in t["rows"] if r[0] == word}

    def test_a_collision_needs_two_senses_found(self):
        doc, findings = self.build()
        words = self.words(findings)
        self.assertIn("word:Lab", words)
        self.assertIn("word:Atlas / Lessons", words)
        self.assertIn("word:bridge", words, "the runbook's library bridges and the corpus's own are both in the fixture")
        self.assertIn("word:runtime", words, "the package and a foundation's lock are both in the fixture's registry")
        lab = by_key(findings)[("name-collision", "word:Lab")]
        self.assertGreaterEqual(lab["reach"]["senses"], 3)
        self.assertIn("example", lab)
        self.assertTrue(any("registers 5 tools" in e["what"] for e in lab["evidence"]))
        # one sense left and nothing proposed: examined, shown in the table, and not a finding
        self.edit(".claude/specialists/MIGRATION_RUNBOOK.md", RUNBOOK.replace("**Library bridges.** List bridges whose `cascade` pin", "**Library.** List what"))
        doc1, findings1 = self.build()
        got = self.senses(doc1, "bridge")
        self.assertEqual(sorted(n > 0 for _, n in got.values()), [False, False, True], got)
        self.assertNotIn("word:bridge", self.words(findings1))
        self.assertEqual(words - self.words(findings1), {"word:bridge"}, "and no other word is affected")
        m = lambda d: next(x for x in d["measures"] if x["name"] == "words found naming more than one thing")["value"]
        self.assertEqual(m(doc1), m(doc) - 1)

    def test_context_is_evidence_and_never_a_sense(self):
        doc, findings = self.build()
        got = self.senses(doc, "Lab")
        self.assertEqual(got["prose that does not say which (the Lab)"][0], "context")
        lab = by_key(findings)[("name-collision", "word:Lab")]
        self.assertEqual(lab["reach"]["senses"], sum(1 for role, n in got.values() if role == "sense" and n))
        self.assertNotIn("prose that does not say which", lab["summary"])
        # the thing a proposed name would name is in the tree; the word is not used for it, so it is no second sense
        trials = "implementation trials, the thing the name is proposed for"
        self.assertEqual(self.senses(doc, "Bench")[trials], ("context", 1))
        bench = by_key(findings)[("name-collision", "word:Bench")]
        self.assertIn("Bench names 2 different things", bench["summary"])
        self.assertEqual((bench["reach"]["senses"], bench["reach"]["proposed"]), (1, 1))

    def test_a_proposed_word_already_taken_is_a_collision(self):
        _, findings = self.build()
        bench = by_key(findings)[("name-collision", "word:Bench")]
        self.assertTrue(bench["grounds"]["senses"]["Bench as the name of track 2"]["proposed"])
        self.assertTrue(any("NATIVE/BENCH" in (e.get("excerpt") or "") for e in bench["evidence"]))
        self.assertTrue(any("§13 was not read here" in e["what"] for e in bench["evidence"]), "the fixture gives no design")
        # a proposal with nothing in the tree under the word is one thing, not two
        self.edit(".claude/specialists/MIGRATION_RUNBOOK.md", RUNBOOK.replace("`NATIVE/BENCH`", "`NATIVE/OTHER`"))
        self.assertNotIn("word:Bench", self.words(self.build()[1]))

    def test_a_proposal_counts_only_while_the_design_says_it(self):
        says = "## 13. Naming\n| Facilities | **Laboratory** | **ToolBox** for track 1 and **Bench** for track 2 (trials). |\n## 14. Next\n**MemoryDeck**\n"
        doc, findings = self.build(design_text=says, design_pin="d" * 40)
        bench = by_key(findings)[("name-collision", "word:Bench")]
        e = next(e for e in bench["evidence"] if e["what"].startswith("Bench as the name of track 2"))
        self.assertTrue(e["source"].endswith("@ " + "d" * 40))
        self.assertIn("**Bench** for track 2", e["excerpt"])
        self.assertNotIn("not read here", e["what"])
        # §13 no longer proposes it: the benchmark package alone is one thing, and the dropped proposal is an unknown
        doc2, findings2 = self.build(design_text=says.replace("**Bench** for track 2", "**Trials** for track 2"), design_pin="e" * 40)
        self.assertNotIn("word:Bench", self.words(findings2))
        self.assertEqual(self.senses(doc2, "Bench")["Bench as the name of track 2"][0], "proposal not found in §13")
        self.assertTrue(any(u["what"].startswith("the proposed sense of Bench") for u in doc2["unknowns"]))
        # MemoryDeck stands outside §13 in this design, so it is no proposal either; memory still has two senses found
        self.assertIn("word:memory", self.words(findings2))
        self.assertIsNone(by_key(findings2)[("name-collision", "word:memory")]["grounds"]["senses"]["MemoryDeck"]["proposed"])

    def test_the_case_collision_cites_the_file_that_records_it(self):
        doc, findings = self.build()
        f = by_key(findings)[("name-collision", "word:Research / RESEARCH / research")]
        self.assertTrue(any("one directory on a Mac" in (e.get("excerpt") or "") for e in f["evidence"]))
        self.assertEqual(f["reach"]["senses"], 2, "RESEARCH/ and Research/ are both written in the fixture; the service path and the branches are not")
        self.assertIn("RESEARCH/", f["example"])
        self.assertIn("Research/", f["example"])
        # without the second spelling anywhere, the register alone is no collision
        self.edit("CascadeMemory/README.md", MEMREADME.replace("`Research/` and `RESEARCH/` are", "two spellings of `RESEARCH/` are"))
        self.assertNotIn("word:Research / RESEARCH / research", self.words(self.build()[1]))


class Release(Fixture):
    def test_registry_and_hand_kept_pins(self):
        doc, findings = self.build()
        self.assertEqual(doc["registry"]["active_release"], "9.9.9")
        self.assertEqual(doc["registry"]["ordinary_build"], "9.9.9+lean4.0.0")
        self.assertEqual(doc["registry"]["lab_version_file"], "CascadeLab 0.1.0")
        hand = {r[0]["file"] for r in next(t for t in doc["tables"] if t["id"] == "hand-kept-pins")["rows"]}
        self.assertIn("CascadeLab/tests/run_tests.py", hand)
        self.assertIn("Lessons/toy/lesson.json", hand)
        self.assertIn("CascadeMemory/Corpus/Toy/Core.lean", hand)        # the recovery pinned adopted:9.9.9
        for kept_elsewhere in ("README.md", "VERSIONS.json", "COMMISSIONS/X-01/RETURN.md", "CascadeMemory/subjects/toy/facts.json",
                               "CascadeRuntime/locks/9.9.9.json"):
            self.assertNotIn(kept_elsewhere, hand)
        reg = by_key(findings)[("version-registry", "VERSIONS.json")]
        self.assertIn("no release move is open", reg["summary"])

    def test_public_surface_from_facts_imports_and_the_foundation(self):
        doc, findings = self.build()
        f = by_key(findings)[("public-surface", "release:public-surface")]
        self.assertEqual(f["reach"]["decls"], 2)
        self.assertEqual(f["grounds"]["modules_used"], ["Cascade.Support", "Organization.Lift"])
        self.assertEqual(f["grounds"]["public_roots"], ["Cascade.Public"])
        self.assertEqual(f["grounds"]["used_outside_public"], ["Organization.Lift"])
        self.assertEqual(f["grounds"]["recovers_pins"], ["adopted:9.9.9", "exp"])
        self.assertIn("1 of the 2 the corpus uses", f["summary"])
        self.assertEqual(len(f["options"]), 3)

    def test_without_the_foundation_the_public_entry_is_unknown(self):
        doc, findings = self.build(foundation=None)
        f = by_key(findings)[("public-surface", "release:public-surface")]
        self.assertIsNone(f["grounds"]["public_roots"])
        m = next(m for m in doc["measures"] if m["name"].startswith("adopted modules the corpus uses"))
        self.assertEqual((m["value"], m["status"]), (None, "unknown"))
        self.assertTrue(any("foundation" in u["what"] for u in doc["unknowns"]))

    def test_presentation_lists_what_exists_and_what_is_missing(self):
        doc, findings = self.build()
        f = by_key(findings)[("release-presentation", "release-presentation")]
        self.assertEqual(f["status"], "stands")
        self.assertEqual(f["needs"], ["release:public-interface"])
        self.assertEqual(f["reach"]["elements"], 7)
        self.edit("GUIDANCE/PHASE_C.md", PHASE_C + "C makes a release recommendation: patch, minor or breaking.\n")
        _, after = self.build()
        g = by_key(after)[("release-presentation", "release-presentation")]
        self.assertEqual((g["status"], g["work"]), ("re-examine", "unexamined"))

    def test_routines_are_located_and_none_names_the_corpus(self):
        doc, _ = self.build()
        rows = next(t for t in doc["tables"] if t["id"] == "routines")["rows"]
        self.assertEqual(sorted(r[0] for r in rows), sorted(r[0] for r in R.ROUTINES))
        self.assertTrue(all(r[4] == 0 for r in rows))
        self.assertTrue(all(isinstance(r[2], dict) for r in rows), "every routine's heading is found")


class Hints(Fixture):
    def test_hints_bound_every_match(self):
        self.assertEqual(S.hints(r"(?i)\bresearch memory\b"), ("research memory",))
        self.assertEqual(S.hints(r"ANSWERED-FROM-DECK|\bdeck open\b"), ("answered-from-deck", "deck open"))
        self.assertEqual(S.hints(r"(?i)(?<![\w.-])cards?(?![\w.-])"), ("card",))
        self.assertEqual(S.hints(r"(?<![\w])(?:research_on|library_search)(?![\w])"), ("library_search", "research_on"))
        self.assertIsNone(S.hints(r"\bToy Box\b|(?<![\w-])[Tt]oy_?[Bb]ox\w*"), "a branch it cannot bound gets no hint")
        self.assertIsNone(S.hints(r"(?!x)x"))
        self.assertIsNone(S.hints(r"ab(?:cd)?"))

    def test_the_prefilter_changes_nothing(self):
        tree, atlas = S.DirTree(self.root), S.DirTree(self.atlas)
        reg = R.registry(R.Files(tree))
        nm = list(T.NAMES) + S.tool_names(S.tool_families(S.discover_tools(tree))) + R.version_names(reg)

        def flat(sc):
            return common.canon({
                "names": {n: {"|".join(k): [c.n, sorted(c.files), c.locs] for k, c in v.items()} for n, v in sc["names"].items()},
                "senses": {"|".join(map(str, k)): {s: [c.n, sorted(c.files), c.locs] for s, c in v.items()} for k, v in sc["senses"].items()},
                "tokens": {k: [v[0], sorted(v[1]), v[2], v[3]] for k, v in sc["tokens"].items()}, "titles": sc["titles"], "files": sc["files"]})
        self.assertEqual(flat(S.scan(tree, nm, atlas=atlas, prefilter=True)), flat(S.scan(tree, nm, atlas=atlas, prefilter=False)))

    def test_every_table_pattern_compiles_and_every_name_has_a_referent(self):
        import re
        refs = {r["id"] for r in T.REFERENTS}
        ids = [n[0] for n in T.NAMES]
        self.assertEqual(len(ids), len(set(ids)))
        for nid, ref, _label, rx, flags in T.NAMES:
            re.compile(rx)
            self.assertIn(ref, refs, nid)
            self.assertLessEqual(set(flags), set("psi"), nid)
        for c in T.COLLISIONS:
            self.assertIn(c["group"], T.DECISIONS)
            for _label, rx, _where, _cite in c["senses"]:
                re.compile(rx)
        for _prefix, ref in T.ASSIGN:
            self.assertIn(ref, refs)


if __name__ == "__main__":
    unittest.main(verbosity=1)

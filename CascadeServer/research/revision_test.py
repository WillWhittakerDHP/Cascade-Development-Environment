"""Mathematical revision identity (CE-37): the digest convention is the release receipts' own, engineering-only changes
do not move it, and an identity that cannot be read says so.
    python3 CascadeServer/research/revision_test.py
"""
import importlib.util, json, os, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
T = Path(tempfile.mkdtemp(prefix="revision-test-"))
vj = T / "VERSIONS.json"
vj.write_text(json.dumps({"cascade": {"active_release": "9.9.9", "releases": {"9.9.9": {
    "source": "9.9.9", "ordinary_build": "9.9.9+lean4.0.0", "repository": "Org/Math"}}},
    "foundations": {"9.9.9": {"source_repository": "Org/Math", "source_commit": "a" * 40}}}))
F = T / "foundations"; (F / "9.9.9+lean4.0.0").mkdir(parents=True)
os.environ.update(CASCADE_RESEARCH_ROOT=str(T / "r"), CASCADE_RESEARCH_SOCKET=str(T / "s.sock"), CASCADE_VERSIONS_JSON=str(vj),
                  CASCADE_FOUNDATIONS_ROOT=str(F), CASCADE_RESEARCH_FORMAT=str(HERE / "FORMAT.md"))
spec = importlib.util.spec_from_file_location("svc", HERE / "cascade_research_service.py")
m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
passed = failed = 0


def ok(c, what, extra=""):
    global passed, failed
    passed, failed = passed + bool(c), failed + (not c)
    print(("PASS " if c else "FAIL ") + what + (f"  [{extra}]" if not c and extra else ""))


tree = T / "tree"
for f, c in [("NATIVE/LEAN/A.lean", "a"), ("NATIVE/LEAN/B/C.lean", "c"), ("NATIVE/LEAN/.lake/x.lean", "n"),
             ("NATIVE/LEAN/.hid/y.lean", "n"), ("CascadeServer/x.py", "e"), ("README.md", "d")]:
    (tree / f).parent.mkdir(parents=True, exist_ok=True); (tree / f).write_text(c)
d1, n1 = m.lean_tree_digest(tree / "NATIVE/LEAN")
ok(n1 == 2, "the population is the .lean files outside .lake and dot-directories", n1)
(tree / "CascadeServer/x.py").write_text("changed engineering"); (tree / "README.md").write_text("changed doc")
ok(m.lean_tree_digest(tree / "NATIVE/LEAN") == (d1, 2), "engineering and documentation changes leave the digest alone")
(tree / "NATIVE/LEAN/A.lean").write_text("a2")
ok(m.lean_tree_digest(tree / "NATIVE/LEAN")[0] != d1, "a changed Lean file moves it")
sys.path.insert(0, str(HERE.parent / "gateway"))
try:
    from cascade_gateway import release as RL
    ok(RL.lean_tree_digest(tree / "NATIVE/LEAN") == m.lean_tree_digest(tree / "NATIVE/LEAN"),
       "it equals the release receipts' lean_tree_digest on the same tree")
except ImportError as e:
    ok(False, "the gateway's release module is importable for the parity check", e)

r = m.revision_identity()
ok(r["repository"] == "Org/Math" and r["commit"] == "a" * 40 and r["build"] == "9.9.9+lean4.0.0", "repository, commit and build come from the registry", r)
ok(r["tree_sha256"] is None and any("tree digest unknown" in u for u in r["unavailable"]),
   "no readable build identity: the digest is null and says so, nothing inferred", r)
(F / "9.9.9+lean4.0.0" / "identity.json").write_text(json.dumps({"status": "verified-build", "lean_files": {"count": 2, "tree_sha256": d1}}))
r = m.revision_identity()
ok(r["tree_sha256"] == d1 and r["lean_files"] == 2 and r["unavailable"] == [], "with the build identity: the full identity, nothing unavailable", r)
(F / "9.9.9+lean4.0.0" / "identity.json").write_text(json.dumps({"status": "incompatible", "lean_files": {"count": 2, "tree_sha256": d1}}))
ok(any("incompatible" in u for u in m.revision_identity()["unavailable"]), "a build that is not verified is named")
vj.write_text("not json")
ok(m.revision_identity()["unavailable"] == ["the registry of releases cannot be read"], "an unreadable registry is reported, not guessed")
print(f"\n{passed} passed, {failed} failed  ({T})")
raise SystemExit(1 if failed else 0)

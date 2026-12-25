"""search_theorems over one workspace or one revision (gateway named.py).
    python3 CascadeServer/tests/named_population_test.py
Real Git; the jobs are stand-ins that answer as sync.py trace and elab.py trace-pinned do (their own tests run Lean)."""
import asyncio
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

T = Path(tempfile.mkdtemp(prefix="named-test-"))
REPO = Path(__file__).resolve().parents[2]
os.environ.update(CASCADE_ROOT=str(T), CASCADE_GW_STATE=str(T / "state"), CASCADE_CORPUS_DIR=str(T / "corpus"), CASCADE_REPO_SNAPSHOT=str(REPO),
                  GIT_CONFIG_GLOBAL="/dev/null", GIT_CONFIG_SYSTEM="/dev/null", CASCADE_CHECK_LONG_POLL_SECS="5")
(T / "state/workspaces").mkdir(parents=True)
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
from cascade_gateway import app as A, core as C, edition as ED, inspect as I, named as N, population as PO, research as R, structure as ST, trials as TR  # noqa: E402

passed = failed = 0


def ok(cond, what, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + what + (f"  [{str(extra)[:700]}]" if not cond and extra != "" else ""))


up = T / "up"
subprocess.run(["git", "init", "-qb", "main", str(up)], check=True)


def git(*a, at=up):
    return subprocess.run(["git", "-C", str(at), "-c", "user.name=t", "-c", "user.email=t@example.invalid", *a], check=True, capture_output=True, text=True).stdout.strip()


def commit(files, at=up):
    for p, t in files.items():
        (at / p).parent.mkdir(parents=True, exist_ok=True)
        (at / p).write_text(t)
    git("add", "-A", at=at); git("commit", "-qm", "x", at=at)
    return git("rev-parse", "HEAD", at=at)


pin = commit({"CascadeMemory/Pan/A.lean": "def lid := 1\n", N.TOOLS + "sync.py": "# tool\n"})
C.WS_ROOT, C.MIRROR = T / "ws", T / "mirror.git"
repo, gd = T / "ws/w1/repo", C.ws_gitdir("w1")
repo.parent.mkdir(parents=True); gd.parent.mkdir(parents=True, exist_ok=True)
subprocess.run(["git", "clone", "-q", f"--separate-git-dir={gd}", str(up), str(repo)], check=True)
C.git("w1", "checkout", "-q", "-b", "lab/w1")
D = "COMMISSIONS/B3-A90/"
tip = commit({D + "Helper.lean": "theorem h : True := trivial\n", D + "Main.lean": "import Helper\ntheorem m : True := h\n"}, at=repo)
(repo / "CascadeMemory/Pan/Mine.lean").write_text("def mine := lid\n")
subprocess.run(["git", "clone", "-q", "--mirror", str(up), str(C.MIRROR)], check=True)
git("push", "-q", str(C.MIRROR), "lab/w1", at=repo)
C.atomic_json(C.ws_meta_path("w1"), {"ws": "w1", "branch": "lab/w1", "kind": "research", "commission": "CT-91", "head_at_creation": pin})

BID = "9.9.9-test"


class Idx:
    decls = {"F.C": {"name": "F.C", "kind": "theorem", "module": "Fnd", "type": "∀ x, M.R x x"}}
    _struct_recs = [(("adopted:" + BID, "F.C"), ["A", "d", "M.T", ["@", "M.R", 0, 0]], {"unused": []})]
    struct = ST.StructIndex(_struct_recs)


I.resolve_build = lambda build=None, release=None: ("9.9.9", {"build_id": BID, "name": "9.9.9", "release": "9.9.9"})
I.ref_index = lambda ident: (Idx(), {"state": "served"})
A.CO.for_results = lambda res: None
JOBS = []


def row(name, file):
    return {"record": "decl", "name": name, "kind": "theorem", "module": Path(file).stem, "line": 1, "type": "M.R 0 0", "stree": ["@", "M.R", "z", "z"], "unused": [], "value_refs": []}


async def job(ws, profile, args, stdin=None, timeout=0):
    JOBS.append((ws, args[0]))
    if profile == "elab":
        q = json.loads(stdin)
        bad = "broken" in q["sources"][q["target"]]
        return {"job": "j", "exit": int(bad)}, json.dumps({"ok": False, "error": "it is broken"} if bad else
                                                          {"ok": True, "records": [row("W." + Path(q["target"]).stem, q["target"])]}), ""
    out = repo / ".work/rows.jsonl"
    out.parent.mkdir(exist_ok=True)
    out.write_text("".join(json.dumps({**row("W.mine", f), "file": f, "unit": "research:x", "tier": "research"}) + "\n" for f in args[2:]))
    return {"job": "j", "exit": 0}, "SYNC-RESULT " + json.dumps({"rows": ".work/rows.jsonl", "left_out": []}), ""


C.run_job = job
WHO = [C.Principal("t", "tester", ["lean", "inspect"])]
A.me = lambda: WHO[0]


async def find(population, **k):
    N.AT.set(None)
    try:
        return await A.search_theorems("M.R", match="pattern", population=population, **k)
    except C.GatewayError as e:
        return str(e)


async def main():
    r = await find("workspace:w1")
    names = {x["name"]: x for x in r["results"]}
    ok(set(names) == {"F.C", "W.Main", "W.Helper", "W.mine"}, "a workspace's own Lean, uncommitted too, beside the foundation", r)
    p = r["population"]
    ok(p["name"] == "workspace:w1" and not p["current"] and p["revision"] == tip and p["coverage"]["units"] == 3 and "rest of the corpus" in p["describes"], "labelled as what it is", p)
    ok(names["W.mine"]["corpus"].startswith("workspace:w1:") and names["W.Main"]["file"] == D + "Main.lean", "and so is each row", names)
    n = len(JOBS)
    await find("workspace:w1")
    ok(len(JOBS) == n, "asked again, nothing is compiled again")
    (repo / D / "Helper.lean").write_text("broken\n")
    r = await find("workspace:w1")
    ok("W.Helper" not in {x["name"] for x in r["results"]} and r["population"]["coverage"]["left_out"][0]["first_error"] == "it is broken", "after an edit it is read anew, and what fails is named", r)
    JOBS.clear()
    A.C.STATE.joinpath("expindex").mkdir(exist_ok=True)
    N.EX.ensure_ws = lambda ident: "eng-x"
    r = await find("revision:" + tip[:10])
    ok({x["name"] for x in r["results"]} == {"F.C", "W.Main", "W.Helper"} and {w for w, _ in JOBS} == {"eng-x"}, "a revision: what that commit wrote", r)
    e = T / "corpus/editions/one"
    e.mkdir(parents=True)
    (e / "EDITION.json").write_text(json.dumps({"schema": ED.SCHEMA, "revision": pin}))
    raw = json.dumps({**row("K.kept", "K.lean"), "file": "K.lean", "unit": "research:K", "tier": "research"}) + "\n"
    (e / "population").mkdir()
    (e / "population/structure.jsonl").write_text(raw)
    (e / "population/POPULATION.json").write_text(json.dumps({"schema": PO.SCHEMA, "revision": pin, "foundation": BID,
                                                             "structure": {"file": "structure.jsonl", "sha256": __import__("hashlib").sha256(raw.encode()).hexdigest(), "by_tier": {}}}))
    r = await find("revision:" + pin)
    ok({x["name"] for x in r["results"]} == {"F.C", "K.kept"} and "as asked" in r["population"]["why"], "one whose edition is kept: the corpus itself", r)
    ok("no workspace" in await find("workspace:w2"), "a workspace that is not there")
    WHO[0] = C.Principal("t", "reader", ["inspect"])
    got = await find("workspace:w1")
    ok("lean" in got and "W." not in got, "naming a workspace the caller cannot read is refused", got)
    WHO[0] = C.Principal("t", "tester", ["lean", "inspect"])
    ok("leave build out" in await find("workspace:w1", build="9.9.9"), "a build and a named population do not go together")
    ok("not" in str(await find("workspace:../w1")), "nor is a path a name")
    R._registry = lambda: {"CT-90": "corpus:" + pin, "CT-91": "corpus:" + pin}
    for cid, population, may in (("CT-90", "workspace:w1", False), ("CT-91", "workspace:w1", True), ("CT-90", "revision:" + tip, False), ("CT-90", "revision:" + pin[:9], True)):
        try:
            await TR.gate("search_theorems", {"commission": cid, "match": "pattern", "population": population})
            got = True
        except R.Unrouted:
            got = False
        ok(got == may, f"a trial {'may' if may else 'may not'} name {population[:18]}")
    ED.PIN.set(None)


asyncio.run(main())
print(f"\n{passed} passed, {failed} failed")
sys.exit(bool(failed))

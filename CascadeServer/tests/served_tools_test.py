"""workspace_sync on a workspace whose own copy of the corpus's tools cannot read what the server keeps: the gateway and
cascade-job run the served edition's tools over the workspace's files, and plan, apply and assess answer.
    python3 CascadeServer/tests/served_tools_test.py
Real Git, the real sync.py and cascade-job's own argument list. The sandbox is played by a directory holding what the
list binds, in its order; the workspace has changed no Lean, so none is compiled (sync_test.py runs Lean).
"""
import asyncio
import gzip
import importlib.machinery
import importlib.util
import json
import os
import shutil
import subprocess
import sys
import tempfile
import types
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
TOOLS = "CascadeMemory/consolidation"


def job(root, argv):
    """`cascade-job ARGV` with the host's part played here: no user, no mount, and binds that are copies."""
    ld = importlib.machinery.SourceFileLoader("cascade_job", str(REPO / "CascadeServer/sbin/cascade-job"))
    J = importlib.util.module_from_spec(importlib.util.spec_from_loader("cascade_job", ld))
    ld.exec_module(J)

    def bwrap(cmd, **_):
        with tempfile.TemporaryDirectory() as d:
            inside = lambda p: Path(d) / p.lstrip("/")  # noqa: E731
            for i, a in enumerate(cmd[:cmd.index("--")]):
                if a in ("--bind", "--ro-bind") and cmd[i + 2].startswith(("/work", "/lab/corpus/readings")):
                    shutil.rmtree(inside(cmd[i + 2]), ignore_errors=True)
                    shutil.copytree(cmd[i + 1], inside(cmd[i + 2]), symlinks=True)
                    if a == "--ro-bind" and cmd[i + 2].startswith("/work"):
                        assert (root / "shared") in Path(cmd[i + 1]).parents, "what is mounted over the workspace is root's"
            run = [str(inside(x)) if x.startswith(("/work", "/lab/corpus")) else x for x in cmd[cmd.index("--") + 1:]]
            p = subprocess.run([sys.executable, *run[1:]], cwd=inside("/work"), env={"PATH": os.environ["PATH"], "HOME": d})
            shutil.rmtree(inside("/work/" + TOOLS))                      # a mount: the workspace's own copy is untouched
            shutil.copytree(inside("/work"), root / "workspaces/w1/repo", symlinks=True, dirs_exist_ok=True)
            return p
    ident = {"build_id": "b", "toolchain": {"elan": "leanprover/lean4:v4.36.0"}}
    J.WS_ROOT, J.SHARED, J.FOUNDATIONS, J.DIRECT = root / "workspaces", root / "shared", root / "shared/foundations", True
    J.check_ws, J.ensure_overlay, J.tc_bin = lambda w: None, lambda w: ({}, ident, root / "merged"), lambda i: Path("/toolchain/bin")
    J.subprocess, J.pwd = types.SimpleNamespace(run=bwrap), types.SimpleNamespace(getpwnam=lambda u: None)
    os.environ.pop("SUDO_USER", None)
    J.run(*argv[2:5], argv[5:], readings=argv[1].split(",")) if argv[0] == "run-with" else J.run(*argv[1:4], argv[4:])


if sys.argv[1:2] == ["job"]:
    sys.exit(job(Path(sys.argv[2]), sys.argv[3:]))

T = Path(tempfile.mkdtemp(prefix="served-tools-test-"))
os.environ.update(CASCADE_ROOT=str(T), CASCADE_GW_STATE=str(T / "state"), CASCADE_CORPUS_DIR=str(T / "shared/corpus"),
                  GIT_CONFIG_GLOBAL="/dev/null", GIT_CONFIG_SYSTEM="/dev/null")
(T / "state/workspaces").mkdir(parents=True)
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
sys.path.insert(0, str(REPO / TOOLS))
import refresh  # noqa: E402
from cascade_gateway import core as C, sync as SY  # noqa: E402

failed = 0


def ok(good, what, seen=""):
    global failed
    failed += not good
    print(("PASS " if good else "FAIL ") + what + ("" if good else f"\n     {str(seen)[:1500]}"))


def git(*a, at):
    return subprocess.run(["git", "-C", str(at), "-c", "user.name=t", "-c", "user.email=t@example.invalid", *a], check=True, capture_output=True, text=True).stdout.strip()


def commit(files):
    for p, t in files.items():
        (up / p).parent.mkdir(parents=True, exist_ok=True)
        (up / p).write_text(t)
    git("add", "-A", at=up); git("commit", "-qm", "x", at=up)
    return git("rev-parse", "HEAD", at=up)


OWN_TOOL = """import gzip, pathlib, sys
gzip.open(pathlib.Path(sys.argv[sys.argv.index("--pin") + 1]) / "ledger.json.gz").read()
"""
up, repo, gd = T / "up", T / "workspaces/w1/repo", C.ws_gitdir("w1")
subprocess.run(["git", "init", "-qb", "main", str(up)], check=True)
pin = commit({"CascadeMemory/Pan/A.lean": "def lid := 1\n", TOOLS + "/sync.py": OWN_TOOL, "VERSIONS.json": (REPO / "VERSIONS.json").read_text()})
C.WS_ROOT, C.MIRROR = T / "workspaces", T / "mirror.git"
repo.parent.mkdir(parents=True); gd.parent.mkdir(parents=True)
subprocess.run(["git", "clone", "-q", "--depth=1", f"--separate-git-dir={gd}", up.as_uri(), str(repo)], check=True)
C.git("w1", "checkout", "-q", "-b", "lab/w1")
(gd / "info/exclude").write_text(".work\n")
target = commit({"CascadeMemory/Pan/A.lean": "def cover := 1\n"})
subprocess.run(["git", "clone", "-q", "--mirror", str(up), str(C.MIRROR)], check=True)
C.atomic_json(C.ws_meta_path("w1"), {"ws": "w1", "branch": "lab/w1", "kind": "research", "commission": "CE-90", "head_at_creation": pin})
for rev in (pin, target):
    d = T / "shared/corpus/readings" / rev
    d.mkdir(parents=True)
    (d / "READING.json").write_text(json.dumps({"revision": rev, "lean": rev, "at": rev}))
    with gzip.open(d / "reading.json.gz", "wt") as f:
        json.dump({"rows": [], "externals": [], "imports": {}, "failures": [], "identity": {"revision": rev, "foundation": "b"}}, f)
edition = T / "shared/corpus/editions/corpus--one"
refresh.copy_tools(edition / "reader" / TOOLS)
(edition / "EDITION.json").write_text(json.dumps({"schema": SY.ED.SCHEMA, "revision": target}))
(T / "shared/corpus/current").symlink_to("editions/corpus--one")
C.JOB_CMD = [sys.executable, str(Path(__file__).resolve()), "job", str(T)]
who, b = C.Principal("t", "tester", ["lean"]), {"commission": "CE-90", "participant_id": "lead", "role": "lead"}


async def main():
    async def said(co):
        try:
            return await co
        except C.GatewayError as e:
            return {"refused": str(e)}
    r = await said(SY.examine("w1", "plan", b))
    ok(r.get("from") == pin and r.get("to") == target and r.get("plan"), "a plan", r)
    ok((repo / TOOLS / "sync.py").read_text() == OWN_TOOL and not C.git("w1", "status", "--porcelain"), "the workspace's own copy stays as it was")
    r = await said(SY.apply(who, "w1", r.get("plan"), b))
    ok(r.get("applied") and (repo / "CascadeMemory/Pan/A.lean").read_text() == "def cover := 1\n", "applied", r)
    rec, out, err = await C.run_job("w1", "sync", ["assess", "--pin", SY.SEEN + pin], readings=(pin,))
    ok(rec["exit"] == 0 and '"verdict"' in out, "assessed", out + err)
    (T / "shared/corpus/current").unlink()
    rec, out, err = await C.run_job("w1", "sync", ["trace", "--files", "x"])
    ok(rec["exit"] and "no corpus edition is served" in err and not out, "without a served edition nothing runs in their place", out + err)


asyncio.run(main())
sys.exit(1 if failed else 0)

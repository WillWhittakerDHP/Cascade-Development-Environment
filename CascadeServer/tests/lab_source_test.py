"""What a research workspace holds of the foundation's source: its Lean, by which CascadeLab works, and no book.

  python3 CascadeServer/tests/lab_source_test.py     (gateway requirements; no Lean, root or bwrap)

The checkout is this repository's HEAD under the gateway's own sparse rules; the build store is laid down by the deploy
step from the registered archive; the Lab is the checkout's, given what cascade-job's argument list gives a job."""
import importlib.machinery
import importlib.util
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
import zipfile
from pathlib import Path
from unittest.mock import patch

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
from cascade_gateway import core as C  # noqa: E402

P = F = 0


def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c); print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[-3000:]}]" if not c else ""))


def books(tree):
    """Every book of the foundation in a tree, opening every archive in it."""
    out = []
    for f in sorted(p for p in tree.rglob("*") if p.is_file() and ".git" not in p.relative_to(tree).parts):
        rel = str(f.relative_to(tree))
        names = [rel]
        if zipfile.is_zipfile(f):
            with zipfile.ZipFile(f) as z:
                names = z.namelist()
        elif tarfile.is_tarfile(f):
            with tarfile.open(f) as t:
                names = t.getnames()
        out += [f"{rel}: {n}" for n in names if "BOOK" in Path(n).parts and n.endswith(".md")]
    return out


with tempfile.TemporaryDirectory() as tmp:
    tmp = Path(tmp)
    tree, store = tmp / "checkout", tmp / "store"

    def git(_, *a):
        return subprocess.run(["git", "-C", str(tree), *a], check=True, capture_output=True, text=True).stdout

    subprocess.run(["git", "clone", "-q", "--shared", "--no-checkout", str(REPO), str(tree)], check=True)
    with patch.object(C, "ws_gitdir", lambda ws: tree / ".git"), patch.object(C, "git", git):
        C.leave_out_prose("w")
    git("w", "checkout", "-q", "--detach", "HEAD")
    check(not books(tree), "no file or archive of a research checkout holds a book", books(tree)[:5])
    with zipfile.ZipFile(tree / "planted.zip", "w") as z:
        z.writestr("NATIVE/BOOK/BookI.md", "MARKER-7f3a")
    check(books(tree) == ["planted.zip: NATIVE/BOOK/BookI.md"], "and one that did would be found", books(tree))
    (tree / "planted.zip").unlink()

    # The store as the deploy leaves it: the build's project is the archive's Lean, the manifest is laid beside it.
    versions = json.loads((REPO / "VERSIONS.json").read_text())
    release = versions["cascade"]["releases"][versions["cascade"]["active_release"]]
    source = versions["foundations"][release["source"]]
    build = release["ordinary_build"] + "-test"
    with zipfile.ZipFile(REPO / source["archive"]) as z:
        z.extractall(tmp / "x", [n for n in z.namelist() if n.startswith("NATIVE/LEAN/")])
    (store / build).mkdir(parents=True)
    (tmp / "x/NATIVE/LEAN").rename(store / build / "project")
    (store / build / "identity.json").write_text(json.dumps({"source": {k: source[k] for k in (
        "archive", "archive_sha256", "native_manifest_sha256")}}))
    lay = [sys.executable, "-I", str(REPO / "CascadeServer/deploy/source_manifests.py"), str(REPO), str(store)]
    other = store / "0.0.9+lean4.0.0-abcdef"               # in the store, not registered, its source not in the repository
    (other / "project").mkdir(parents=True)
    (other / "identity.json").write_text(json.dumps({"source": {"archive": "sources/none.zip", "archive_sha256": "0" * 64,
                                                                "native_manifest_sha256": "0" * 64}}))
    first, second = (subprocess.run(lay, capture_output=True, text=True) for _ in range(2))
    check(first.returncode == 0 and build in first.stdout and (second.returncode, second.stdout) == (0, ""),
          "the deploy step lays the manifest beside a build once", (first, second))
    check(other.name not in first.stdout and not (other / "NATIVE_MANIFEST.sha256").exists(), "and passes over a build that is not registered", first)

    ld = importlib.machinery.SourceFileLoader("cascade_job", str(REPO / "CascadeServer/sbin/cascade-job"))
    J = importlib.util.module_from_spec(importlib.util.spec_from_loader("cascade_job", ld)); ld.exec_module(J)
    J.FOUNDATIONS, J.SHARED, J.tc_bin = store, tmp / "shared", lambda ident: "/toolchain"
    argv = J.bwrap_argv("w", {"build_id": build}, tmp / "merged", "/work")
    ro = {argv[i + 2]: argv[i + 1] for i, a in enumerate(argv) if a == "--ro-bind"}
    env = {argv[i + 1]: argv[i + 2] for i, a in enumerate(argv) if a == "--setenv"}
    check(argv.index("--clearenv") < argv.index("CASCADE_SOURCE"), "the job is told where its source is")
    job = tmp / "job"                                      # what the job sees at $CASCADE_SOURCE, copied
    for inside, outside in ro.items():
        if inside.startswith(env["CASCADE_SOURCE"] + "/"):
            dst = job / Path(inside).relative_to(env["CASCADE_SOURCE"])
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copytree(outside, dst) if Path(outside).is_dir() else shutil.copyfile(outside, dst)
    check(not books(job), "a job's source holds no book", books(job)[:5])

    def lab(*a, prefix=()):
        e = {"PATH": os.environ["PATH"], "HOME": str(tmp / "home"), "CASCADE_BUILD_ID": build,
             "CASCADE_FOUNDATION": str(store / build / "project"), "CASCADE_SOURCE": str(job)}
        return subprocess.run([*prefix, sys.executable, "-I", "-B", str(tree / "CascadeLab/bin/cascadelab"), *a], env=e,
                              cwd=tree, capture_output=True, text=True)

    def verified():
        r = lab("verify-n")
        return r.returncode, json.loads(r.stdout)
    rc, v = verified()
    check(rc == 0 and v["ok"] and v["part"] == "NATIVE/LEAN" and v["checked"] > 100,
          "verify-n passes in a fresh workspace, on the Lean, and says so", v)
    check(not (tmp / "home/.cascade").exists() or not books(tmp / "home"), "and extracts nothing")
    # `dir build` starts from the same bytes: without a Lean it stops at the compiler, not at the source.
    r = lab("dir", "build")
    check("no pinned Lean" in r.stderr + r.stdout and "manifest" not in r.stderr, "dir build gets past its source",
          (r.stdout + r.stderr)[-400:])
    # The Lab's own suite as a job runs it: the source sealed as the store is, and no privilege to write there.
    sealed = [p for p in (job, *job.rglob("*"))]
    for p in sealed:
        p.chmod(0o555 if p.is_dir() else 0o444)
    plain = ["setpriv", "--bounding-set=-dac_override", "--inh-caps=-dac_override"] if os.geteuid() == 0 else []
    r = lab("selftest", prefix=plain)
    check(r.returncode == 0 and "\nOK" in r.stderr, "the Lab's suite passes in a job", (r.stdout + r.stderr)[-3000:])
    for p in sealed:
        p.chmod(0o755 if p.is_dir() else 0o644)
    extra = job / "NATIVE/LEAN/MARKER.lean"; extra.write_text("-- MARKER-7f3a\n")
    check(verified()[0] != 0, "an unlisted file fails it"); extra.unlink()
    some = next((job / "NATIVE/LEAN/Cascade").glob("*.lean")); keep = some.read_bytes(); some.write_bytes(keep + b"\n")
    check(verified()[0] != 0, "a changed file fails it"); some.unlink()
    check(verified()[0] != 0, "a missing file fails it"); some.write_bytes(keep)
    (job / "NATIVE/BOOK").mkdir(); (job / "NATIVE/BOOK/BookI.md").write_text("MARKER-7f3a")
    check(verified()[0] != 0, "a source that also holds something else is not taken for the Lean alone")

print(f"\n{P} passed, {F} failed"); sys.exit(1 if F else 0)

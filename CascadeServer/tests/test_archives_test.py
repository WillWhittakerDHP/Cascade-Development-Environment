"""What is kept of retired end-to-end test slots: the gateway's choice and cascade-job's own limits, on disposable
trees and repositories.  python3 CascadeServer/tests/test_archives_test.py   (needs the gateway's requirements)"""
import importlib.machinery, importlib.util, json, os, subprocess, sys, tempfile, time
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "gateway"))
from cascade_gateway import core as C  # noqa: E402

JOB = HERE / "sbin/cascade-job"
SLOT = "e2e-pool-a"


def git(*a):
    return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", *map(str, a)], check=True,
                          capture_output=True, text=True).stdout.strip()


def stamp(n, form):
    return time.strftime(form, time.gmtime(1_800_000_000 + 600 * n))


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    C.STATE, C.WS_ROOT = root / "gateway", root / "workspaces"
    retired, history = C.WS_ROOT / ".retired", C.STATE / "test-history" / SLOT
    retired.mkdir(parents=True); history.mkdir(parents=True)
    # cascade-job's own function, on the disposable root; only its must-be-root check is left out.
    launcher = root / "job.py"
    launcher.write_text(f"""import importlib.machinery, importlib.util, sys
ld = importlib.machinery.SourceFileLoader("j", {str(JOB)!r})
J = importlib.util.module_from_spec(importlib.util.spec_from_loader("j", ld)); ld.exec_module(J)
assert sys.argv[1] == "test-archive-drop"; J.test_archive_drop(*sys.argv[2:])
""")
    os.environ["CASCADE_ROOT_OVERRIDE"] = str(root)
    C.JOB_CMD = [sys.executable, "-B", str(launcher)]
    seed = root / "seed"
    git("init", "-qb", "main", seed)
    (seed / "A.lean").write_text("def a := 1\n")
    git("-C", seed, "add", "."); git("-C", seed, "commit", "-qm", "start")
    start = git("-C", seed, "rev-parse", "HEAD")

    def generation(n, *, by="e2e-test", commit=False, slot=SLOT, tree=True, detached=False):
        """A retired checkout as ws-retire and the gateway leave it: the gateway's time is a second after the host's."""
        name = f"{slot}-{stamp(n, '%Y%m%dT%H%M%SZ')}"
        if tree:
            (retired / name / "repo").mkdir(parents=True); (retired / name / "repo/scratch").write_text(str(n))
            (retired / f"{name}.json").write_text("{}")
        a = C.STATE / "test-history" / slot / f"gen{n}"
        a.mkdir(parents=True)
        git("clone", "-q", "--bare", seed, a / "repo.git")
        if commit:
            tip = git("--git-dir", a / "repo.git", "commit-tree", "-p", start, "-m", "own", f"{start}^{{tree}}")
            git("--git-dir", a / "repo.git", "update-ref", *(["--no-deref", "HEAD"] if detached else ["refs/heads/kept"]), tip)
        at = time.strftime("%FT%TZ", time.gmtime(1_800_000_000 + 600 * n + 1))
        (a / "workspace.json").write_text(json.dumps({"ws": slot, "created_by": by, "retired_by": by, "retired_at": at,
                                                       "head_at_creation": start}))
        return name, at

    def left():
        return sorted(p.name for p in retired.iterdir() if p.is_dir()), sorted(p.name for p in history.iterdir())

    names = [generation(n)[0] for n in range(3)]
    before = left()
    assert C.drop_test_archives(SLOT) == {"kept": 3, "dropped": 0} and left() == before
    print("PASS up to three retired checkouts of a slot, nothing goes")

    names += [generation(n)[0] for n in range(3, 6)]
    # Beside them: another slot, a live checkout of this one, a research workspace's retired tree, one named like a slot.
    other, _ = generation(0, slot="e2e-pool-b")
    live = C.WS_ROOT / SLOT / "repo"; live.mkdir(parents=True); (live / "draft").write_text("live")
    for n in ("cascade-research-20270115T080000Z", "e2e-pool-a-old-20270115T080000Z"):
        (retired / n).mkdir()
    beside = {other, "cascade-research-20270115T080000Z", "e2e-pool-a-old-20270115T080000Z"}
    assert C.drop_test_archives(SLOT) == {"kept": 3, "dropped": 3}
    trees, kept = left()
    assert set(trees) == set(names[3:]) | beside and kept == ["gen3", "gen4", "gen5"], (trees, kept)
    assert not (retired / f"{names[0]}.json").exists() and (retired / f"{names[5]}.json").exists()
    assert (live / "draft").read_text() == "live"
    print("PASS beyond that the oldest go, tree and repository; live, other slots' and research checkouts stay")

    generation(6, by="someone"); generation(7, commit=True)
    for n in (8, 9, 10):
        generation(n)
    r = C.drop_test_archives(SLOT)
    trees, kept = left()
    assert r["kept"] == 3 and r["dropped"] == 3 and {h["archive"] for h in r["held"]} == {"gen6", "gen7"}, r
    assert any("commit(s) of its own" in h["why"] for h in r["held"]) and any("not an end-to-end" in h["why"] for h in r["held"])
    assert kept == ["gen10", "gen6", "gen7", "gen8", "gen9"] and len(set(trees) - beside) == 5, (trees, kept)
    print("PASS one made by another principal, or holding a commit of its own, is kept and named")

    def direct(*a):
        p = subprocess.run([*C.JOB_CMD, "test-archive-drop", *a], capture_output=True, text=True)
        return p.returncode, p.stdout + p.stderr
    newest = time.strftime("%FT%TZ", time.gmtime(1_800_000_000 + 6000 + 1))
    before = left()
    for a, why in (((SLOT, newest), "newest 3"), (("cascade-research", newest), "only an end-to-end"),
                   (("../x", newest), "only an end-to-end"), ((SLOT, "../../x"), "retired_at")):
        rc, out = direct(*a)
        assert rc != 0 and why in out, (a, out)
    rc, out = direct(SLOT, time.strftime("%FT%TZ", time.gmtime(1_800_000_000 + 3600 + 300)))
    assert rc == 0 and '"dropped": null' in out and left() == before, "a time at which nothing was retired drops nothing"
    print("PASS cascade-job refuses a slot's newest three, any other workspace and a time it cannot read, whoever asks")

    # A tree the host no longer has does not keep its repository; a refusal does.
    for n in range(11, 14):
        generation(n)
    import shutil
    shutil.rmtree(retired / f"{SLOT}-{stamp(8, '%Y%m%dT%H%M%SZ')}")
    real, C.JOB_CMD = C.JOB_CMD, [str(root / "absent")]
    r = C.drop_test_archives(SLOT)
    assert r["dropped"] == 0 and len(r["held"]) == 5, r
    print("PASS a host that cannot be asked is named, not raised: the slot is retired already")
    C.JOB_CMD = ["sh", "-c", "echo refused >&2; exit 2"]
    r = C.drop_test_archives(SLOT)
    assert r["dropped"] == 0 and sum(h["why"] == "refused" for h in r["held"]) == 3, r
    C.JOB_CMD = real
    r = C.drop_test_archives(SLOT)
    assert r["dropped"] == 3 and left()[1] == ["gen11", "gen12", "gen13", "gen6", "gen7"], (r, left())
    print("PASS a refused tree keeps its repository, and the next retirement finishes the job")

    generation(14, commit=True, detached=True)
    assert any(h["archive"] == "gen14" and "of its own" in h["why"] for h in C.drop_test_archives(SLOT)["held"])
    print("PASS a commit held only by a detached HEAD counts as one of its own")

    ld = importlib.machinery.SourceFileLoader("cascade_job", str(JOB))
    J = importlib.util.module_from_spec(importlib.util.spec_from_loader("cascade_job", ld)); ld.exec_module(J)
    assert set(J.TEST_SLOTS) == set(C.TEST_SLOTS) and J.TEST_ARCHIVES == C.TEST_ARCHIVES
    print("PASS the gateway and cascade-job name the same slots and the same number")

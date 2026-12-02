"""Critic helpers: run the frozen CascadeLab CLI, build preregistrations for SYNTHETIC banks only."""
import json, os, subprocess, shutil, hashlib
from pathlib import Path

LAB = Path("/home/claude/agents/critic/CascadeLab")
OUT = Path("/home/claude/agents/critic/out")
ENV = dict(os.environ, CASCADELAB_WORK="/home/claude/agents/critic/work", CASCADE_RUNTIME_HOME="/home/claude/rt/home",
           CASCADELAB_N="/home/claude/rt/labwork/N")


def cl(*args, extra=None, check=None):
    e = dict(ENV, **(extra or {}))
    p = subprocess.run(["python3", "-I", "-B", str(LAB / "bin" / "cascadelab"), *map(str, args)], capture_output=True,
                       text=True, env=e, cwd=str(LAB))
    try:
        out = json.loads(p.stdout) if p.stdout.strip() else None
    except ValueError:
        out = p.stdout
    try:
        err = json.loads(p.stderr) if p.stderr.strip() else None
    except ValueError:
        err = p.stderr[-800:]
    if check is not None and p.returncode != check:
        raise SystemExit(f"{args}: rc {p.returncode} {p.stdout[-500:]} {p.stderr[-800:]}")
    return p.returncode, out, err


def fresh(name):
    d = OUT / "wd" / name
    if d.exists():
        for p in d.rglob("*"):
            try:
                p.chmod(0o755 if p.is_dir() else 0o644)
            except OSError:
                pass
        shutil.rmtree(d)
    d.parent.mkdir(parents=True, exist_ok=True)
    return d


def synth(name):
    d = fresh(name)
    cl("bank", "init-synthetic", d, check=0)
    assert json.loads((d / "LEDGER.json").read_text())["kind"] == "SYNTHETIC"
    return d


def prereg(wd, pid, batch, seed="s1", kind="evaluation", domains=("water",), nslots=1, participant="p1", extra=None):
    slots = [{"name": f"s{i}", "where": {"domains": list(domains)}} for i in range(nslots)]
    p = {"prereg_id": pid, "claim": "c", "scope": "synthetic", "candidate_sha256": "a" * 64,
         "counterexample_criterion": "x", "rule": {"slots": slots}, "seed": seed, "kind": kind, "batch_id": batch,
         "commission": "CL03-critic", "role": "critic", "participant_id": participant, "purpose": "test"}
    p.update(extra or {})
    f = OUT / "tmp" / f"{wd.name}_{pid}.json"
    f.parent.mkdir(exist_ok=True)
    f.write_text(json.dumps(p))
    return cl("bank", "prereg", wd, f, check=0)


def draw(wd, pid, batch, **kw):
    prereg(wd, pid, batch, **kw)
    rc, out, err = cl("bank", "select", wd, pid)
    assert rc == 0, (rc, out, err)
    return [x["family"] for x in json.loads(out["stdout"])["result"]["selected"]]


def ledger(wd):
    return json.loads((Path(wd) / "LEDGER.json").read_text())


def coll(wd):
    return json.loads((Path(wd) / "working" / "collection.json").read_text())


def head(wd):
    return ledger(wd)["events"][-1]["hash"]


def resign_snapshot(path, mutate):
    """Edit a snapshot and recompute ONLY its self-declared content_sha256 (no ledger rehash)."""
    S = json.loads(Path(path).read_text())
    mutate(S)
    canon = lambda x: json.dumps(x, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()
    S["content_sha256"] = hashlib.sha256(canon({k: v for k, v in S.items() if k != "content_sha256"})).hexdigest()
    Path(path).write_text(json.dumps(S, indent=1, ensure_ascii=False))

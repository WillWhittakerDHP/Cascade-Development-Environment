"""Execute an external command and preserve everything: raw stdout/stderr bytes, exit status,
timeout, wall time, and the exact input files.  Classification is about *execution*, never about
mathematics: a timeout or a nonzero exit is not an answer.

Experiment records (`record`) are small JSON files: source identities, setting/question, inputs and
their digests, instrument and strategy, result class with raw detail, hypotheses, validation, costs.
"""
import json
import os
import shutil
import subprocess
import time
import uuid
from pathlib import Path

from . import LAB_ID, N_ARCHIVE_SHA256, N_MANIFEST_SHA256
from .env import sha256_bytes, sha256_file, tool_env, work_dir

EXEC_CLASSES = ("ok", "nonzero_exit", "timeout", "env_error")


def run(cmd, cwd=None, timeout=600, stdin=None, env=None):
    t0 = time.time()
    try:
        p = subprocess.run(cmd, cwd=cwd, env=env or tool_env(), input=stdin,
                           capture_output=True, timeout=timeout)
        cls = "ok" if p.returncode == 0 else "nonzero_exit"
        out, err, code = p.stdout, p.stderr, p.returncode
    except subprocess.TimeoutExpired as e:
        cls, out, err, code = "timeout", e.stdout or b"", e.stderr or b"", None
    except (FileNotFoundError, PermissionError, OSError) as e:
        cls, out, err, code = "env_error", b"", str(e).encode(), None
    return {
        "cmd": [str(c) for c in cmd],
        "cwd": str(cwd) if cwd else None,
        "exec_class": cls,
        "exit": code,
        "timeout_s": timeout,
        "wall_s": round(time.time() - t0, 3),
        "stdout": out.decode("utf-8", "replace") if isinstance(out, bytes) else out,
        "stderr": err.decode("utf-8", "replace") if isinstance(err, bytes) else err,
        "stdout_sha256": sha256_bytes(out if isinstance(out, bytes) else out.encode()),
        "stderr_sha256": sha256_bytes(err if isinstance(err, bytes) else err.encode()),
    }


def new_run_dir(kind):
    d = work_dir() / "runs" / f"{time.strftime('%Y%m%dT%H%M%SZ', time.gmtime())}_{kind}_{uuid.uuid4().hex[:6]}"
    d.mkdir(parents=True, exist_ok=True)
    return d


def preserve(run_dir, name, result, inputs=()):
    """Write raw stdout/stderr and the command record; copy the exact input files."""
    run_dir = Path(run_dir)
    (run_dir / f"{name}.stdout").write_text(result["stdout"])
    (run_dir / f"{name}.stderr").write_text(result["stderr"])
    rec = {k: v for k, v in result.items() if k not in ("stdout", "stderr")}
    rec["inputs"] = []
    for i, p in enumerate(inputs):
        p = Path(p)
        dst = run_dir / "inputs" / f"{i:02d}_{p.name}"
        dst.parent.mkdir(exist_ok=True)
        if p.resolve() != dst.resolve():
            shutil.copy2(p, dst)
        rec["inputs"].append({"name": p.name, "source": str(p.resolve()), "stored_as": dst.name, "sha256": sha256_file(dst)})
    (run_dir / f"{name}.exec.json").write_text(json.dumps(rec, indent=1))
    return rec


def record(path, **fields):
    """Write a small experiment record. Required: setting, question, instrument, result."""
    base = {
        "lab": LAB_ID,
        "cascade": {"archive_sha256": N_ARCHIVE_SHA256, "manifest_sha256": N_MANIFEST_SHA256},
        "recorded_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    }
    for k in ("setting", "question", "instrument", "result"):
        if k not in fields:
            raise ValueError(f"experiment record needs '{k}'")
    base.update(fields)
    Path(path).parent.mkdir(parents=True, exist_ok=True)
    Path(path).write_text(json.dumps(base, indent=1, sort_keys=False))
    return base

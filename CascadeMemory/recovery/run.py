#!/usr/bin/env python3
"""Acquire private recovery inputs or run the recovery map offline.

    run.py pull --help                             options for fresh acquisition
    run.py verify --snapshot ID                    verify a retained input directory
    run.py replay --snapshot ID                    run the full map in a new output directory
    run.py map --snapshot ID [--stages a,b]        run selected stages in a new output directory
    run.py rerun --snapshot ID                     compare two full maps byte for byte
    run.py change --snapshot ID [--record ID]      check a deliberate change in a scratch copy
"""
import argparse
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import common as C  # noqa: E402
import replay_inputs as inputs_store  # noqa: E402

# (name, script, needs the snapshot's records).  Order matters: baseline reads the stages before it, decide reads
# every finding, view reads everything.
STAGES = [("account", "account.py"), ("objects", "objects.py"), ("text", "text.py"), ("names", "names.py"),
          ("baseline", "baseline.py"), ("decide", "decide.py"), ("view", "view.py")]


def run_stage(script, commit, env, extra=()):
    cmd = [sys.executable, "-B", str(HERE / script), "--snapshot", commit, *extra]
    r = subprocess.run(cmd, env=env, capture_output=True, text=True)
    return r.returncode, (r.stdout + r.stderr).strip()


def run_map(commit, env=None, stages=None, quiet=False, extra=None, out=None):
    env = dict(env if env is not None else env_for(C.data_root()))
    results = []
    for name, script in STAGES:
        if stages and name not in stages:
            continue
        if not (HERE / script).is_file():
            results.append({"stage": name, "status": "failed (stage absent)"})
            if not quiet:
                print(f"{name}: not present in this checkout")
            break
        options = [*(extra or {}).get(name, ())]
        if out is not None:
            options.extend(("--out", str(out)))
        code, log = run_stage(script, commit, env, options)
        results.append({"stage": name, "status": "ok" if code == 0 else f"failed ({code})",
                        "tail": log.splitlines()[-12:]})
        if not quiet:
            print(f"{name}: {'ok' if code == 0 else 'FAILED'}")
            for line in log.splitlines()[-12:]:
                print("    " + line)
        if code:
            break
    return results


def scratch_root(commit, tmp, mutate=None):
    """A data root in `tmp` holding a copy of the snapshot (records optionally changed) and an empty map."""
    root = pathlib.Path(tmp)
    src = C.snapshot_dir(commit)
    dst = root / "snapshot" / commit
    dst.mkdir(parents=True)
    for p in sorted(src.iterdir()):
        if p.name == "history.git":
            # Both checks read the already verified immutable history without duplicating its packs.
            (dst / p.name).symlink_to(p, target_is_directory=True)
        elif p.name == "records.jsonl" and mutate:
            rows = C.read_jsonl(p)
            mutate(rows)
            (dst / p.name).write_text("".join(C.canon(r) + "\n" for r in rows), encoding="utf-8")
        elif p.is_file():
            shutil.copyfile(p, dst / p.name)
        else:
            shutil.copytree(p, dst / p.name, copy_function=shutil.copyfile)
    return root


def tree(root):
    out = {}
    for p in sorted(pathlib.Path(root).rglob("*")):
        if p.is_file() and not p.name.startswith("."):
            out[str(p.relative_to(root))] = inputs_store.sha256_file(p)
    return out


def findings_of(map_dir):
    out = {}
    d = pathlib.Path(map_dir) / "findings"
    for p in sorted(d.glob("*.jsonl")) if d.is_dir() else []:
        for f in C.read_jsonl(p):
            out[f["id"]] = f
    return out


def decisions_of(map_dir):
    p = pathlib.Path(map_dir) / "decisions.json"
    if not p.is_file():
        return {}
    data = json.loads(p.read_text(encoding="utf-8"))
    rows = data.get("decisions", data) if isinstance(data, dict) else data
    return {d["id"]: d for d in rows if isinstance(d, dict) and "id" in d}


def env_for(root):
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    return dict(env, CASCADE_RECOVERY_DATA=str(root), GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull,
                GIT_NO_REPLACE_OBJECTS="1", GIT_NO_LAZY_FETCH="1", LC_ALL="C", TZ="UTC", PYTHONHASHSEED="0")


def cmd_rerun(commit):
    with tempfile.TemporaryDirectory(dir=C.data_root()) as a, tempfile.TemporaryDirectory(dir=C.data_root()) as b:
        ra, rb = scratch_root(commit, a), scratch_root(commit, b)
        sa = run_map(commit, env_for(ra), quiet=True)
        sb = run_map(commit, env_for(rb), quiet=True)
        ta, tb = tree(ra / "map" / commit), tree(rb / "map" / commit)
    differing = sorted(k for k in set(ta) | set(tb) if ta.get(k) != tb.get(k))
    failed = [s for s in sa + sb if s["status"].startswith("failed")]
    res = {"check": "unchanged rerun", "files": len(ta), "differing": differing,
           "stages": [{"stage": s["stage"], "status": s["status"]} for s in sa],
           "ok": not differing and not failed and bool(ta)}
    return res


def involves(f, rid):
    return any(m.get("type") == "card" and m.get("key") == rid for m in f.get("members", ()))


def cmd_change(commit, rid=None):
    rows = C.records(commit)
    if rid is None:   # a current record that cites Lean, so the object stage is exercised too; else the first one
        cands = [r for r in rows if r.get("current") and r.get("citations")] or rows
        rid = sorted(r["id"] for r in cands)[len(cands) // 2]

    def mutate(rs):
        for r in rs:
            if r["id"] == rid:
                r["body"] = (r.get("body") or "") + "\n\nA sentence added by the changed-input check.\n"
                r["revision"] = "changed-" + str(r.get("revision", ""))
                return
        raise SystemExit(f"no record {rid} in the snapshot")

    with tempfile.TemporaryDirectory(dir=C.data_root()) as a, tempfile.TemporaryDirectory(dir=C.data_root()) as b:
        ra, rb = scratch_root(commit, a), scratch_root(commit, b, mutate)
        sa = run_map(commit, env_for(ra), quiet=True)
        sb = run_map(commit, env_for(rb), quiet=True)
        fa, fb = findings_of(ra / "map" / commit), findings_of(rb / "map" / commit)
        da, db = decisions_of(ra / "map" / commit), decisions_of(rb / "map" / commit)
    changed = sorted(i for i in set(fa) & set(fb) if fa[i].get("grounds_digest") != fb[i].get("grounds_digest"))
    added, removed = sorted(set(fb) - set(fa)), sorted(set(fa) - set(fb))
    touched = changed + added + removed
    elsewhere = [i for i in touched if not involves(fb.get(i) or fa.get(i), rid)]

    def dgrounds(d):
        return d.get("grounds") or d.get("grounds_digest")
    dchanged = sorted(i for i in set(da) & set(db) if dgrounds(da[i]) != dgrounds(db[i]))
    res = {"check": "one record changed", "record": rid, "findings": len(fa),
           "findings_changed": len(changed), "findings_added": len(added), "findings_removed": len(removed),
           "changed_findings_not_naming_the_record": [
               {"id": i, "kind": (fb.get(i) or fa.get(i)).get("kind"), "stage": (fb.get(i) or fa.get(i)).get("stage")}
               for i in elsewhere],
           "decisions": len(da), "decisions_with_changed_grounds": dchanged,
           "decisions_added": sorted(set(db) - set(da)), "decisions_removed": sorted(set(da) - set(db)),
           "stages": [{"stage": s["stage"], "status": s["status"]} for s in sb],
           "ok": bool(fa) and not any(s["status"].startswith("failed") for s in sa + sb)}
    res["reading"] = ("A finding that changed without naming the record is one that aggregates over the population "
                      "(a total, a vocabulary term, a repeated paragraph); each is listed so it can be read.")
    return res


def map_to(commit, destination, stages, with_text):
    extra = {"view": ("--with-text",)} if with_text else None
    if destination.exists() or destination.is_symlink():
        raise ValueError("map output already exists; use --out-name for a new output")
    destination.parent.mkdir(mode=0o700, exist_ok=True)
    if destination.parent.is_symlink():
        raise ValueError("map directory must be inside the private data directory")
    with tempfile.TemporaryDirectory(dir=C.data_root(), prefix=".map-") as tmp:
        out = pathlib.Path(tmp) / "result"
        out.mkdir(mode=0o700)
        res = run_map(commit, stages=stages, extra=extra, out=out)
        if any(s["status"].startswith("failed") for s in res):
            return 1
        out.rename(destination)
    print(f"map {destination}")
    return 0


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if argv and argv[0] == "pull":
        from pull import main as pull_main
        return pull_main(argv[1:])
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("command", choices=("map", "replay", "verify", "rerun", "change"))
    ap.add_argument("--snapshot", required=True, help="the snapshot ID printed at acquisition")
    ap.add_argument("--data", help="owner-private, durable directory (or $CASCADE_RECOVERY_DATA)")
    ap.add_argument("--manifest-sha256", help="compare against the digest stored with the backup record")
    ap.add_argument("--stages", help="map only, comma-separated stage names")
    ap.add_argument("--out-name", help="new directory name under map/ (default the snapshot ID)")
    ap.add_argument("--record")
    ap.add_argument("--with-text", action="store_true", help="view: embed full record text (a private copy)")
    a = ap.parse_args(argv)
    if a.data:
        os.environ["CASCADE_RECOVERY_DATA"] = a.data
    try:
        commit = C.snapshot_id(a.snapshot)
        snap = C.snapshot_dir(commit)
        if snap.is_symlink() or snap.parent.is_symlink():
            raise ValueError("snapshot must be a retained input directory")
        digest = inputs_store.verify(snap, a.manifest_sha256)
        if a.command == "verify":
            print(f"verified {commit}: manifest sha256 {digest}")
            return 0
        if C.pins(commit)["runtime"] != inputs_store.runtime(snap):
            raise ValueError("run replay with the Python and Git versions recorded in pins.json")
        if a.stages and a.command != "map":
            ap.error("--stages is available for map only")
        if a.command in ("map", "replay"):
            stages = a.stages.split(",") if a.stages else None
            if stages and set(stages) - {name for name, _ in STAGES}:
                ap.error("unknown stage in --stages")
            return map_to(commit, C.map_dir(a.out_name or commit), stages, a.with_text)
        res = cmd_rerun(commit) if a.command == "rerun" else cmd_change(commit, a.record)
        print(json.dumps(res, indent=1, ensure_ascii=False))
        return 0 if res["ok"] else 1
    except (OSError, ValueError) as e:
        ap.exit(1, f"recovery {a.command}: {e}\n")


if __name__ == "__main__":
    sys.exit(main())

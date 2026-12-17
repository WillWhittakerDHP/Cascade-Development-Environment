#!/usr/bin/env python3
"""Run the recovery map's stages over one pinned snapshot, and check that it behaves on a rerun (CE-35).

    run.py map [--snapshot COMMIT] [--stages a,b] [--with-text]     every stage in order; stops at the first failure
    run.py rerun [--snapshot COMMIT]            the same snapshot twice, into two scratch directories: every output
                                                file must be byte-identical
    run.py change [--snapshot COMMIT] [--record ID]
                                                one record's text and revision changed in a scratch copy of the
                                                snapshot: which findings and decisions change, and do they all
                                                involve that record
    run.py pull                                 take a new snapshot (the only step that uses the network)

Everything is read-only towards its sources. The checks write `checks.json` beside the map and nothing else."""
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

# (name, script, needs the snapshot's records).  Order matters: baseline reads the stages before it, decide reads
# every finding, view reads everything.
STAGES = [("account", "account.py"), ("objects", "objects.py"), ("text", "text.py"), ("names", "names.py"),
          ("baseline", "baseline.py"), ("decide", "decide.py"), ("view", "view.py")]


def run_stage(script, commit, env, extra=()):
    cmd = [sys.executable, "-B", str(HERE / script), "--snapshot", commit, *extra]
    r = subprocess.run(cmd, env=env, capture_output=True, text=True)
    return r.returncode, (r.stdout + r.stderr).strip()


def run_map(commit, env=None, stages=None, quiet=False, extra=None):
    env = dict(env or os.environ)
    results = []
    for name, script in STAGES:
        if stages and name not in stages:
            continue
        if not (HERE / script).is_file():
            results.append({"stage": name, "status": "absent"})
            if not quiet:
                print(f"{name}: not present in this checkout")
            continue
        code, out = run_stage(script, commit, env, (extra or {}).get(name, ()))
        results.append({"stage": name, "status": "ok" if code == 0 else f"failed ({code})",
                        "tail": out.splitlines()[-12:]})
        if not quiet:
            print(f"{name}: {'ok' if code == 0 else 'FAILED'}")
            for line in out.splitlines()[-12:]:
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
        if p.name == "records.jsonl" and mutate:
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
            out[str(p.relative_to(root))] = C.text_digest(p.read_bytes().decode("utf-8", "replace"), 32)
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
    return dict(os.environ, CASCADE_RECOVERY_DATA=str(root))


def cmd_rerun(commit):
    with tempfile.TemporaryDirectory() as a, tempfile.TemporaryDirectory() as b:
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

    with tempfile.TemporaryDirectory() as a, tempfile.TemporaryDirectory() as b:
        ra, rb = scratch_root(commit, a), scratch_root(commit, b, mutate)
        run_map(commit, env_for(ra), quiet=True)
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
           "ok": bool(fa) and not any(s["status"].startswith("failed") for s in sb)}
    res["reading"] = ("A finding that changed without naming the record is one that aggregates over the population "
                      "(a total, a vocabulary term, a repeated paragraph); each is listed so it can be read.")
    return res


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("command", choices=("map", "rerun", "change", "pull"))
    ap.add_argument("--snapshot")
    ap.add_argument("--stages")
    ap.add_argument("--record")
    ap.add_argument("--with-text", action="store_true", help="view: embed full record text (a private copy)")
    a = ap.parse_args()
    if a.command == "pull":
        return subprocess.call([sys.executable, "-B", str(HERE / "pull.py")])
    commit = a.snapshot or C.latest_snapshot()
    if not commit:
        sys.exit("no snapshot: run `run.py pull` first")
    if a.command == "map":
        extra = {"view": ("--with-text",)} if a.with_text else None
        res = run_map(commit, stages=a.stages.split(",") if a.stages else None, extra=extra)
        return 1 if any(s["status"].startswith("failed") for s in res) else 0
    res = cmd_rerun(commit) if a.command == "rerun" else cmd_change(commit, a.record)
    path = C.map_dir(commit) / "checks.json"
    prior = json.loads(path.read_text(encoding="utf-8")) if path.is_file() else {}
    prior[res["check"]] = res
    C.write_json(path, prior)
    print(json.dumps(res, indent=1, ensure_ascii=False))
    return 0 if res["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())

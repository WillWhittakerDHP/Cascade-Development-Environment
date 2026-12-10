#!/usr/bin/env python3
"""Build a registered computational build of a Cascade release into the shared, read-only foundation store.

    foundation_build.py REPO BUILD_NAME STORE [--force]        e.g. BUILD_NAME = 1.0.0+lean4.36.0

Run as cascade-lean with ELAN_HOME set. Steps, each recorded in the identity file:
  1. resolve the registered build (VERSIONS.json cascade.builds, via scripts/cascade_versions.py) and the exact
     source pin of its release;
  2. extract the pinned archive and verify every native file against its manifest (the research runner's
     own verify_source); nothing outside the manifest is admitted;
  3. copy NATIVE/LEAN to a deployment project and apply ONLY the registered adaptation (toolchain and Mathlib
     pins); .lean files are never edited — a content check proves it;
  4. fetch Mathlib's official compiled cache (the complete library, not only the import closure) and run
     `lake build` for the project's default targets, recording every failing module; zero-pad any `.hash` file
     the cache wrote short (lake_hashes.py), which Lake would otherwise rewrite in the read-only store;
  5. publish atomically as STORE/<build_id> (read-only) and point STORE/<name> at it.

The build id binds source archive, native manifest, toolchain commit and the exact Lake inputs. A failed
build is published too (status "incompatible") so its evidence is inspectable, but is never selectable.
"""
import hashlib, importlib.util, json, os, re, shutil, subprocess, sys, tempfile, time, zipfile
from pathlib import Path


def sha(p):
    with open(p, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def canon(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":")).encode()


def run(argv, cwd, log, env):
    t0 = time.time()
    with open(log, "ab") as f:
        f.write(f"\n$ {' '.join(argv)}\n".encode())
        p = subprocess.run(argv, cwd=cwd, env=env, stdout=f, stderr=subprocess.STDOUT)
    return p.returncode, round(time.time() - t0, 1)


def lake_check(project, env, log_path):
    """Lake's standard native check of a built project (E2): build (already done), export, replay through Lean's
    kernel inside Lake's own sandbox, and the axiom audit. Recorded, never selecting: a build's status comes from its
    compile. `accepted` needs exit 0 and Lake's own verdict line."""
    t0 = time.time()
    with open(log_path, "w") as f:
        p = subprocess.run(["lake", "check"], cwd=project, env={**env, "LEAN_ABORT_ON_PANIC": "1"},
                           stdout=f, stderr=subprocess.STDOUT)
    out = Path(log_path).read_text(errors="replace")
    verdict = next((l.strip() for l in out.splitlines() if "kernel accepts the solution" in l
                    or "kernel rejects" in l or "rejected" in l.lower()), None)
    axioms = next((l.strip() for l in out.splitlines() if l.strip().startswith("Uses axioms")), None)
    return {"command": "lake check", "exit": p.returncode, "secs": round(time.time() - t0, 1),
            "accepted": p.returncode == 0 and bool(verdict and "accepts" in verdict),
            "verdict_line": verdict, "axioms_line": axioms,
            "tail": [l for l in out.splitlines() if l.strip()][-8:],
            "checked_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}


def lean_tree_digest(root):
    rows = []
    for d, dirs, names in os.walk(root):
        dirs[:] = [x for x in dirs if x != ".lake"]
        for n in names:
            if n.endswith(".lean"):
                p = Path(d) / n
                rows.append(f"{sha(p)}  {p.relative_to(root).as_posix()}")
    return hashlib.sha256("\n".join(sorted(rows)).encode()).hexdigest(), len(rows)


def main():
    if sys.argv[1:2] == ["--lake-check"]:
        # Backfill for a build made before E2 (step 50): PROJECT is a writable overlay of the stored project; writes
        # the record as JSON to OUT. Root adds it to identity.json.
        project, out = Path(sys.argv[2]), Path(sys.argv[3])
        elan = Path(os.environ["ELAN_HOME"])
        env = {"PATH": f"{elan}/bin:/usr/bin:/bin", "HOME": os.environ.get("HOME", "/tmp"), "ELAN_HOME": str(elan),
               "LANG": "C.UTF-8"}
        rec = lake_check(project, env, out.with_suffix(".log"))
        rec["backfilled"] = True
        out.write_text(json.dumps(rec, indent=1) + "\n"); print(json.dumps({k: rec[k] for k in ("exit", "secs", "accepted")}))
        return 0
    repo, name, store = Path(sys.argv[1]).resolve(), sys.argv[2], Path(sys.argv[3]).resolve()
    force = "--force" in sys.argv
    cvs = importlib.util.spec_from_file_location("cascade_versions", repo / "scripts/cascade_versions.py")
    cv = importlib.util.module_from_spec(cvs); cvs.loader.exec_module(cv)
    b = cv.build(name, cv.load(repo))
    spec = {k: b[k] for k in ("release", "toolchain", "mathlib_rev", "adaptation", "status")}
    tool, src = b["toolchain_pin"], b["source_pin"]
    elan = Path(os.environ["ELAN_HOME"])
    env = {"PATH": f"{elan}/bin:/usr/bin:/bin", "HOME": os.environ.get("HOME", "/tmp"), "ELAN_HOME": str(elan),
           "LANG": "C.UTF-8"}

    spec_r = importlib.util.spec_from_file_location("research_lean", repo / "scripts/research-lean.py")
    rl = importlib.util.module_from_spec(spec_r); spec_r.loader.exec_module(rl)

    archive = repo / src["archive"]
    if sha(archive) != src["archive_sha256"]:
        raise SystemExit("archive digest differs from its pin")
    store.mkdir(parents=True, exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix=f".stage-{name}-", dir=store))
    log = stage / "build.log"
    ident = {"schema": "CASCADE-FOUNDATION-BUILD-1", "name": name, "release": spec["release"], "spec": spec, "toolchain": tool,
             "source": {k: src[k] for k in ("id", "archive", "archive_sha256", "native_manifest_sha256", "native_files")},
             "repo_commit": os.environ.get("CASCADE_REPO_COMMIT", ""),
             "host": os.uname().nodename, "started_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}
    try:
        with zipfile.ZipFile(archive) as z:
            if any(Path(i.filename).is_absolute() or ".." in Path(i.filename).parts for i in z.infolist()):
                raise SystemExit("unsafe archive path")
            z.extractall(stage / "source")
        rl.verify_source(stage / "source", {"native_manifest_sha256": src["native_manifest_sha256"],
                                            "native_files": src["native_files"]})
        before, n_lean = lean_tree_digest(stage / "source/NATIVE/LEAN")
        project = stage / "project"
        shutil.copytree(stage / "source/NATIVE/LEAN", project)
        adapted = []
        want_tc = tool["elan"]
        if (project / "lean-toolchain").read_text().strip() != want_tc:
            (project / "lean-toolchain").write_text(want_tc + "\n"); adapted.append("lean-toolchain")
        lf = project / "lakefile.toml"
        text = lf.read_text()
        new = re.sub(r'(?m)^(rev = ")[0-9a-f]{40}(")', lambda m: m[1] + spec["mathlib_rev"] + m[2], text, count=1)
        if new != text:
            lf.write_text(new); adapted.append("lakefile.toml Mathlib rev")
        steps = {}
        if adapted:
            steps["lake update mathlib"] = run(["lake", "update", "mathlib"], project, log, env); adapted.append("lake-manifest.json (Lake)")
        after, _ = lean_tree_digest(project)
        if after != before:
            raise SystemExit("a .lean file changed during adaptation; refusing")
        ident["adaptation_applied"] = adapted
        ident["lean_files"] = {"count": n_lean, "tree_sha256": before, "unchanged": True}
        ident["lean_version"] = subprocess.run(["lake", "env", "lean", "--version"], cwd=project, env=env,
                                               capture_output=True, text=True).stdout.strip()
        if f"commit {tool['lean_commit']}" not in ident["lean_version"]:
            raise SystemExit(f"toolchain mismatch: {ident['lean_version']}")
        steps["lake exe cache get"] = run(["lake", "exe", "cache", "get"], project, log, env)
        steps["lake build"] = run(["lake", "build"], project, log, env)
        ident["steps"] = {k: {"exit": v[0], "secs": v[1]} for k, v in steps.items()}
        out = log.read_text(errors="replace")
        ident["failed_modules"] = sorted(set(re.findall(r"(?m)^✖ \[\d+/\d+\] Building (\S+)", out)))
        ident["errors"] = sorted(set(re.findall(r"(?m)^error: (.{0,300})", out)))[:50]
        ok = all(v[0] == 0 for v in steps.values())
        ident["status"] = "verified-build" if ok else "incompatible"
        man = json.loads((project / "lake-manifest.json").read_text())
        ident["packages"] = {p["name"]: p.get("rev") for p in man["packages"]}
        key = {"source": ident["source"], "lean_commit": tool["lean_commit"],
               "lakefile_sha256": sha(lf), "manifest_sha256": sha(project / "lake-manifest.json"),
               "toolchain_file": want_tc}
        ident["build_id"] = f"{name}-{hashlib.sha256(canon(key)).hexdigest()[:16]}"
        ident["release"] = spec["release"]
        ident["build_key_inputs"] = key
        lp = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=project, env=env, capture_output=True,
                            text=True).stdout.strip()
        def rel(p):
            q = Path(p).resolve() if Path(p).is_absolute() else (project / p).resolve()
            return q.relative_to(project.resolve()).as_posix() if q.is_relative_to(project.resolve()) else str(q)
        ident["lean_path"] = [rel(p) for p in lp.split(os.pathsep) if p]
        ident["verification_kind"] = ("fresh compile of the foundation's own modules on this host; Mathlib and "
                                      "dependencies restored from Mathlib's official cache (trusted, not replayed)")
        # Before the tree is sealed: zero-pad `.hash` files the cache unpack wrote short, or Lake rewrites them on
        # first use and fails on the read-only store (lake_hashes.py).
        lh = importlib.util.spec_from_file_location("lake_hashes", Path(__file__).with_name("lake_hashes.py"))
        lake_hashes = importlib.util.module_from_spec(lh); lh.loader.exec_module(lake_hashes)
        hn = lake_hashes.normalize(project)
        ident["hash_files"] = {"scanned": hn["scanned"], "repaired": [r["file"] for r in hn["repaired"]],
                               "unrepairable": hn["unrepairable"]}
        if ok:
            # The standard native check while the project is still writable (Lake writes its export under .lake).
            ident["lake_check"] = lake_check(project, env, stage / "lake-check.log")
        ident["finished_at"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        (stage / "identity.json").write_text(json.dumps(ident, indent=1) + "\n")
        dest = store / ident["build_id"]
        if dest.exists():
            if not force:
                print(json.dumps({"exists": str(dest), "status": ident["status"]})); shutil.rmtree(stage); return 0
            subprocess.run(["chmod", "-R", "u+w", str(dest)]); shutil.rmtree(dest)
        shutil.rmtree(stage / "source")
        subprocess.run(["chmod", "-R", "a+rX,go-w,u-w", str(stage)], check=True)
        stage.chmod(0o755)
        os.rename(stage, dest)
        link = store / name
        tmp = store / f".{name}.lnk"
        if tmp.is_symlink(): tmp.unlink()
        tmp.symlink_to(ident["build_id"]); os.replace(tmp, link)
        print(json.dumps({**{k: ident[k] for k in ("build_id", "status", "failed_modules", "steps", "lean_version")},
                          "lake_check": {k: (ident.get("lake_check") or {}).get(k) for k in ("exit", "secs", "accepted")}},
                         indent=1))
        return 0 if ok else 2
    except BaseException:
        (stage / "identity.json").write_text(json.dumps(ident, indent=1) + "\n")
        print(f"build stage kept for inspection: {stage}", file=sys.stderr)
        raise


if __name__ == "__main__":
    sys.exit(main())

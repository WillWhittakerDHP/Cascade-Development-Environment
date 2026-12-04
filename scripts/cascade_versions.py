#!/usr/bin/env python3
"""Resolve Cascade releases and computational builds from VERSIONS.json — the one place that does.

    python3 -I scripts/cascade_versions.py                  # the active release, its source and ordinary build
    python3 -I scripts/cascade_versions.py --release 1.0.0  # a named release
    python3 -I scripts/cascade_versions.py --build NAME     # a named build (explicit historical/alternative work)
    python3 -I scripts/cascade_versions.py --check          # registry rules for every release (exit 1 on a breach)

Importable: active_release(), release(v), build(name), ordinary_build(v), check(), source_pin(source_id).
"""
import argparse, json, sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]


class VersionError(Exception):
    pass


def load(repo=REPO):
    return json.loads((Path(repo) / "VERSIONS.json").read_text())


def source_pin(source_id, v=None):
    """The exact archive pin for a historical source identity (N, N-r2, …); never renamed."""
    v = v or load()
    f = (v.get("foundations") or {}).get(source_id)
    if f is None:
        raise VersionError(f"no source pin for {source_id} (VERSIONS.json foundations)")
    return {"id": source_id, **{k: f[k] for k in ("archive", "archive_sha256", "native_manifest_sha256", "native_files")},
            **({"source_commit": f["source_commit"]} if f.get("source_commit") else {}),
            "build_key": f["runtime"]["build_key"], "receipt": f.get("receipt")}


def active_release(v=None):
    v = v or load()
    return v["cascade"]["active_release"]


def release(version=None, v=None):
    v = v or load()
    version = version or active_release(v)
    rel = v["cascade"]["releases"].get(version)
    if rel is None:
        raise VersionError(f"unknown Cascade release {version}")
    return {"version": version, **rel, "source_pin": source_pin(rel["source"], v)}


def build(name, v=None):
    v = v or load()
    b = v["cascade"]["builds"].get(name)
    if b is None:
        raise VersionError(f"unknown build {name}")
    return {"name": name, **b, "toolchain_pin": v["toolchains"][b["toolchain"]],
            "source_pin": source_pin(v["cascade"]["releases"][b["release"]]["source"], v)}


def ordinary_build(version=None, v=None):
    """The build the release names as `ordinary_build` (notes T-1): an explicit choice, the Owner's.

    A build's `status` says only what happened when it was built (verified, candidate, incompatible); it never
    selects. The named build must be listed under the release and be `verified`; anything else is an error,
    never a fallback to another build."""
    v = v or load()
    rel = release(version, v)
    name = rel.get("ordinary_build")
    if not name:
        raise VersionError(f"release {rel['version']} names no ordinary_build (VERSIONS.json)")
    if name not in rel["builds"]:
        raise VersionError(f"release {rel['version']}: ordinary_build {name} is not listed in its builds")
    status = v["cascade"]["builds"][name]["status"]
    if status != "verified":
        raise VersionError(f"release {rel['version']}: ordinary_build {name} has status {status}, not verified")
    return build(name, v)


def check(v=None):
    """Registry rules for every release; returns a list of breaches (empty = consistent)."""
    v = v or load()
    c, bad = v["cascade"], []
    if c.get("active_release") not in c.get("releases", {}):
        bad.append(f"active_release {c.get('active_release')} is not a registered release")
    for ver, rel in c.get("releases", {}).items():
        for name in rel.get("builds", []):
            b = c["builds"].get(name)
            if b is None:
                bad.append(f"release {ver} lists unknown build {name}")
            elif b.get("release") != ver:
                bad.append(f"build {name} belongs to release {b.get('release')}, listed under {ver}")
            elif b.get("toolchain") not in v.get("toolchains", {}):
                bad.append(f"build {name} names unregistered toolchain {b.get('toolchain')}")
        if rel.get("status") == "adopted" or ver == c.get("active_release"):
            try:
                ordinary_build(ver, v)
            except VersionError as e:
                bad.append(str(e))
        elif rel.get("ordinary_build"):
            bad.append(f"release {ver} is {rel.get('status')}, not adopted, but names an ordinary_build")
    return bad


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--release"); ap.add_argument("--build"); ap.add_argument("--repo", default=REPO)
    ap.add_argument("--check", action="store_true")
    a = ap.parse_args()
    v = load(a.repo)
    if a.check:
        bad = check(v)
        print(json.dumps({"ok": not bad, "breaches": bad}, indent=1)); return 1 if bad else 0
    try:
        if a.build:
            out = build(a.build, v)
        else:
            rel = release(a.release, v)
            out = {"active_release": active_release(v), "release": rel, "ordinary_build": ordinary_build(rel["version"], v)["name"]}
    except VersionError as e:
        print(json.dumps({"ok": False, "error": str(e)})); return 1
    print(json.dumps(out, indent=1)); return 0


if __name__ == "__main__":
    sys.exit(main())

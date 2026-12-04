#!/usr/bin/env python3
"""Resolve Cascade releases and computational builds from VERSIONS.json — the one place that does.

    python3 -I scripts/cascade_versions.py                  # the active release, its source and ordinary build
    python3 -I scripts/cascade_versions.py --release 1.0.0  # a named release
    python3 -I scripts/cascade_versions.py --build NAME     # a named build (explicit historical/alternative work)

Importable: active_release(), release(v), build(name), ordinary_build(v), source_pin(source_id).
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
    """First verified build listed for the release. Explicit order; no fallback to unlisted builds."""
    v = v or load()
    rel = release(version, v)
    for name in rel["builds"]:
        if v["cascade"]["builds"][name]["status"] == "verified":
            return build(name, v)
    raise VersionError(f"release {rel['version']} has no verified build")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--release"); ap.add_argument("--build"); ap.add_argument("--repo", default=REPO)
    a = ap.parse_args()
    v = load(a.repo)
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

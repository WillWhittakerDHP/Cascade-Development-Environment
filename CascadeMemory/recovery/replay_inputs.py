"""Capture the local inputs for offline recovery and verify a retained snapshot."""
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys

import common
import lean_index
import lean_pins
import names_scan
import names_table

SCHEMA = "cascade.recovery.snapshot/2"
REPO_INPUTS = ("CascadeMemory/subjects", "CascadeMemory/Corpus", "CascadeMemory/Inherited",
               "CascadeMemory/bridges", "VERSIONS.json")
MANIFEST = "manifest.json"


def sha256_file(path):
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def git(repo, *args, check=True, input=None):
    # Ignore the client process's checkout, substitutions, and Git settings.
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull, GIT_NO_REPLACE_OBJECTS="1",
               GIT_NO_LAZY_FETCH="1", LC_ALL="C")
    r = subprocess.run(["git", "-C", str(repo), *args], input=input, capture_output=True, env=env)
    if check and r.returncode:
        raise ValueError(f"git {args[0]} in {repo}: {r.stderr.decode('utf-8', 'replace').strip()}")
    return r.stdout if r.returncode == 0 else b""


def commit(repo, rev, required=True):
    return git(repo, "rev-parse", "--verify", "--end-of-options", f"{rev}^{{commit}}",
               check=required).decode().strip() or None


def capture_repository(source, out, records, rev, atlas_ref, design_ref):
    """Keep the exact object graph the stages read, without the source checkout's remotes or config."""
    if git(source, "rev-parse", "--is-shallow-repository").strip() == b"true":
        raise ValueError("the recovery repository must have full history")
    head = commit(source, rev)
    refs = {}
    for line in git(source, "for-each-ref", "--format=%(refname) %(objectname)", "refs/remotes", "refs/tags").decode().splitlines():
        name, oid = line.split()
        if not name.endswith("/HEAD"):
            refs[name] = oid
    named = {key: commit(source, ref, required=False) if ref != "none" else None
             for key, ref in (("atlas", atlas_ref), ("design", design_ref))}
    cited = {short: commit(source, short, required=False) for short in sorted(lean_pins.cited_commits(records))}
    roots = {**refs, "refs/recovery/input/head": head}
    roots.update((f"refs/recovery/input/{k}", v) for k, v in named.items() if v)
    roots.update((f"refs/recovery/citations/{s}", v) for s, v in cited.items() if v)
    history = out / "history.git"
    history.mkdir()
    git(history, "init", "--bare", "--quiet", "--template=")
    # Only retained roots are fetched. The bare repository is standalone and has no remote configured.
    git(history, "fetch", "--quiet", "--no-tags", "--no-write-fetch-head", "--no-recurse-submodules",
        "--no-auto-maintenance", "--stdin", str(source.resolve()),
        input="".join(f"{oid}:{ref}\n" for ref, oid in sorted(roots.items())).encode())
    git(history, "update-ref", "--no-deref", "HEAD", head)
    if (history / "shallow").exists():
        raise ValueError("captured recovery history is shallow")

    files = {}
    tree = names_scan.GitTree(history, head)
    def wanted(path):
        return any(path == rel or path.startswith(rel + "/") for rel in REPO_INPUTS)
    try:
        for path, _ in tree.skipped:
            if wanted(path):
                raise ValueError(f"recovery repository input must be a regular file: {path}")
        for rel in tree.paths():
            if wanted(rel):
                target = out / "repo" / rel
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(tree.read(rel))
                files[rel] = sha256_file(target)
    finally:
        tree.close()
    return {"commit": head, "refs": lean_index.Git(history).refs(), "atlas": named["atlas"], "design": named["design"],
            "atlas_ref": atlas_ref, "design_ref": design_ref, "cited_commits": cited, "files": files,
            "inputs_modified_in_working_tree": False}


DEFAULT_DESIGN = "origin/" + names_table.DESIGN_REF


def foundation_source(path):
    root = pathlib.Path(path)
    if (root / "NATIVE" / "LEAN").is_dir():
        return root / "NATIVE" / "LEAN", root
    if root.is_dir() and any((root / f).is_file() for f in ("lakefile.toml", "lakefile.lean")):
        native = root.parent.parent if root.parent.name == "NATIVE" and root.name == "LEAN" else None
        return root, native
    raise ValueError("foundation input must be a native bundle or the Lean project directory")


def foundation_id(value):
    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._+-]*", value or ""):
        raise ValueError("give the selected foundation's release or bundle identifier with --foundation-id")
    return value


def capture_foundation(path, label, out, expected_native, identity=None):
    if not path:
        return None
    lean, bundle = foundation_source(path)
    label = foundation_id(label)
    target = out / "foundation" / label
    dest = target / "NATIVE" / "LEAN"
    dest.mkdir(parents=True)
    n = 0
    for parent, dirs, files in os.walk(lean):
        # The server mounts the live workspace at the Lean project’s top-level W.
        dirs[:] = sorted(d for d in dirs
                         if d not in (".git", ".lake") and not (pathlib.Path(parent) == lean and d == "W"))
        for name in dirs:
            if (pathlib.Path(parent) / name).is_symlink():
                raise ValueError(f"symlink in recovery foundation source: {pathlib.Path(parent) / name}")
        for name in sorted(files):
            if name.endswith(".lean") or name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
                source = pathlib.Path(parent) / name
                if source.is_symlink() or not source.is_file():
                    raise ValueError(f"foundation input must be a regular file: {source}")
                dst = dest / source.relative_to(lean)
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source, dst)
                n += 1
    if not n:
        raise ValueError("no foundation source inputs found")
    if bundle and (bundle / "NATIVE" / "BENCH").is_dir():
        (target / "NATIVE" / "BENCH").mkdir()
    pin = {"id": label, "source_files": n}
    native = bundle / "NATIVE_MANIFEST.sha256" if bundle else None
    if native and native.is_file():
        shutil.copyfile(native, target / native.name)
        pin["native_manifest_sha256"] = sha256_file(target / native.name)
        if expected_native and pin["native_manifest_sha256"] != expected_native:
            raise ValueError("foundation native manifest does not match the adopted release in VERSIONS.json")
        manifest = {}
        for row in (target / native.name).read_text(encoding="utf-8").splitlines():
            digest, _, rel = row.partition("  ")
            if rel.startswith("./LEAN/"):
                manifest[rel.removeprefix("./LEAN/")] = digest
        for source in dest.rglob("*"):
            if source.is_file():
                rel = source.relative_to(dest).as_posix()
                if manifest.get(rel) != sha256_file(source):
                    raise ValueError(f"foundation source differs from its native manifest: {rel}")
    if identity:
        info = json.loads(pathlib.Path(identity).read_text(encoding="utf-8"))
        source = info["source"]
        key = info["build_key_inputs"]
        rows = sorted(f"{sha256_file(p)}  {p.relative_to(dest).as_posix()}" for p in dest.rglob("*.lean"))
        if (info.get("schema") != "CASCADE-FOUNDATION-BUILD-1"
                or info["lean_files"]["tree_sha256"] != common.text_digest("\n".join(rows), 64)
                or sha256_file(dest / "lakefile.toml") != key["lakefile_sha256"]
                or sha256_file(dest / "lake-manifest.json") != key["manifest_sha256"]
                or (dest / "lean-toolchain").read_text(encoding="utf-8").strip() != key["toolchain_file"]):
            raise ValueError("foundation Lean project differs from its build identity")
        if expected_native and source.get("native_manifest_sha256") != expected_native:
            raise ValueError("foundation build identity differs from the adopted source in VERSIONS.json")
        common.write_json(target / "identity.json", info)
        pin.update(build_id=info["build_id"], build_name=info["name"], build_status=info["status"],
                   native_manifest_sha256=source["native_manifest_sha256"])
    return pin


def foundation_dir(snap, pins):
    f = pins.get("foundations") or []
    return snap / "foundation" / foundation_id(f[0]["id"]) if f else None


def entries(snap):
    result = {}
    for parent, dirs, files in os.walk(snap):
        for name in sorted(dirs + files):
            p = pathlib.Path(parent) / name
            rel = p.relative_to(snap).as_posix()
            if p.is_symlink():
                raise ValueError(f"unexpected snapshot symlink: {rel}")
            if rel != MANIFEST:
                if p.is_dir():
                    result[rel] = None
                elif p.is_file():
                    result[rel] = sha256_file(p)
                else:
                    raise ValueError(f"unexpected snapshot file type: {rel}")
    return result


def instrument():
    root = pathlib.Path(__file__).resolve().parent
    return {p.name: sha256_file(p) for p in sorted(root.iterdir()) if p.suffix in (".py", ".html")}


def seal(snap):
    common.write_json(snap / MANIFEST, entries(snap))


def runtime(repo):
    return {"python": sys.version.split()[0], "git": git(repo, "--version").decode().strip()}


def verify(snap, digest=None):
    manifest = snap / MANIFEST
    if not manifest.is_file() or manifest.is_symlink():
        raise ValueError("this snapshot has no sealed replay inputs; capture a new snapshot for exact replay")
    if digest and sha256_file(manifest) != digest:
        raise ValueError("snapshot manifest does not match the retained digest")
    expected = json.loads(manifest.read_text(encoding="utf-8"))
    actual = entries(snap)
    mismatches = sorted(p for p in actual.keys() | expected.keys()
                        if p not in actual or p not in expected or actual[p] != expected[p])
    if mismatches:
        raise ValueError("snapshot inputs changed or are missing: " + ", ".join(mismatches[:8]))
    pins = json.loads((snap / "pins.json").read_text(encoding="utf-8"))
    if pins.get("schema") != SCHEMA or pins.get("snapshot_id") != snap.name or not (snap / "READY").is_file():
        raise ValueError("this snapshot is incomplete or has the wrong name or schema")
    if pins.get("instrument") != instrument():
        raise ValueError("run replay with the recovery instrument version recorded in pins.json")
    return sha256_file(manifest)

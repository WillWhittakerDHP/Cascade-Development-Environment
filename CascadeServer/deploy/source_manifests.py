"""Lay NATIVE_MANIFEST.sha256 beside every registered build in the store, out of the source archive the build names.

  source_manifests.py REPO STORE
The archive and the manifest are checked against the digests in the build's identity.json.  A manifest already there
is left alone, and so is a build (`<registered name>-<server hash>`) whose name VERSIONS.json does not register: its
source need not be here."""
import hashlib
import json
import os
import sys
import zipfile
from pathlib import Path


def lay(repo, build):
    source = json.loads((build / "identity.json").read_text())["source"]
    archive = Path(repo) / source["archive"]
    if hashlib.sha256(archive.read_bytes()).hexdigest() != source["archive_sha256"]:
        raise SystemExit(f"{archive}: not the archive {build.name} was built from")
    with zipfile.ZipFile(archive) as z:
        manifest = z.read("NATIVE_MANIFEST.sha256")
    if hashlib.sha256(manifest).hexdigest() != source["native_manifest_sha256"]:
        raise SystemExit(f"{archive}: not the manifest {build.name} names")
    part = build / ".NATIVE_MANIFEST.part"
    part.write_bytes(manifest)
    part.chmod(0o444)
    os.replace(part, build / "NATIVE_MANIFEST.sha256")


if __name__ == "__main__":
    repo, store = sys.argv[1:]
    registered = json.loads((Path(repo) / "VERSIONS.json").read_text())["cascade"]["builds"]
    for build in sorted(p for p in Path(store).iterdir() if p.is_dir() and not p.is_symlink() and p.name[0] != "."):
        if {build.name, build.name.rsplit("-", 1)[0]} & registered.keys() and (build / "project").is_dir() and (build / "identity.json").is_file() \
                and not (build / "NATIVE_MANIFEST.sha256").exists():
            lay(repo, build)
            print(f"[50] {build.name}: source manifest laid down")

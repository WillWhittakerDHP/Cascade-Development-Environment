#!/usr/bin/env python3
"""Package a native tree as a Cascade source archive, deterministically.

usage: python3 -I -B package_candidate.py NATIVE_DIR OUT.zip

Writes NATIVE_MANIFEST.sha256 (sha256 of every file under NATIVE/, `./path`, LC_ALL=C order — N's format) and a ZIP
holding NATIVE_MANIFEST.sha256 and NATIVE/** with sorted entries, a fixed even-second timestamp, mode 0644 and no
directory entries (N's layout).  Refuses bytecode, __pycache__, .lake and symlinks.  Prints the identities.

Reproducibility scope.  The manifest and every uncompressed entry depend only on the tree.  The DEFLATE stream, and so
the archive digest, also depends on the zlib in use: CPython 3.13.18 with zlib-ng 1.3.1 (the producer of N-r1 and N-r2)
reproduces the published archives byte for byte; the commissioner's CPython 3.12.16/zlib 1.3.2 and 3.13.5/zlib 1.3.1
gave identical entries but different compressed bytes.  Bind identity to the native manifest; treat the archive digest
as the identity of these particular bytes, with the producer recorded beside them.
"""
import hashlib, json, os, sys, zipfile
from pathlib import Path

STAMP = (2026, 12, 2, 0, 0, 0)          # even seconds: ZIP's 2-second resolution cannot shift it
native, out = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
files = []
for dp, dns, fns in os.walk(native):
    dns[:] = sorted(d for d in dns if d != ".lake")
    for f in fns:
        p = Path(dp) / f
        rel = p.relative_to(native).as_posix()
        if p.is_symlink() or f.endswith(".pyc") or "__pycache__" in rel.split("/"):
            sys.exit(f"refused: {rel}")
        files.append(rel)
files.sort(key=lambda s: ("./" + s).encode())
h = lambda b: hashlib.sha256(b).hexdigest()
manifest = "".join(f"{h((native / r).read_bytes())}  ./{r}\n" for r in files).encode()
out.parent.mkdir(parents=True, exist_ok=True)
with zipfile.ZipFile(out, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as z:
    def put(name, data):
        zi = zipfile.ZipInfo(name, STAMP); zi.compress_type = zipfile.ZIP_DEFLATED
        zi.external_attr = 0o100644 << 16; zi.create_system = 3
        z.writestr(zi, data)
    for r in files:
        put(f"NATIVE/{r}", (native / r).read_bytes())
    put("NATIVE_MANIFEST.sha256", manifest)
(out.parent / "NATIVE_MANIFEST.sha256").write_bytes(manifest)
print(json.dumps({"archive": out.name, "archive_sha256": h(out.read_bytes()), "archive_bytes": out.stat().st_size,
                  "native_manifest_sha256": h(manifest), "native_files": len(files)}, indent=1))

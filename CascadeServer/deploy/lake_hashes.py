#!/usr/bin/env python3
"""Normalize Lake `.hash` files in a compiled Lean project tree so Lake can read them without rewriting them.

    lake_hashes.py [--check] ROOT ...        ROOT: a foundation project, a shelf entry's packages, or any tree

Lake 4.36 reads a `.hash` file only if it holds exactly 16 hex digits (`Hash.ofHex?`), and always writes them
zero-padded (`lowerHexUInt64`). Mathlib's cache unpack writes some without their leading zero (a 64-bit hash
below 2^60 comes out as 15 digits; about 1 file in 16 has one). Lake treats such a file as missing, recomputes the
hash and writes the file. In the shared foundation and Mathlib shelf those trees are read-only to workspace users,
so the write fails with "permission denied (error code: 13)" and the whole `lake setup-file` fails (Beam's route
for `import Mathlib`, 10 Dec 2026: Mathlib.Topology.Order.Real, Analysis.Convex.Slope, RingTheory.Ideal.Basis on
1.0.1+lean4.36.0). Zero-padding gives exactly the hash Lake computes (checked against `computeFileHash` there).

A file is rewritten in place: same inode (so hard-linked shelf copies are repaired too, and overlays that use the
tree as their lower layer see it), same mode, owner and mtime. Content that is not 1-16 hex digits is reported as
unrepairable and left alone: only Lake can recompute it. --check reports without writing.
Prints a JSON summary; exit 0 when nothing malformed remains, 1 otherwise.
"""
import json, os, re, stat, sys
from pathlib import Path

GOOD = re.compile(rb"[0-9a-f]{16}")
SHORT = re.compile(rb"[0-9a-fA-F]{1,16}")


def _hash_files(root: Path):
    # every Lake build directory under ROOT: the project's own and each package's
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames.sort()
        for f in sorted(filenames):
            if f.endswith(".hash"):
                yield Path(dirpath) / f


def _rewrite_in_place(p: Path, data: bytes):
    st = p.stat()
    if not os.access(p, os.W_OK):
        os.chmod(p, st.st_mode | stat.S_IWUSR)        # owner (or root) only; mode restored below
    try:
        with open(p, "r+b") as f:
            f.write(data); f.truncate(); f.flush(); os.fsync(f.fileno())
    finally:
        os.chmod(p, stat.S_IMODE(st.st_mode))
        os.utime(p, ns=(st.st_atime_ns, st.st_mtime_ns))


def normalize(root, check=False):
    root = Path(root)
    out = {"root": str(root), "scanned": 0, "repaired": [], "unrepairable": [], "check_only": check}
    for p in _hash_files(root):
        out["scanned"] += 1
        raw = p.read_bytes()
        if GOOD.fullmatch(raw):
            continue
        rel = p.relative_to(root).as_posix()
        s = raw.strip()
        if SHORT.fullmatch(s):
            fixed = s.lower().rjust(16, b"0")
            if not check:
                _rewrite_in_place(p, fixed)
            out["repaired"].append({"file": rel, "was": raw.decode("ascii", "replace"), "now": fixed.decode()})
        else:
            out["unrepairable"].append({"file": rel, "content": raw[:40].decode("ascii", "replace")})
    return out


def main(argv):
    check = "--check" in argv
    roots = [a for a in argv if a != "--check"]
    if not roots:
        print(__doc__, file=sys.stderr); return 2
    results = [normalize(r, check) for r in roots]
    print(json.dumps(results, indent=1))
    bad = any(r["unrepairable"] or (check and r["repaired"]) for r in results)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

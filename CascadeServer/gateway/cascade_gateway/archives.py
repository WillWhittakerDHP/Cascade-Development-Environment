"""Exact historical ZIPs. The gateway serves only approved Lean members from each ZIP."""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import tempfile
import zipfile

PREFIX = "archive:sha256:"
BLOCKED = {"INPUTS", "CASE_BANK", "CASEBANK", "SECRETS", "LEDGER"}


def member_path(name):
    path = PurePosixPath(name)
    if (not name.endswith(".lean") or len(name) > 500 or name != path.as_posix() or path.is_absolute()
            or "\\" in name or any(x.startswith(".") or x.upper() in BLOCKED for x in path.parts)):
        raise ValueError("expected a relative historical Lean source member")
    return name


def read_member(z, name):
    matches = [i for i in z.infolist() if i.filename == member_path(name)]
    if len(matches) != 1:
        raise ValueError("missing or ambiguous archive member: " + name)
    info = matches[0]
    if info.file_size > 2_000_000 or stat.S_IFMT(info.external_attr >> 16) not in (0, stat.S_IFREG):
        raise ValueError("member must be a regular Lean file of at most 2 MB")
    return z.read(info)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def stage(shelf, src, expected, names):
    if not re.fullmatch("[a-f0-9]{64}", expected) or not names:
        raise ValueError("supply the archive SHA-256 and the approved Lean member paths")
    names = sorted(set(map(member_path, names)))
    shelf.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=shelf) as tmp:
        bundle = Path(tmp) / "entry"
        bundle.mkdir(mode=0o750)
        archive = bundle / "source.zip"
        shutil.copyfile(src, archive)
        if digest(archive) != expected:
            raise ValueError("archive SHA-256 differs from the supplied digest")
        with zipfile.ZipFile(archive) as z:
            for name in names:
                read_member(z, name)
        target = shelf / expected
        if target.exists():
            previous = set(json.loads((target / "members.json").read_text()))
            names = sorted(previous.union(names))
        manifest = bundle / "members.json"
        manifest.write_text(json.dumps(names, ensure_ascii=False))
        for file in (manifest, archive):
            file.chmod(0o640)
        if target.exists():
            os.replace(manifest, target / manifest.name)
        else:
            bundle.rename(target)
    return PREFIX + expected


if __name__ == "__main__":
    import sys
    if len(sys.argv) < 5:
        sys.exit("archive-stage needs SHELF ZIP SHA256 MEMBER [MEMBER ...]")
    print(stage(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3], sys.argv[4:]))

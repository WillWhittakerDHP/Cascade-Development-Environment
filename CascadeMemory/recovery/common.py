"""Shared helpers of the recovery map (CE-35): paths, canonical JSON, stable ids, the finding writer.

Standard library only. Every stage imports these instead of keeping its own copy, so ids and digests agree."""
import hashlib
import json
import os
import pathlib
import re
import stat

REPO = pathlib.Path(__file__).resolve().parents[2]
CLASSES = ("identity", "conditional", "similarity", "residue", "evidence", "placement", "naming", "release",
           "accounting")
WORK = ("mechanical", "specialist", "owner", "unexamined")
MEMBER_TYPES = ("card", "decl", "file", "name", "subject", "workspace", "commission")


def private_root(path):
    """Owner-only storage outside any Git working tree."""
    root = pathlib.Path(path).expanduser().resolve()
    if any((p / ".git").exists() or ((p / "HEAD").is_file() and (p / "objects").is_dir()
                                      and (p / "refs").is_dir()) for p in (root, *root.parents)):
        raise ValueError("recovery data must live outside Git working trees")
    root.mkdir(parents=True, mode=0o700, exist_ok=True)
    st = root.stat()
    if not stat.S_ISDIR(st.st_mode) or st.st_uid != os.getuid() or st.st_mode & 0o077:
        raise ValueError("recovery data directory must be owned by you and private (mode 0700)")
    return root


def data_root():
    path = os.environ.get("CASCADE_RECOVERY_DATA")
    if not path:
        raise ValueError("set CASCADE_RECOVERY_DATA to an explicit private recovery directory")
    return private_root(path)


def snapshot_id(value):
    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*", value or ""):
        raise ValueError("invalid recovery snapshot identifier")
    return value


def snapshot_dir(commit):
    return data_root() / "snapshot" / snapshot_id(commit)


def map_dir(commit):
    return data_root() / "map" / snapshot_id(commit)


def latest_snapshot():
    """The newest snapshot by its pins' pull time, or None. A stage takes --snapshot COMMIT to name one."""
    best = None
    root = data_root() / "snapshot"
    for p in sorted(root.glob("*/pins.json")) if root.is_dir() else []:
        pins = json.loads(p.read_text(encoding="utf-8"))
        if pins.get("schema") == "cascade.recovery.snapshot/2" and not (p.parent / "READY").is_file():
            continue
        when = pins.get("pulled_at", "")
        if best is None or when > best[0]:
            best = (when, p.parent.name)
    return best and best[1]


def canon(obj):
    """Canonical JSON text: sorted keys, no insignificant space, UTF-8 kept."""
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":"))


def digest(obj, n=16):
    return hashlib.sha256(canon(obj).encode("utf-8")).hexdigest()[:n]


def text_digest(text, n=16):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()[:n]


def member(type_, key, pin=None, label=None):
    if type_ not in MEMBER_TYPES:
        raise ValueError(f"member type {type_!r}")
    m = {"type": type_, "key": str(key)}
    if pin:
        m["pin"] = str(pin)
    if label:
        m["label"] = str(label)
    return m


def finding_id(kind, members):
    """Stable while the kind and the members' (type, key) are the same; pins and labels do not enter it."""
    keys = sorted({(m["type"], m["key"]) for m in members})
    return "f-" + digest([kind, keys], 12)


def grounds_digest(grounds):
    return digest(grounds, 16)


def finding(stage, kind, cls, members, grounds, summary, evidence=(), work="unexamined", group=None, reach=None,
            at_risk=None, example=None, needs=None):
    if cls not in CLASSES:
        raise ValueError(f"class {cls!r}")
    if work not in WORK:
        raise ValueError(f"work {work!r}")
    members = sorted(members, key=lambda m: (m["type"], m["key"]))
    f = {"id": finding_id(kind, members), "stage": stage, "kind": kind, "class": cls, "members": members,
         "grounds": grounds, "grounds_digest": grounds_digest(grounds), "summary": summary,
         "evidence": list(evidence), "work": work, "group": group or kind}
    for k, v in (("reach", reach), ("at_risk", at_risk), ("example", example), ("needs", needs)):
        if v:
            f[k] = v
    return f


def read_jsonl(path):
    with open(path, encoding="utf-8") as fh:
        return [json.loads(line) for line in fh if line.strip()]


def write_jsonl(path, rows, key="id"):
    """Sorted, one canonical object per line; refuses two rows with the same key (a finding is reported once)."""
    rows = sorted(rows, key=lambda r: str(r[key]))
    seen = set()
    for r in rows:
        if r[key] in seen:
            raise ValueError(f"{path}: two rows with {key} {r[key]}")
        seen.add(r[key])
    path = pathlib.Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name("." + path.name + ".tmp")
    tmp.write_text("".join(canon(r) + "\n" for r in rows), encoding="utf-8")
    os.replace(tmp, path)
    return len(rows)


def write_json(path, obj):
    path = pathlib.Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name("." + path.name + ".tmp")
    tmp.write_text(json.dumps(obj, sort_keys=True, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    os.replace(tmp, path)


def records(commit):
    return read_jsonl(snapshot_dir(commit) / "records.jsonl")


def pins(commit):
    return json.loads((snapshot_dir(commit) / "pins.json").read_text(encoding="utf-8"))

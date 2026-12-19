#!/usr/bin/env python3
"""CascadeResearch — Cascade's research memory.

Runs as cascade-research, sole owner of the record repository (/srv/cascade-research/repo) and its GitHub key.
Listens on a Unix socket that only the gateway's group can open; it has no TCP listener. The gateway passes the
authenticated principal's name with each request.

The memory is a set of Markdown records with YAML frontmatter under research/records/ in a Git checkout of the
memory's own private repository (branch CASCADE_RESEARCH_BRANCH). Git is the audit trail; this service is the
writer that enforces the record format (research/FORMAT.md): kinds, grades, relations, version pinning, what may
change and what may not. Every write validates the COMPLETE record set before committing, regenerates the views
under research/views/, commits, and pushes when a remote is configured. A write that would leave the set invalid
is rolled back and refused.

Writes are idempotent by request id (journal in requests/). Requests are serialized: one writer.

Endpoints (JSON over HTTP/1.1 on the socket): GET /status, /schema; POST /search, /get, /on, /history, /view,
/validate, /create, /relate, /maintain, /settle, /sync; the commission endpoints under /commission/ (open, status,
participant, handoff, return, mark, state, transcript, check). Every write names an open commission and an issued
participant (bind()).

    cascade_research_service.py            serve
    cascade_research_service.py init       create or clone the record repository (deploy step)
    cascade_research_service.py validate   validate the record set (exit 1 on errors)
"""
from __future__ import annotations

import copy, datetime as dt, hashlib, hmac, json, os, re, socketserver, subprocess, sys, tempfile, threading, time, traceback, unicodedata
from http.server import BaseHTTPRequestHandler
from pathlib import Path

import yaml

ROOT = Path(os.environ.get("CASCADE_RESEARCH_ROOT", "/srv/cascade-research"))
REPO, REQ, SECRETS = ROOT / "repo", ROOT / "requests", ROOT / "secrets"
SOCK = os.environ.get("CASCADE_RESEARCH_SOCKET", "/run/cascade-research/research.sock")
REMOTE = os.environ.get("CASCADE_RESEARCH_REMOTE", "")          # e.g. git@github.com:Owner/Cascade-Research-Memory.git; empty: local
BRANCH = os.environ.get("CASCADE_RESEARCH_BRANCH", "research-memory")
EDITION = os.environ.get("CASCADE_RESEARCH_EDITION") or None   # a working edition (CE-23): not production
BASE = os.environ.get("CASCADE_RESEARCH_BASE", "main")
# Commissions (CE-37). Unset: they live in the card repository under research/commissions/ (working editions and the
# pilot always do). Set: they live in a repository of their own under this root, so the card store can be frozen or
# replaced without touching them; the card repository is then only read, for the commissioned card writes it logged.
CROOT = Path(os.environ["CASCADE_COMMISSIONS_ROOT"]) if os.environ.get("CASCADE_COMMISSIONS_ROOT") and not EDITION else None
CREPO = CROOT / "repo" if CROOT else REPO
CREMOTE = os.environ.get("CASCADE_COMMISSIONS_REMOTE", "")      # optional private mirror of the commission repository
VERSIONS_JSON = Path(os.environ.get("CASCADE_VERSIONS_JSON", "/opt/cascade/src/VERSIONS.json"))
FORMAT_SRC = Path(os.environ.get("CASCADE_RESEARCH_FORMAT", Path(__file__).with_name("FORMAT.md")))
RECS = "research/records"
VIEWS = "research/views"

# ----------------------------------------------------------------------------------------------- schema
KINDS = ("question", "hypothesis", "finding", "objection", "opportunity", "obligation", "decision", "note")
GRADED = {"hypothesis", "finding", "objection", "note"}           # carry a grade (kind of warrant)
STATEFUL = {"question", "hypothesis", "obligation"}               # carry a state
GRADES = ("formal", "argued", "conjectured", "remarked")
STATES = ("open", "settled", "withdrawn")
# The current-organization mechanisms (carries, current grounds, exposure, in-place revision). Trialled in the
# digestion pilot B1-B90 and adopted for production by the Owner (7 Dec 2026); either variable turns them on.
PILOT = "1" in (os.environ.get("CASCADE_RESEARCH_PILOT"), os.environ.get("CASCADE_RESEARCH_ORGANIZATION"))
RELATIONS = ("motivates", "supports", "refutes", "answers", "objects_to", "refines", "supersedes", "depends_on",
             "relates", "same_claim_as") + (("carries",) if PILOT else ())
REL_META = {"note", "part", "into", "preserves", "bridge", "bridge_check", "complete", "because"}
SUPERSEDE_BECAUSE = ("narrowed", "corrected", "withdrawn")
FIELDS = ("id", "kind", "grade", "version", "version_source", "checked_against", "state", "settled_by", "concepts",
          "lean", "indexed_lean", "bridge", "relations", "migrated", "resolution", "revisions")
# Provenance is not card content (Owner, 9 Dec 2026): who wrote a card, and under which commission, lives in the
# memory's Git history and commit trailers. author, origin, books and historical are not fields; a card carrying
# one is invalid like any other unknown field.
VERSION_SOURCE_KEYS = ("locator", "member", "foundation")
REVISION_FIELDS = ("kind", "grade", "version", "lean", "bridge")   # with the body and dependencies: what a review pins
REVISION_RELATIONS = ("depends_on",)   # what the claim rests on; supports, answers, relates… are harmless to it
PRESERVED = ("id", "kind", "grade", "version", "version_source", "lean", "bridge")  # plus the body (title + claim)
# A card's identity is a short opaque key issued by the service (CE-09): eight characters, no date, order, Book,
# commission, author or grade in it. Its readable name is "<key> — <current title>"; a retitle keeps the key.
# Keys use letters and digits without the confusable 0, 1, i, l, o, u; every key holds at least two digits and a
# letter beyond hex (so it is never a word, a date or a short commit), and starts with a letter.
KEY_ALPHABET = "23456789abcdefghjkmnpqrstvwxyz"
KEY_RE = re.compile(r"^(?=(?:[^0-9]*[0-9]){2})(?=.*[g-z])[a-hjkmnp-tv-z][2-9a-hjkmnp-tv-z]{7}$")
# The dated ids cards had before the rekey migration (YYYY-MM-DD-slug). Valid only until that migration has run; a
# former id stays traceable through the key map (KEYS_FILE), outside card content.
DATED_ID_RE = re.compile(r"^\d{4}-\d{2}-\d{2}-[a-z0-9]+(?:-[a-z0-9]+)*$")
KEYS_FILE = "research/keys/former-ids.json"
KEYS_SCHEMA = "cascade.card-keys/1"
REKEY_TRAILER_RE = re.compile(r"^Cascade-Research-Op: rekey$", re.M)
REQ_RE = re.compile(r"^[A-Za-z][A-Za-z0-9._-]{5,63}$")
VERSION_RE = re.compile(r"^(?:\d+\.\d+\.\d+|exp:[0-9a-f]{7,40}|archive:sha256:[0-9a-f]{64}|Gen\d+|[K-N](?:-r\d+)?)$")
CONCEPT_RE = re.compile(r"^[^\W_][\w .–-]{0,59}$", re.UNICODE)
SOURCE_COMMISSION_RE = re.compile(r"(?<![\w-])(B\d{1,2}-[AB]-?\d{2,3}|(?:CE|CT|RR)-?\d{2,3}|[ABC]\d{3})(?![\w-])", re.I)
DECL_RE = re.compile(r"[^\W\d][\w'.!?′\u0300-\u036f]*")
PLURAL = {"hypothesis": "Hypotheses", "opportunity": "Opportunities"}
LOCK = threading.Lock()
SERVICE_SHA256 = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()


class Bad(Exception):
    code = 400


class Conflict(Bad):
    code = 409


class Missing(Bad):
    code = 404


def now():
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())


def canon(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":"), default=str)


def atomic(path: Path, data: str):
    tmp = path.with_name(path.name + ".tmp")
    with open(tmp, "w") as f:
        f.write(data); f.flush(); os.fsync(f.fileno())
    os.replace(tmp, path)


def versions():
    try:
        c = json.loads(VERSIONS_JSON.read_text())["cascade"]
        return c.get("active_release", ""), list(c.get("releases", []))
    except (OSError, ValueError, KeyError):
        return "", []


FOUNDATIONS = Path(os.environ.get("CASCADE_FOUNDATIONS_ROOT", "/srv/cascade/shared/foundations"))


def lean_tree_digest(root):
    """The convention for a mathematical source tree (CE-37), the same function the release receipts use
    (gateway release.lean_tree_digest; deploy/foundation_build.py agrees on any tree without hidden directories):
    population = every `*.lean` file under the project root (NATIVE/LEAN of the repository) except below `.lake` or any
    dot-directory; digest = SHA-256 of the sorted lines `<sha256 of file>  <path relative to the root>` joined by
    newlines. Engineering code, scripts, documents and operational records are not in the population, so changing them
    never changes the digest. Returns (digest, number of files)."""
    rows = []
    for d, dirs, names in os.walk(root):
        dirs[:] = [x for x in dirs if x != ".lake" and not x.startswith(".")]
        for n in names:
            if n.endswith(".lean"):
                q = os.path.join(d, n)
                with open(q, "rb") as f:
                    rows.append(f"{hashlib.sha256(f.read()).hexdigest()}  {os.path.relpath(q, root)}")
    return hashlib.sha256("\n".join(sorted(rows)).encode()).hexdigest(), len(rows)


REVISION_FIELDS = ("repository", "commit", "tree_sha256", "build")


def _revision_stamp():
    """What a new commission or return records of the mathematics it stood on (the part of revision_identity that
    identifies a revision, plus what could not be read)."""
    r = revision_identity()
    return {**{k: r[k] for k in ("release", *REVISION_FIELDS)}, **({"unavailable": r["unavailable"]} if r["unavailable"] else {})}


def revision_identity():
    """The mathematical revision ordinary work stands on now: repository, commit, source-tree digest and build,
    never a CascadeDev commit alone (the mathematics moves to Cascade in CE-41). Taken from the registry's adopted
    release and the build identity the server recorded when it compiled it. A part that cannot be read is null and
    named under `unavailable`; nothing is inferred. A record made before this existed has no `revision` at all:
    that is reported as not recorded, never filled in afterwards."""
    out = {"schema": "CASCADE-REVISION-1", "repository": None, "commit": None, "tree_sha256": None, "lean_files": None,
           "build": None, "release": None, "unavailable": []}
    try:
        reg = json.loads(VERSIONS_JSON.read_text())
        rel = reg["cascade"]["active_release"]; spec = reg["cascade"]["releases"][rel]
        src = (reg.get("foundations") or {}).get(spec.get("source")) or {}
        out.update(release=rel, repository=src.get("source_repository") or spec.get("repository"),
                   commit=src.get("source_commit"), build=spec.get("ordinary_build"))
    except (OSError, ValueError, KeyError):
        out["unavailable"].append("the registry of releases cannot be read")
        return out
    if not out["commit"]:
        out["unavailable"].append(f"the registry records no source commit for release {out['release']}")
    try:
        ident = json.loads((FOUNDATIONS / str(out["build"]) / "identity.json").read_text())
        lf = ident.get("lean_files") or {}
        out.update(tree_sha256=lf.get("tree_sha256"), lean_files=lf.get("count"))
        if ident.get("status") != "verified-build" and not str(ident.get("status", "")).startswith("verified"):
            out["unavailable"].append(f"build {out['build']} is {ident.get('status')}")
    except (OSError, ValueError):
        out["unavailable"].append(f"build {out['build']} has no readable identity on this server (tree digest unknown)")
    if not out["tree_sha256"] and not any("tree digest" in u for u in out["unavailable"]):
        out["unavailable"].append("the build records no tree digest")
    return out


# ---------------------------------------------------------------------------------------------- records

def parse(text: str, name: str = "?"):
    if not text.startswith("---\n"):
        raise Bad(f"{name}: record must begin with a '---' frontmatter line")
    end = text.find("\n---\n", 4)
    if end < 0:
        raise Bad(f"{name}: frontmatter is not closed with '---'")
    try:
        fm = yaml.safe_load(text[4:end]) or {}
    except yaml.YAMLError as e:
        raise Bad(f"{name}: frontmatter is not valid YAML ({str(e).splitlines()[0]})")
    if not isinstance(fm, dict):
        raise Bad(f"{name}: frontmatter must be a mapping")
    return fm, text[end + 5:].lstrip("\n")


def render(fm: dict, body: str) -> str:
    out = {k: fm[k] for k in FIELDS if k in fm and fm[k] not in (None, [], "")}
    if fm.get("migrated") is False:
        out.pop("migrated", None)
    head = yaml.safe_dump(out, sort_keys=False, allow_unicode=True, default_flow_style=None, width=110)
    return f"---\n{head}---\n\n{body.strip()}\n"


def title_of(body: str) -> str:
    first = body.strip().splitlines()[0] if body.strip() else ""
    return first[2:].strip() if first.startswith("# ") else ""


def load_all():
    recs, errors = {}, []
    d = REPO / RECS
    for p in sorted(d.glob("*.md")) if d.is_dir() else []:
        try:
            fm, body = parse(p.read_text(), p.name)
        except Bad as e:
            errors.append(str(e)); continue
        recs[p.stem] = {"fm": fm, "body": body, "file": f"{RECS}/{p.name}"}
    return recs, errors


# ----------------------------------------------------------------------------------------------- identity
# Card keys (CE-09). The key map (KEYS_FILE) records every former dated id and the key it became; it is written once
# by the rekey migration, in the same commit that renames the cards, and only grows. Through it:
#   - a former id read by a reading tool resolves to its card (with the former name said), and a write naming it is
#     refused with the key to use;
#   - a card's revision digest reads its own and its dependencies' references in their former form, so the rename is
#     an address change: reviews, settlements and exposure stay exactly where they were;
#   - Git history read by path (creation, deletion, revisions, changes) follows a card across the rename.
_KEYS = {}
_KEYS_OVERRIDE = []          # the rekey migration's planned map, while it checks its own plan
_OVR_RX = {}


def key_map():
    """{former id: key}, from the working tree's key map (cached by its mtime)."""
    if _KEYS_OVERRIDE:
        return _KEYS_OVERRIDE[-1]
    f = REPO / KEYS_FILE
    try:
        st = f.stat().st_mtime_ns
    except OSError:
        _KEYS.clear()
        return {}
    if _KEYS.get("mtime") != st:
        try:
            keys = json.loads(f.read_text()).get("keys") or {}
        except (OSError, ValueError):
            keys = {}
        _KEYS.clear()
        _KEYS.update(mtime=st, map=dict(keys), inverse={}, fwd_rx=None, back_rx=None)
        for old, k in keys.items():
            _KEYS["inverse"].setdefault(k, []).append(old)
    return _KEYS["map"]


def former_ids(key):
    """The dated ids a card had before it was rekeyed (usually one; none for a card created with its key)."""
    m = key_map()
    if _KEYS_OVERRIDE:
        return sorted(o for o, k in m.items() if k == key)
    return list(_KEYS.get("inverse", {}).get(key, []))


def current_id(rid):
    """A card's current id for any id it ever had."""
    return key_map().get(rid, rid) if isinstance(rid, str) else rid


def _ref_rx(names):
    names = sorted(set(names), key=len, reverse=True)
    return re.compile(r"(?<![\w-])(" + "|".join(map(re.escape, names)) + r")(?![\w-])") if names else None


def _rx(which):
    m = key_map()
    if _KEYS_OVERRIDE:
        key = (hash(frozenset(m.items())), which)
        if key not in _OVR_RX:
            if len(_OVR_RX) > 8:
                _OVR_RX.clear()
            _OVR_RX[key] = _ref_rx(m if which == "fwd" else m.values())
        return _OVR_RX[key]
    if _KEYS.get(which + "_rx") is None and m:
        _KEYS[which + "_rx"] = _ref_rx(m if which == "fwd" else m.values())
    return _KEYS.get(which + "_rx")


URL_RE = re.compile(r"https?://[^\s<>\])]+")


def rekey_text(text):
    """Former ids in a text replaced by their keys: exact, whole references only. URLs are left alone: a link pins
    an object (a commit's file, the earlier register's record) whose name is not ours to change."""
    rx = _rx("fwd")
    if not rx or not isinstance(text, str) or not text:
        return text
    m = key_map()
    out, pos = [], 0
    for u in URL_RE.finditer(text):
        out.append(rx.sub(lambda x: m[x.group(1)], text[pos:u.start()]))
        out.append(u.group(0))
        pos = u.end()
    out.append(rx.sub(lambda x: m[x.group(1)], text[pos:]))
    return "".join(out)


def unkey_text(text):
    """Keys in a text written back to the dated id each card had: the form a revision digest reads."""
    rx = _rx("back")
    if not rx or not isinstance(text, str) or not text:
        return text
    inv = {k: o for o, k in key_map().items()}
    return rx.sub(lambda x: inv[x.group(1)], text)


def _key_secret():
    f = SECRETS / "card-key-secret"
    if not f.exists():
        SECRETS.mkdir(parents=True, exist_ok=True)
        fd = os.open(str(f), os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
        with os.fdopen(fd, "w") as h:
            h.write(os.urandom(32).hex())
    return bytes.fromhex(f.read_text().strip())


def taken_ids(recs):
    """Every id that may not be issued again: live cards, deleted cards (Git keeps them), former ids and keys."""
    m = key_map()
    return set(recs) | set(deleted()) | set(m) | set(m.values())


def issue_key(seed, taken):
    """A fresh key for a creation identity (seed). Derived with the service's secret from the seed, so a retry of
    the same creation (or a preview and its commit) gets the same key, and the key says nothing about the seed;
    a collision with anything ever issued moves to the next candidate."""
    secret = _key_secret()
    for n in range(10_000):
        x = int.from_bytes(hmac.new(secret, f"{seed}\n{n}".encode(), hashlib.sha256).digest(), "big")
        k = ""
        for _ in range(8):
            x, d = divmod(x, len(KEY_ALPHABET))
            k += KEY_ALPHABET[d]
        if KEY_RE.match(k) and k not in taken:
            return k
    raise Bad("could not issue a card key")


def card_name(rid, body):
    """How people choose and cite a card: its key, then its current title."""
    t = title_of(body)
    return f"{rid} — {t}" if t else rid


def rels(fm):
    out = []
    for item in fm.get("relations") or []:
        if isinstance(item, dict):
            ks = [k for k in item if k not in REL_META]
            if len(ks) == 1:
                out.append((ks[0], item[ks[0]], item.get("note")))
                continue
        out.append((None, item, None))
    return out


def citations(fm):
    return (fm.get("lean") or []) + (fm.get("indexed_lean") or [])


def check_indexed_citation(item, body):
    """Index a declaration and a pinned source already explicitly cited in the preserved claim."""
    if not isinstance(item, dict) or set(item) != {"decl", "build", "path", "source", "receipt"}:
        raise Bad("an indexed citation requires the full lean_citation from inspect_experimental")
    name, build, path, source, receipt = (item[k] for k in ("decl", "build", "path", "source", "receipt"))
    if not all(isinstance(x, str) and x for x in (name, build, path, source)) or not DECL_RE.fullmatch(name):
        raise Bad("invalid indexed declaration, build or source")
    if f"`{name}`" not in body or not re.fullmatch(r"exp:[a-f0-9]{40}", source):
        raise Bad("indexing requires the exact declaration in backticks and an experimental Git source")
    link = f"https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/{source[4:]}/{path}"
    if not path.endswith(".lean") or ".." in Path(path).parts or Path(path).is_absolute() or not re.search(
            re.escape(link) + r"(?=[#)\s>]|$)", body):
        raise Bad("the preserved record must already link to the exact source commit and Lean file")
    if (not isinstance(receipt, dict) or any(receipt.get(k) != item[k] for k in ("decl", "build", "path", "source"))
            or not re.fullmatch(r"[0-9a-f]{64}", str(receipt.get("sha256", "")))
            or receipt.get("module") != Path(path).stem or not receipt.get("type") or not receipt.get("verified_at")
            or not isinstance(receipt.get("axioms"), list) or not isinstance(receipt.get("inputs"), list)
            or not any(isinstance(row, dict) and row.get("path") == path and row.get("sha256") == receipt["sha256"]
                       for row in receipt["inputs"])):
        raise Bad("the compiled receipt must identify the declaration, source, module, build and hashed input")


def version_source_errors(src, version):
    """version_source identifies the evidence a non-release version names: where the original archive is durably
    kept (locator), the passage or file inside it (member), and for an experimental result the exact earlier
    vocabulary it was built on (foundation). It is part of the version, not of the claim: no qualification, no
    attribution. An archive version needs a locator, since a digest alone cannot recover a missing original."""
    out = []
    if src is None:
        if str(version).startswith("archive:"):
            out.append("an archive version needs version_source.locator: where the original archive is durably kept "
                       "(a digest alone cannot recover a missing original)")
        return out
    if not isinstance(src, dict) or not src or set(src) - set(VERSION_SOURCE_KEYS) or \
            any(not isinstance(x, str) or not x.strip() or len(x) > 1000 for x in src.values()):
        return [f"version_source: an object with {', '.join(VERSION_SOURCE_KEYS)} (texts of at most 1000 characters)"]
    if str(version).startswith("archive:") and "locator" not in src:
        out.append("an archive version needs version_source.locator")
    if not str(version).startswith(("archive:", "exp:")):
        out.append("version_source belongs to an archive or exp:<commit> version, not a release")
    if "foundation" in src and not VERSION_RE.fullmatch(src["foundation"]):
        out.append("version_source.foundation must be a vocabulary version or archive digest")
    if "member" in src and (Path(src["member"]).is_absolute() or ".." in Path(src["member"]).parts):
        out.append("version_source.member must be a relative path inside the source")
    return out


def check_record(rid: str, fm: dict, body: str, ids: set, active: str) -> list[str]:
    e = []
    add = lambda m: e.append(f"{rid}: {m}")  # noqa: E731
    unknown = set(fm) - set(FIELDS)
    if unknown:
        add(f"unknown fields {sorted(unknown)}")
    if fm.get("id") != rid:
        add("id does not match the filename")
    if not KEY_RE.match(rid) and not (DATED_ID_RE.match(rid) and len(rid) <= 90 and not key_map()):
        add("id must be a card key issued by the service (eight letters and digits)" +
            ("; dated ids were replaced by keys (see research/keys)" if DATED_ID_RE.match(rid) else ""))
    k = fm.get("kind")
    if k not in KINDS:
        add(f"kind must be one of {KINDS}")
    g = fm.get("grade")
    if k in GRADED:
        if g not in GRADES:
            add(f"kind {k} needs a grade from {GRADES}")
    elif g is not None:
        add(f"kind {k} carries no grade")
    v = fm.get("version")
    if not isinstance(v, str) or not VERSION_RE.match(v):
        add("version is required: a release (1.0.0), a historical identity (L, M, N, N-r2) or exp:<commit> or archive:sha256:<digest>")
    ca = fm.get("checked_against") or []
    if not isinstance(ca, list) or not all(isinstance(x, str) and VERSION_RE.match(x) for x in ca):
        add("checked_against must be a list of versions")
    st, sb = fm.get("state"), fm.get("settled_by")
    if k in STATEFUL:
        if st not in STATES:
            add(f"kind {k} needs a state from {STATES}")
        elif st != "open":
            if not isinstance(sb, str) or sb not in ids:
                add(f"state {st} needs settled_by naming an existing record")
        elif sb:
            add("an open record has no settled_by")
    elif st is not None or sb is not None:
        add(f"kind {k} carries no state")
    x = fm.get("concepts") or []
    if not isinstance(x, list) or not all(isinstance(y, str) and CONCEPT_RE.match(y) for y in x):
        add("concepts must be a list of short labels (lowercase)")
    lean = fm.get("lean") or []
    if not isinstance(lean, list) or not all(isinstance(x, dict) and isinstance(x.get("decl"), str)
                                             and DECL_RE.fullmatch(x["decl"]) and isinstance(x.get("build"), str)
                                             and x["build"].strip() for x in lean):
        add("lean must be a list of {decl: Name, build: <commit, tag or build id>}")
    indexed = fm.get("indexed_lean", [])
    if not isinstance(indexed, list):
        add("indexed_lean must be a list")
    else:
        for item in indexed:
            try:
                check_indexed_citation(item, body)
            except Bad as exc:
                add(str(exc))
    for m in version_source_errors(fm.get("version_source"), v):
        add(m)
    for item in lean if isinstance(lean, list) else []:
        if not isinstance(item, dict) or not (str(item.get("source", "")).startswith(("archive:", "exp:")) or
                                              isinstance(item.get("receipt"), dict) and "verified_at" in item["receipt"]):
            continue
        if (not isinstance(item.get("source"), str) or not re.fullmatch(
                r"exp:[a-f0-9]{40}|archive:sha256:[a-f0-9]{64}", item["source"])
                or not isinstance(item.get("path"), str) or not item["path"].endswith(".lean")
                or Path(item["path"]).is_absolute() or ".." in Path(item["path"]).parts):
            add("a pinned Lean citation needs an exact source and relative .lean member path")
        proof = item.get("receipt")
        if proof is not None and (not isinstance(proof, dict) or any(proof.get(k) != item.get(k)
                for k in ("decl", "source", "path", "build")) or
                not re.fullmatch("[a-f0-9]{64}", str(proof.get("sha256", "")))):
            add("verification receipt must match the cited declaration, source, path, build and contain a source SHA-256")
        vr = item.get("verify_receipt")
        if vr is not None and (not isinstance(vr, dict) or vr.get("source") != item.get("source")
                               or not re.fullmatch("[a-f0-9]{64}", str(vr.get("sha256", "")))
                               or not str(vr.get("receipt_path", "")).startswith("RECEIPTS/verify/")
                               or not isinstance(vr.get("foundation_build"), str)
                               or not set(vr.get("axioms") or []) <= {"propext", "Classical.choice", "Quot.sound"}):
            add("verify_receipt is attached by the gateway from the lean_verify receipt published at the cited "
                "source: same source, a file SHA-256, a RECEIPTS/verify/ path, a build and only allowed axioms")
    if g == "formal" and not lean:
        add("grade formal requires lean declarations")
    if fm.get("bridge") and g == "formal":
        add("a record that needs a bridge is not formal: the claim as stated is argued (Lean attached as evidence)")
    if fm.get("bridge") is not None and not isinstance(fm.get("bridge"), str):
        add("bridge must be text")
    if "resolution" in fm:
        if k not in STATEFUL:
            add(f"kind {k} carries no resolution")
        elif not isinstance(fm["resolution"], dict):
            add("resolution must be an object (written by settle)")
    if "migrated" in fm and not isinstance(fm["migrated"], bool):
        add("migrated must be true or false")
    if not isinstance(fm.get("relations") or [], list):
        add("relations must be a list")
    for r, t, note in rels(fm):
        if r not in RELATIONS:
            add(f"relation must be one of {RELATIONS} (got {r!r})")
        elif not isinstance(t, str) or t not in ids and not (r == "depends_on" and t in deleted()):
            add(f"{r} → {t!r}: no such record")
        elif t == rid:
            add(f"{r} → itself")
        if r == "same_claim_as" and (not isinstance(note, str) or not note.strip()):
            add("same_claim_as needs a note comparing the claims and their scope")
    for item in fm.get("relations") or []:
        if isinstance(item, dict) and "carries" in item:
            add_ = carry_problems(item, ids)
            for x in add_:
                add(x)
        if isinstance(item, dict) and item.get("because") is not None and \
                ("supersedes" not in item or item["because"] not in SUPERSEDE_BECAUSE):
            add(f"because belongs to supersedes and is one of {SUPERSEDE_BECAUSE}")
        if note is not None and not isinstance(note, str):
            add("relation note must be text")
    if not title_of(body):
        add("body must begin with a '# Title' line")
    if len(body) > 60_000:
        add("body longer than 60k characters: link to sources instead")
    return e


def validate_all(recs=None, parse_errors=None):
    if recs is None:
        recs, parse_errors = load_all()
    active, _ = versions()
    ids = set(recs)
    errs = list(parse_errors or [])
    for rid, r in recs.items():
        errs += check_record(rid, r["fm"], r["body"], ids, active)
        for item in r["fm"].get("relations") or []:          # a formal account carried over as stated needs its Lean
            if isinstance(item, dict) and item.get("carries") in recs and item.get("preserves") == "as_stated" \
                    and recs[item["carries"]]["fm"].get("grade") == "formal" and not item.get("bridge"):
                errs.append(f"{rid}: carrying the formal record {item['carries']} over as stated needs a Lean bridge "
                            "(declarations deriving its statement from this account, not resting on its own)")
    return errs


# -------------------------------------------------------------------------------------------------- git

def _git(repo, *args, check=True, input=None):
    env = {"PATH": "/usr/bin:/bin", "HOME": str(ROOT), "GIT_TERMINAL_PROMPT": "0", "LC_ALL": "C.UTF-8"}
    key = SECRETS / "github-key"
    if key.exists():
        env["GIT_SSH_COMMAND"] = (f"ssh -i {key} -o IdentitiesOnly=yes -o StrictHostKeyChecking=yes "
                                  f"-o UserKnownHostsFile={SECRETS}/known_hosts -o BatchMode=yes")
    p = subprocess.run(["git", "-C", str(repo), "-c", "core.hooksPath=/dev/null", "-c", "core.fsmonitor=false",
                        "-c", "commit.gpgsign=false", *args], env=env, input=input, capture_output=True, text=True,
                       timeout=300)
    if check and p.returncode:
        raise Bad(f"git {args[0]} failed: {(p.stderr or p.stdout).strip()[-500:]}")
    return p


def git(*args, check=True, input=None):
    return _git(REPO, *args, check=check, input=input)


def cgit(*args, check=True, input=None):
    """git in the commission repository (the card repository itself unless CASCADE_COMMISSIONS_ROOT is set)."""
    return _git(CREPO, *args, check=check, input=input)


def head():
    p = git("rev-parse", "HEAD", check=False)
    return p.stdout.strip() if p.returncode == 0 else None


_card_head = head       # the card repository's HEAD; return_file has a local named `head`


PUSH_STATE = ROOT / "push-state.json"


def note_push(res):
    atomic(PUSH_STATE, json.dumps(dict(res, at=now())))


def remote_sync(push=True):
    """Fetch, put local commits on top of the remote branch (or the base branch, the first time), push."""
    if not REMOTE:
        return {"remote": None, "pushed": False, "why": "no remote configured (records are local to this server)"}
    f = git("fetch", "-q", "origin", f"+refs/heads/{BRANCH}:refs/remotes/origin/{BRANCH}", check=False)
    on_remote = f.returncode == 0
    if not on_remote:
        b = git("fetch", "-q", "origin", f"+refs/heads/{BASE}:refs/remotes/origin/{BASE}", check=False)
        if b.returncode:
            res = {"remote": REMOTE, "pushed": False, "why": "remote unreachable: " + (b.stderr or "").strip()[-300:]}
            note_push(res); return res
    upstream = f"origin/{BRANCH}" if on_remote else f"origin/{BASE}"
    base_ok = git("merge-base", "--is-ancestor", upstream, "HEAD", check=False).returncode == 0
    if not base_ok:
        if git("merge-base", "--is-ancestor", "HEAD", upstream, check=False).returncode == 0:
            git("reset", "-q", "--hard", upstream)              # nothing local: fast-forward
        else:
            shared = git("merge-base", "HEAD", upstream, check=False).returncode == 0
            r = git("rebase", "-q", upstream, check=False) if shared else \
                git("rebase", "-q", "--root", "--onto", upstream, check=False)
            if r.returncode:
                git("rebase", "--abort", check=False)
                res = {"remote": REMOTE, "pushed": False, "why": "local records conflict with the remote branch; "
                       "nothing was changed (Owner action: reconcile research-memory by hand)"}
                note_push(res); return res
    errs = validate_all()
    if errs:
        res = {"remote": REMOTE, "pushed": False, "why": "record set invalid after sync; not pushed",
               "errors": errs[:30]}
        note_push(res); return res
    if not push:
        return {"remote": REMOTE, "pushed": False, "why": "push not requested"}
    p = git("push", "-q", "origin", f"HEAD:refs/heads/{BRANCH}", check=False)
    res = {"remote": REMOTE, "branch": BRANCH, "pushed": p.returncode == 0, "head": head(),
           **({} if p.returncode == 0 else {"why": (p.stderr or "").strip()[-400:]})}
    note_push(res)
    return res


def init_commissions():
    """A separate Commissions store starts as an empty repository of its own (CE-37). The transfer fills it."""
    if not CROOT:
        return
    CROOT.mkdir(exist_ok=True); (CROOT / "transcripts").mkdir(exist_ok=True)
    if (CREPO / ".git").exists():
        return
    (CREPO / COMS).mkdir(parents=True, exist_ok=True)
    cgit("init", "-q", "-b", "main")
    cgit("config", "user.name", "CascadeCommissions"); cgit("config", "user.email", "cascade-research@localhost")
    (CREPO / COMS / ".gitkeep").write_text("")
    (CREPO / "README.md").write_text("Commissions: identities, briefs, participants, returns, handoffs, reads and the "
                                     "imported history of the card repository's commission records "
                                     "(legacy/). Written only by the research service's commission routes.\n")
    cgit("add", "-A"); cgit("commit", "-q", "-m", "Commissions: empty store")
    if CREMOTE:
        cgit("remote", "add", "origin", CREMOTE)


def init_repo():
    """Deploy-time: clone the research branch (or the base branch, then branch from it), or start local-only."""
    ROOT.mkdir(exist_ok=True); REQ.mkdir(exist_ok=True)
    init_commissions()
    if (REPO / ".git").exists():
        print(f"repository present at {head()}"); return
    REPO.mkdir(exist_ok=True)
    git("init", "-q", "-b", BRANCH)
    git("config", "user.name", "CascadeResearch"); git("config", "user.email", "cascade-research@localhost")
    if REMOTE:
        git("remote", "add", "origin", REMOTE)
        for ref in (BRANCH, BASE):
            if git("fetch", "-q", "origin", f"+refs/heads/{ref}:refs/remotes/origin/{ref}",
                   check=False).returncode == 0:
                git("reset", "-q", "--hard", f"origin/{ref}")
                print(f"started from origin/{ref}")
                break
        else:
            print("remote not reachable yet: starting local-only; `sync` will place the records on the remote later")
    ensure_skeleton()


def ensure_skeleton():
    changed = False
    (REPO / RECS).mkdir(parents=True, exist_ok=True)
    keep = REPO / RECS / ".gitkeep"
    if not keep.exists():
        keep.write_text(""); changed = True
    fmt = REPO / "research/FORMAT.md"
    if FORMAT_SRC.exists() and (not fmt.exists() or fmt.read_text() != FORMAT_SRC.read_text()):
        fmt.write_text(FORMAT_SRC.read_text()); changed = True
    if changed or head() is None:
        regenerate_views()
        git("add", "-A", "research")
        if git("diff", "--cached", "--quiet", check=False).returncode or head() is None:
            git("commit", "-q", "--allow-empty", "-m", "CascadeResearch: record format and empty record set")


# ------------------------------------------------------------------------------------------------ views

def flag(fm, active):
    v = fm.get("version", "")
    if str(v).startswith("archive:"):
        return "historical-checked" if active in (fm.get("checked_against") or []) else "historical"
    if str(v).startswith("exp:"):
        return "experimental"
    if v == active:
        return "current"
    return "checked" if active in (fm.get("checked_against") or []) else "unchecked"


def normalize_text(s):
    """Accent-insensitive human search; declaration matching remains exact-name based."""
    return "".join(ch for ch in unicodedata.normalize("NFKD", s.casefold().replace("–", "-")) if not unicodedata.combining(ch))


def source_commissions(text):
    return sorted({re.sub(r"^(CE|CT|RR)-?", r"\1-", re.sub(r"(?<=[AB])-(?=\d)", "", m.upper()))
                   for m in SOURCE_COMMISSION_RE.findall(text)})


_CREATED = {}   # (repository, record id) -> its creation, read from Git once per creating commit


def creations():
    """{record id: {"commit", "commission", "origin_text"}} for every record file Git saw added: the commission
    named in the creating commit's trailer, and the `origin` text its first committed version carried (cards written
    before the provenance ruling had one; it still holds the source links of migrated and recovered cards).
    Provenance comes from Git, never from the card. Cached per head; each creation is read once."""
    h = head()
    key = (str(REPO), h)
    if _CREATED.get("key") == key:
        return _CREATED["map"]
    prev = _CREATED.get("key")
    since = prev[1] if prev and prev[0] == str(REPO) and prev[1] and h and git(
        "merge-base", "--is-ancestor", prev[1], h, check=False).returncode == 0 else None
    raw = git("log", "--diff-filter=A", "--no-renames", "--format=%x1e%H%x1f%B%x1d", "--name-only",
              *([f"{since}..{h}"] if since else []), "--", RECS, check=False).stdout if h else ""
    found = dict(_CREATED.get("found", {})) if since else {}
    first = dict(found)
    for chunk in raw.split("\x1e"):              # newest first: the last seen is the first creation
        if "\x1d" not in chunk:
            continue
        head_, files = chunk.split("\x1d", 1)
        sha, _, body = head_.partition("\x1f")
        m = re.findall(r"^Cascade-Research-Commission: (\S+)$", body, re.M)
        if REKEY_TRAILER_RE.search(body):        # the rekey migration renames cards; it creates none
            continue
        for path in files.split():
            if path.startswith(RECS + "/") and path.endswith(".md"):
                if Path(path).stem not in first:         # a record recreated after deletion keeps its first creation
                    found[Path(path).stem] = (sha.strip(), m[-1] if m else None, path)
    old = _CREATED.get("by_commit", {}) if since else {}
    need = [f"{sha}:{path}" for rid, (sha, c, path) in found.items() if (rid, sha) not in old]
    blobs = _blobs(need) if need else {}
    by_commit = {}
    out = {}
    for rid, (sha, c, path) in found.items():
        if (rid, sha) in old:
            text = old[(rid, sha)]
        else:
            fm = (_parse_or_none(blobs.get(f"{sha}:{path}"), path) or ({}, ""))[0]
            text = str(fm.get("origin", "") or "")[:2000]
        by_commit[(rid, sha)] = text
        out[rid] = {"commit": sha, "commission": c, "origin_text": text}
    for old, k in key_map().items():             # a rekeyed card was created under its former id
        if old in out:
            out.setdefault(k, out[old])
    _CREATED.update(key=key, map=out, by_commit=by_commit, found=found)
    return out


def provenance(r, rid=None):
    """(origin commissions, source commissions) of a record. The origin is the commission its creating commit was
    written under (the commit trailer research_log reads); for a record created without one, the commissions its
    first text named as its origin. Source commissions add the commissions its body cites. Read from Git: cards
    carry no provenance."""
    rid = rid or Path(r["file"]).stem
    c = creations().get(rid) or {}
    origin = [c["commission"]] if c.get("commission") else source_commissions(c.get("origin_text", ""))
    origin = source_commissions(" ".join(origin)) if origin else []
    return origin, sorted(set(origin) | set(source_commissions(r["body"])))


def summary(rid, r, active, inbound=None, recs=None, commissions=False):
    """A card as listings show it. Commission associations (origin_commissions, source_commissions) are shown only
    when the caller asks about commissions (commissions=True: a commission search, or history); an ordinary lookup
    shows the mathematics without a commission badge (CE-10). research_get(section="sources"), research_log and
    the structural views keep them."""
    fm = r["fm"]
    s = {"id": rid, "name": card_name(rid, r["body"]), "title": title_of(r["body"]), "kind": fm.get("kind"), "grade": fm.get("grade"),
         "state": fm.get("state"), "version": fm.get("version"), "version_flag": flag(fm, active),
         "concepts": fm.get("concepts") or [], "file": r["file"]}
    if fm.get("checked_against"):
        s["checked_against"] = fm["checked_against"]
    if fm.get("version_source"):
        s["version_source"] = fm["version_source"]
    if commissions:
        origin, associated = provenance(r, rid)
        if origin:
            s["origin_commissions"] = origin
        if associated:
            s["source_commissions"] = associated
    if fm.get("migrated"):
        s["migrated_unreviewed"] = True
    if fm.get("state") == "settled":
        s["settlement"] = settlement_label(fm)
    if inbound is not None:
        s["inbound"] = inbound
    if recs is not None and rid in recs:
        d = pilot_flags(rid, recs) + dev_flags(rid, recs)
        if d:
            s["developments"] = d
    return s


def settlement_label(fm):
    """How a settled record was settled, in a few words (views and search results)."""
    res = fm.get("resolution") if isinstance(fm.get("resolution"), dict) else None
    if not res:
        return "settled (recorded before settlements kept their grounds)"
    bits = ["conclusion" if res.get("as") == "conclusion" else "answered"]
    if res.get("scope"):
        bits.append(f"at scope: {res['scope'][:80]}")
    bits.append("independently examined" if res.get("examined") else "not independently examined")
    if res.get("revised_since"):
        bits.append("revised since")
    return ", ".join(bits)


def inbound_index(recs):
    inn = {}
    for rid, r in recs.items():
        for rel, t, note in rels(r["fm"]):
            inn.setdefault(t, []).append({"from": rid, "relation": rel, **({"note": note} if note else {})})
    return inn


# ----------------------------------------------------------------------------------------------- developments
# What later records say about a record, derived from their relations and from filed reviews (issue #262). Nothing
# here is stored and nothing here changes a state: a flag says that a relation exists, never that the claim is
# invalid. Read paths use a cache keyed by HEAD and the records directory, rebuilt after every commit; writes always
# load from disk.
_READ = {}
_DEV_LAST = {}
DEV_REL = {"supersedes": "superseded_by", "refutes": "refuted_by", "objects_to": "objected_to_by",
           "refines": "refined_by", "answers": "answered_by"}
DEV_WORDS = {"superseded_by": "superseded by", "refuted_by": "refuted by", "objected_to_by": "objected to by",
             "refined_by": "refined by", "answered_by": "answered by"}
DEP_ALERT = ("superseded_by", "refuted_by", "objected_to_by")   # shown on records that depend_on the target


def load_read():
    d = REPO / RECS
    try:
        key = (head(), d.stat().st_mtime_ns)
    except OSError:
        key = None
    if key is None or _READ.get("key") != key:
        recs, _ = load_all()
        _READ.clear()
        _READ.update(key=key, recs=recs)
    return _READ["recs"]


def developments(recs):
    """{record id: {superseded_by: [...], refuted_by: [...], objected_to_by: [...], refined_by: [...],
    answered_by: [...], reviews: {current revision verdict counts, narrowed scopes, earlier-revision count}}}."""
    if _READ.get("recs") is recs and "dev" in _READ:
        return _READ["dev"]
    if _DEV_LAST.get("recs") is recs:
        return _DEV_LAST["dev"]
    dev = {}
    for rid, r in recs.items():
        for rel, t, _n in rels(r["fm"]):
            if rel in DEV_REL and t in recs:
                dev.setdefault(t, {}).setdefault(DEV_REL[rel], []).append(rid)
    rd = REPO / REVIEWS
    for sub in (sorted(rd.iterdir()) if rd.is_dir() else []):
        rid = sub.name
        if rid not in recs or not sub.is_dir():
            continue
        cur = revision_of(recs[rid]["fm"], recs[rid]["body"])
        counts, scopes, earlier = {}, [], 0
        for x in reviews_of(rid):
            if x.get("revision") != cur:
                earlier += 1
                continue
            counts[x.get("verdict")] = counts.get(x.get("verdict"), 0) + 1
            if x.get("verdict") == "narrowed" and x.get("scope"):
                scopes.append(str(x["scope"])[:100])
        if counts or earlier:
            dev.setdefault(rid, {})["reviews"] = {"current": counts, "narrowed_scopes": scopes, "earlier_revision": earlier}
    if _READ.get("recs") is recs:
        _READ["dev"] = dev
    _DEV_LAST.clear(); _DEV_LAST.update(recs=recs, dev=dev)
    return dev


def dev_flags(rid, recs, dev=None, deps=2):
    """Short flags: later developments of this record, its reviews at the current revision, and up to `deps`
    records it rests on (depends_on) that have since been superseded, refuted or objected to."""
    dev = developments(recs) if dev is None else dev
    d, out = dev.get(rid, {}), []
    for k in ("superseded_by", "refuted_by", "objected_to_by", "refined_by", "answered_by"):
        xs = d.get(k) or []
        if xs:
            out.append(f"{DEV_WORDS[k]} {xs[0]}" + (f" (+{len(xs) - 1} more)" if len(xs) > 1 else ""))
    rv = d.get("reviews")
    if rv:
        c = rv["current"]
        bits = [f"{n} {v}" for v, n in sorted(c.items())]
        s = "reviews: " + (", ".join(bits) if bits else "none at the current revision")
        if rv["narrowed_scopes"]:
            s += f" (narrowed to: {rv['narrowed_scopes'][0][:80]})"
        if rv["earlier_revision"]:
            s += f"; {rv['earlier_revision']} of an earlier revision"
        out.append(s)
    shown = 0
    for rel, t, _n in rels(recs[rid]["fm"]):
        if rel != "depends_on" or t not in recs or shown >= deps:
            continue
        td = dev.get(t, {})
        hit = next(((k, td[k][0]) for k in DEP_ALERT if td.get(k)), None)
        if hit:
            out.append(f"rests on {t}, since {DEV_WORDS[hit[0]]} {hit[1]}: reconsider")
            shown += 1
    return out


def demote_superseded(scored, recs):
    """A superseded record ranks just below its replacement when both match (never hidden)."""
    dev = developments(recs)
    for rid in list(scored):
        for s in (dev.get(rid, {}).get("superseded_by") or []):
            if s in scored and scored[rid] >= scored[s]:
                scored[rid] = scored[s] - 0.01


def entry(rid, recs, active):
    """A compact listing entry: enough to decide whether to open the record."""
    fm = recs[rid]["fm"]
    return {"id": rid, "kind": fm.get("kind"), "grade": fm.get("grade"), "title": title_of(recs[rid]["body"])[:160],
            "version": fm.get("version"), "version_flag": flag(fm, active),
            "flags": flags(fm, active, rid, recs)}


# ----------------------------------------------------------------------------------------------- current organization
# PILOT only (CASCADE_RESEARCH_PILOT=1, the isolated digestion treatment). Original grounds stay in each record and
# its revision. Current placement and current grounds are derived here:
#   carries: <old id>   stated on a successor: it takes up `part` of the old record, `preserves` as_stated or
#                       reformulated (the note gives the translation); a formal as_stated carry-over names a Lean
#                       `bridge`; `complete: true` on the carry-over that finishes taking the old record up.
#   A record is retired when something supersedes it or a complete carry-over takes it up. Retrieval shows current
#   records and moves matches on retired ones to their heads. A record is exposed when its current grounds reach a
#   supersession, refutation, reformulation, an in-place revision made after it was established, or an exposed record.
# Warrant continuity: every step from an original dependency to its current heads is an as_stated carry-over.

def carry_problems(item, ids):
    out = []
    if item.get("preserves") not in ("as_stated", "reformulated"):
        out.append("carries needs preserves: as_stated or reformulated")
    if not isinstance(item.get("part"), str) or not item["part"].strip():
        out.append("carries needs part: which part of the earlier record this takes up (a section, a claim, or 'all')")
    if item.get("preserves") == "reformulated" and not (isinstance(item.get("note"), str) and item["note"].strip()):
        out.append("a reformulated carry-over needs a note giving the translation")
    if item.get("complete") is not None and not isinstance(item["complete"], bool):
        out.append("complete is true or false")
    br = item.get("bridge")
    if br is not None and not (isinstance(br, list) and all(isinstance(x, dict) and isinstance(x.get("decl"), str) for x in br)):
        out.append("bridge is a list of {decl, build or source, path?}")
    return out


def _org(recs):
    """inbound successor steps: {old: [(successor, relation, meta)]}, cached with the read cache."""
    key = id(recs)
    if _READ.get("org_key") == key:
        return _READ["org"]
    inn = {}
    for rid, r in recs.items():
        for item in r["fm"].get("relations") or []:
            if isinstance(item, dict):
                for rel in ("carries", "supersedes"):
                    if rel in item and item[rel] in recs:
                        inn.setdefault(item[rel], []).append((rid, rel, {k: item[k] for k in REL_META if k in item}))
    _READ["org_key"], _READ["org"] = key, inn
    return inn


def deleted():
    """{record id: reason} for records deleted from the corpus (Git keeps their text; cached by HEAD)."""
    key = _READ.get("key") or head()
    if _READ.get("deleted_key") == key and "deleted" in _READ:
        return {**_READ["deleted"], **_PENDING_DELETE}
    out, why = {}, ""
    for line in git("log", "--diff-filter=D", "--name-only", "--format=@%x1f%b", "--", RECS, check=False).stdout.splitlines():
        if line.startswith("@\x1f"):
            why = line[2:]
        elif line.startswith("@"):
            why = ""
        elif line.endswith(".md") and "/" in line:
            out.setdefault(Path(line).stem, why.strip() or "deleted")
        elif line.strip() and not why and not line.startswith("Cascade-Research"):
            why = line.strip()
    km = key_map()
    out = {k: v for k, v in out.items() if not (REPO / RECS / f"{k}.md").exists() and k not in km}  # rekeyed: renamed
    _READ["deleted_key"], _READ["deleted"] = key, out
    return {**out, **_PENDING_DELETE}


_PENDING_DELETE = {}


def retired(rid, recs):
    if not PILOT:
        return False
    return any(rel == "supersedes" or meta.get("complete") for _s, rel, meta in _org(recs).get(rid, []))


def heads(rid, recs, _seen=None):
    """[(head id, [steps])] where each step is (from, relation, meta, to). Never chooses between branches."""
    _seen = _seen or set()
    if rid in _seen:
        return []
    _seen = _seen | {rid}
    if not retired(rid, recs):
        return [(rid, [])]
    out = []
    for succ, rel, meta in _org(recs).get(rid, []):
        for h, steps in heads(succ, recs, _seen):
            out.append((h, [(rid, rel, meta, succ)] + steps))
    return out or [(rid, [])]


def _created(recs, at=None):
    """When each record was created (Git, up to memory commit `at`, default HEAD; cached per commit). Log order is
    newest first, so a record deleted and re-created keeps its latest creation at or before `at`."""
    key = at or ("HEAD", _READ.get("key"))
    if _READ.get("created_key") == key and "created" in _READ:
        return _READ["created"]
    out, cur = {}, None
    for line in git("log", "--diff-filter=A", "--no-renames", "--name-only",
                    "--format=@%aI %(trailers:key=Cascade-Research-Op,valueonly,separator=%x2c)", at or "HEAD",
                    "--", RECS, check=False).stdout.splitlines():
        if line.startswith("@"):
            when, _, op = line[1:].partition(" ")
            cur = None if op.strip() == "rekey" else when    # the rekey migration created nothing
        elif line.endswith(".md") and cur:
            out.setdefault(Path(line).stem, cur)
    for old, k in key_map().items():                 # a rekeyed card was created under its former id
        if old in out:
            out.setdefault(k, out[old])
    _READ["created_key"], _READ["created"] = key, out
    return out


def _ts(x):
    try:
        t = dt.datetime.fromisoformat(str(x).replace("Z", "+00:00"))
        return t if t.tzinfo else t.replace(tzinfo=dt.timezone.utc)
    except ValueError:
        return dt.datetime.min.replace(tzinfo=dt.timezone.utc)


def established(rid, recs):
    revs = recs[rid]["fm"].get("revisions") or []
    return max([_ts(_created(recs).get(rid, ""))] + [_ts(x.get("at")) for x in revs if isinstance(x, dict)])


def _step_cause(frm, rel, meta, to):
    if rel == "supersedes":
        return f"{frm} superseded ({meta.get('because') or 'replaced'}) by {to}"
    if meta.get("preserves") != "as_stated":
        return f"{frm} carried into {to} only as reformulated"
    return None


def exposure(rid, recs, _memo=None, _stack=None):
    """None, or {cause, distance, via}: the nearest reason this record's current grounds need reconsideration."""
    if not PILOT:
        return None
    _memo = {} if _memo is None else _memo
    _stack = _stack or set()
    if rid in _memo:
        return _memo[rid]
    if rid in _stack:
        return None
    _stack = _stack | {rid}
    best = None
    mine = established(rid, recs)
    dev = developments(recs)
    parts = {}
    for it in recs[rid]["fm"].get("relations") or []:
        if isinstance(it, dict) and "depends_on" in it:
            parts.setdefault(it["depends_on"], set()).add(str(it.get("part") or "").strip().lower())
    for rel, t, _n in rels(recs[rid]["fm"]):
        if rel == "depends_on" and t not in recs and t in deleted():
            c = {"cause": f"{t} deleted ({deleted()[t][:120]})", "distance": 1, "via": t}
            best = c if best is None or best["distance"] > 1 else best
            continue
        if rel != "depends_on" or t not in recs:
            continue
        cand = []
        for h, steps in heads(t, recs):
            if steps:                        # through a carry-over: the section it went into, if it says
                into = str(steps[-1][2].get("into") or "").strip().lower()
                want = {into} if into else {""}
            else:
                want = parts.get(t) or {""}

            def concerns(x):
                secs = x.get("sections")
                if "" in want or not isinstance(secs, list):
                    return True
                return any(w in str(c).lower() or str(c).lower() in w for w in want for c in secs)
            for st in steps:
                c = _step_cause(*st)
                if c:
                    cand.append({"cause": c, "distance": 1, "via": t})
            if dev.get(h, {}).get("refuted_by"):
                cand.append({"cause": f"{h} refuted by {dev[h]['refuted_by'][0]}", "distance": 1, "via": t})
            for x in recs[h]["fm"].get("revisions") or []:
                if isinstance(x, dict) and x.get("kind", "substantive") == "substantive" and _ts(x.get("at")) > mine \
                        and concerns(x):
                    cand.append({"cause": f"{h} revised in place since this was established ({x.get('reason', '')[:80]})",
                                 "distance": 1, "via": t})
            up = exposure(h, recs, _memo, _stack)
            if up:
                cand.append({"cause": up["cause"], "distance": up["distance"] + 1, "via": t})
        for c in cand:
            if best is None or c["distance"] < best["distance"]:
                best = c
    _memo[rid] = best
    return best


def current_grounds(rid, recs):
    """Each original dependency, its current heads and whether warrant continues through every step."""
    out = []
    for rel, t, _n in rels(recs[rid]["fm"]):
        if rel == "depends_on" and t not in recs and t in deleted():
            out.append({"original": t, "current": [], "continuous": False, "deleted": deleted()[t]})
            continue
        if rel != "depends_on" or t not in recs:
            continue
        hs = heads(t, recs)
        cur = {}
        for h, steps in hs:
            cur.setdefault(h, []).extend((st[2].get("into") or st[2].get("part")) for st in steps if st[1] == "carries")
        rests = sorted({str(it.get("part")) for it in recs[rid]["fm"].get("relations") or []
                        if isinstance(it, dict) and it.get("depends_on") == t and it.get("part")})
        out.append({"original": t, **({"rests_on_parts": rests} if rests else {}),
                    "current": [{"id": h, "sections": ps} for h, ps in cur.items()],
                    "continuous": all(_step_cause(*st) is None for _h, steps in hs for st in steps),
                    **({"branches": len(cur)} if len(cur) > 1 else {})})
    return out


def grounds_report(b):
    recs = load_read()
    rid = b.get("id", "")
    if rid not in recs:
        raise Missing(f"no record {rid!r}" + (f": deleted ({deleted()[rid][:200]}); Git keeps its text"
                                               if rid in deleted() else ""))
    ex = exposure(rid, recs) if PILOT and not retired(rid, recs) else None
    return {"id": rid, "pilot": PILOT, "retired": retired(rid, recs), "current_heads": [h for h, _s in heads(rid, recs)],
            "current_grounds": current_grounds(rid, recs), "exposed": ex,
            "reading": "Original grounds are the record's own depends_on; current grounds resolve them through "
                       "carry-overs. Warrant continues only through as_stated carry-overs. Exposure is information: "
                       "the result may survive, need another argument, or fail; finding out is mathematical work."}


def pilot_flags(rid, recs):
    if not PILOT:
        return []
    out = []
    if retired(rid, recs):
        hs = heads(rid, recs)
        bits = []
        for h, steps in hs[:3]:
            parts = [(st[2].get("into") or st[2].get("part")) for st in steps if st[1] == "carries"
                     and (st[2].get("into") or st[2].get("part"))]
            bits.append(h + (f" §{parts[0]}" if parts else ""))
        out.append("retired: now in " + "; ".join(bits) + (f" (+{len(hs) - 3} more)" if len(hs) > 3 else "")
                   + (" — branches, choose by part" if len(hs) > 1 else ""))
    ex = None if retired(rid, recs) else exposure(rid, recs)   # a retired record's grounds are its heads' business
    if ex:
        fm = recs[rid]["fm"]
        conc = isinstance(fm.get("resolution"), dict) and fm["resolution"].get("as") == "conclusion"
        out.append(("established earlier; current warrant needs reconsideration: " if conc else "exposed: ")
                   + ex["cause"] + (f" (distance {ex['distance']})" if ex["distance"] > 1 else ""))
    return out


def collapse(scored, recs):
    """Move scores of retired records to their current heads; return {head: [former ids]}."""
    via = {}
    if not PILOT:
        return via
    for rid in [k for k in scored if retired(k, recs)]:
        sc = scored.pop(rid)
        for h, _steps in heads(rid, recs):
            if h != rid:
                scored[h] = max(scored.get(h, 0), sc)
                via.setdefault(h, []).append(rid)
    return via


def now_block(rid, recs):
    out = []
    for h, steps in heads(rid, recs):
        parts = [(st[2].get("into") or st[2].get("part")) for st in steps if st[1] == "carries"]
        e = {"id": h, "title": title_of(recs[h]["body"]), "steps": [
            {"from": f, "relation": rel, **{k: v for k, v in meta.items() if k in ("part", "preserves", "because", "note")}, "to": t}
            for f, rel, meta, t in steps]}
        if parts and parts[-1] and parts[-1] != "all":
            hit = [(hh, a, z) for hh, a, z in sections_of(recs[h]["body"]) if parts[-1].lower() in hh.lower()]
            if hit:
                e["section"] = hit[0][0]
                e["text"] = recs[h]["body"][hit[0][1]:hit[0][2]].strip()[:6000]
        out.append(e)
    return out


def write_summary(fm, body):
    """Small read-back of the serialized card, including the title and final newline."""
    return {"revision": revision_of(fm, body), "body_chars": len(body),
            "body_sha256": hashlib.sha256(body.encode()).hexdigest(),
            "sections": [h for h, _, _ in sections_of(body)], "lean_count": len(fm.get("lean") or [])}


def citation_key(item):
    return tuple(item.get(k) for k in ("decl", "build", "source", "path"))


def correct_citations(original, changes):
    """Replace exact citations in one pass. Never match an edit against the result of another edit."""
    if not isinstance(changes, list) or not 1 <= len(changes) <= 40:
        raise Bad("lean_correct requires 1–40 {old, new} pairs")
    keys = [citation_key(x) for x in original]
    edits = {}
    for pair in changes:
        if not isinstance(pair, dict) or set(pair) != {"old", "new"}:
            raise Bad("each lean_correct entry needs exactly old and new")
        for side, item in pair.items():
            allowed = {"decl", "build", "source", "path"}
            if side == "new":
                allowed.add("verify_receipt")  # attached by the gateway, never copied from the old citation
            if (not isinstance(item, dict) or item.keys() - allowed or
                    not all(isinstance(item.get(k), str) and item[k].strip() for k in ("decl", "build")) or
                    any(k in item and (not isinstance(item[k], str) or not item[k].strip())
                        for k in ("source", "path"))):
                raise Bad(f"lean_correct {side}: give decl, build and the exact source and path when present")
        old, new = citation_key(pair["old"]), citation_key(pair["new"])
        if keys.count(old) != 1 or old in edits:
            raise Bad("lean_correct: old must match exactly one current citation and appear only once")
        if old == new:
            raise Bad("lean_correct: unchanged citation")
        edits[old] = pair["new"]
    if any(citation_key(v) in edits for v in edits.values()):
        raise Bad("lean_correct: a replacement cannot itself be a correction target")
    # Prefer an already present good citation, including its original evidence.
    kept = {k for k in keys if k not in edits}
    out = []
    for old, item in zip(keys, original):
        if old not in edits:
            out.append(item)
        elif citation_key(edits[old]) not in kept:
            out.append(edits[old])
            kept.add(citation_key(edits[old]))
    return out


def revise(b):
    """PILOT: improve a current account in place. Writes a new revision (reviews of the old one stop counting; a
    conclusion is withdrawn) and records why. A substantive revision (the default) exposes what was established on
    the earlier text; substantive=false marks a wording-only change that exposes nothing. With nothing changed, it
    records a reaffirmation: the record was re-examined against its current grounds, which clears exposure caused
    by earlier in-place revisions upstream and exposes nothing downstream."""
    if not PILOT:
        raise Bad("in-place revision is available only in the digestion pilot")
    who = principal(b)
    bound = bind(b, "revise")
    unknown = b.keys() - {"principal", "owner", "commission", "participant_id", "id", "reason", "request_id",
                          "title", "claim", "grade", "lean_add", "lean_correct", "expected_revision", "substantive"}
    if unknown:
        raise Bad(f"unknown fields {sorted(unknown)}. Put every body section in claim.")
    rid = b.get("id")
    reason = _text(b, "reason", 2000)

    def do():
        p, fm, body = _load_one(rid)
        recs = load_all()[0]
        if retired(rid, recs):
            raise Bad(f"{rid} is retired; revise its current account instead: {[h for h, _ in heads(rid, recs)]}")
        before = revision_of(fm, body)
        if b.get("expected_revision") is not None and b["expected_revision"] != before:
            raise Conflict("expected_revision no longer matches. Read the current card before editing.")
        corrections = b.get("lean_correct")
        if corrections is not None:
            if not b.get("expected_revision") or b.get("substantive", True) is not True or b.get("lean_add") is not None:
                raise Bad("lean_correct needs expected_revision, a substantive revision and no lean_add")
            fm["lean"] = correct_citations(fm.get("lean") or [], corrections)
        title = _text(b, "title", 300, False) or title_of(body)
        claim = b.get("claim")
        if claim is not None and (not isinstance(claim, str) or not claim.strip()):
            raise Bad("claim must be nonempty text. Omit it to retain the current body.")
        new_body = f"# {title}\n\n{claim.strip()}\n" if claim is not None else \
            body.replace(f"# {title_of(body)}", f"# {title}", 1)
        g = b.get("grade")
        if g is not None:
            if g not in GRADES or GRADES.index(g) < GRADES.index(fm.get("grade") or "remarked"):
                raise Bad("grade may be lowered in a revision, never raised")
            fm["grade"] = g
        add = b.get("lean_add")
        if add is not None:
            if not (isinstance(add, list) and 0 < len(add) <= 40 and
                    all(isinstance(x, dict) and isinstance(x.get("decl"), str) for x in add)):
                raise Bad("lean_add: a list of {decl, build or source, path?} citations")
            # A citation is the declaration at a build and source: the same name re-cited on another build or
            # source (a port, a re-pin) is a new citation. Only an exact repeat is skipped, and it is reported.
            have = {citation_key(x) for x in fm.get("lean") or [] if isinstance(x, dict)}
            fresh, skipped = [], []
            for x in add:
                key = citation_key(x)
                (skipped if key in have else fresh).append(x)
                have.add(key)
            fm["lean"] = list(fm.get("lean") or []) + fresh
            if not fresh:
                add = None
        whole = g is not None or add is not None or corrections is not None or title != title_of(body)
        changed = new_body != body or whole
        sub = b.get("substantive", True)
        if not isinstance(sub, bool):
            raise Bad("substantive is true or false")
        kind = ("substantive" if sub else "wording") if changed else "reaffirmed"

        def secmap(t):
            return {h.lower(): t[a:z].strip() for h, a, z in sections_of(t)}
        o, nw = secmap(body), secmap(new_body)
        touched = sorted(k for k in set(o) | set(nw) if o.get(k) != nw.get(k))
        if whole:
            touched.append("(whole record)")          # grade, Lean or title: every dependent is concerned
        fm.setdefault("revisions", []).append({"at": now(), "kind": kind, "from_revision": before, "reason": reason,
                                               **({"lean_correct": corrections} if corrections else {}),
                                               **({"sections": touched} if changed and "(whole record)" not in touched
                                                  else {}),
                                               "by": bound.get("participant_id") or who,
                                               "commission": bound.get("commission")})
        withdrawn = withdraw_if_revised(fm, new_body, before, "revised in place")
        p.write_text(render(fm, new_body))
        res = commit([p], "revise", rid, title, reason + (f"\n\n{withdrawn}" if withdrawn else ""), who, bound=bound)
        return {"id": rid, "kind": kind, "from_revision": before, "revision": revision_of(fm, new_body), **res,
                **({"lean_corrected": len(corrections)} if corrections else {}),
                **({"lean_added": len(fresh), "lean_skipped": [x["decl"] for x in skipped]}
                   if b.get("lean_add") is not None else {}),
                **({"acceptance_withdrawn": withdrawn} if withdrawn else {})}
    return idempotent("revise", b, do)


# ----------------------------------------------------------------------------------------------- declarations
QUAL_RE = re.compile(r"^[^\W\d][\w'!?′]*(?:\.[^\W\d][\w'!?′]*)+$")


def _cited(fm):
    return {x["decl"] for x in citations(fm) if isinstance(x, dict) and isinstance(x.get("decl"), str)}


def _mentions(body, name):
    return re.search(r"`[^`\n]*(?<![\w'])" + re.escape(name) + r"(?![\w'])[^`\n]*`", body) is not None


def decl_lookup(name, recs, f=None, limit=20):
    """Records bearing on one Lean declaration, in three labelled groups: records that cite exactly this name;
    records citing a different full name with the same last component (possibly a different declaration); records
    that mention the name or its last component in backticks without citing it."""
    active, _ = versions()
    leaf = name.rsplit(".", 1)[-1]
    dev = developments(recs)
    exact, same_leaf, mention = [], [], []
    for rid, r in recs.items():
        if f and not match(rid, r, f):
            continue
        cited = _cited(r["fm"])
        if name in cited:
            exact.append((rid, None))
        elif (lm := sorted(n for n in cited if n.rsplit(".", 1)[-1] == leaf)):
            same_leaf.append((rid, lm))
        elif _mentions(r["body"], name) or (leaf != name and _mentions(r["body"], leaf)):
            mention.append((rid, None))
    key = lambda x: (bool(dev.get(x[0], {}).get("superseded_by")), x[0])
    out, counts = [], {}
    for label, xs in (("exact", exact), ("same_short_name", same_leaf), ("mention", mention)):
        counts[label] = len(xs)
        for i, c in sorted(xs, key=key):
            e = summary(i, recs[i], active, recs=recs)
            e["match"] = label
            if label == "exact":
                e["matched_lean"] = [name]
            elif c:
                e["matched_lean"] = c
            out.append(e)
    shown = out[:limit]
    return {"active_release": active, "decl": name, "count": len(exact), "counts": counts, "shown": len(shown),
            "complete": len(shown) == len(out), "results": shown,
            "reading": "Declaration lookup. match=exact: the record's Lean citations name exactly this declaration "
                       "(count counts only these). match=same_short_name: it cites a different full name with the "
                       "same last component, possibly a different declaration. match=mention: the name or its last "
                       "component appears in backticks without a citation (textual, unverified). Citations are what "
                       "records say they rest on at the build they name, not a check against the active build "
                       "(inspect_definition does that). Within each group superseded records come last."}


def by_decl(b, recs=None):
    """Exact citations only, for many names at once (the gateway's note on Lean inspection)."""
    recs = load_read() if recs is None else recs
    names = b.get("names")
    if not isinstance(names, list) or not 1 <= len(names) <= 500 or not all(isinstance(n, str) for n in names):
        raise Bad("names: a list of 1..500 declaration names")
    per = b.get("per", 3)
    per = per if isinstance(per, int) and 0 <= per <= 10 else 3
    active, _ = versions()
    want = set(names)
    hits = {}
    for rid, r in recs.items():
        for n in _cited(r["fm"]) & want:
            hits.setdefault(n, []).append(rid)
    dev = developments(recs)
    out = {}
    for n in names:
        xs = sorted(hits.get(n, []), key=lambda i: (bool(dev.get(i, {}).get("superseded_by")), i))
        if xs:
            out[n] = {"count": len(xs), "records": [entry(i, recs, active) for i in xs[:per]]}
    return {"active_release": active, "found": out}


def exp_units(b, recs=None):
    """The experimental Lean files the memory cites, for the gateway's experimental structural index: every
    (commit, path) named by a pinned citation (`lean`/`indexed_lean` with an exp: source and a path) or linked from a
    record body as a blob URL of this repository at a full commit, with up to five citing records each."""
    recs = load_read() if recs is None else recs
    link = re.compile(r"https://github\.com/WillWhittakerDHP/Cascade-Development-Environment/blob/([0-9a-f]{40})/([^\s<>\]\)#?]+\.lean)")
    units = {}
    for rid, r in recs.items():
        found = set()
        for item in citations(r["fm"]):
            src, path = str(item.get("source", "")), item.get("path")
            if re.fullmatch(r"exp:[0-9a-f]{40}", src) and isinstance(path, str) and path.endswith(".lean"):
                found.add((src[4:], path))
        for m in link.finditer(r["body"]):
            found.add((m[1], m[2]))
        for key in found:
            units.setdefault(key, []).append(rid)
    out = [{"source": "exp:" + c, "path": p, "count": len(ids), "records": sorted(ids)[:5]}
           for (c, p), ids in sorted(units.items())]
    return {"units": out, "count": len(out)}


def open_questions(b, recs=None):
    """Open questions with the identifiers each writes in backticks and the declarations it already cites: the
    input of the gateway sweep's `answers_question` leads (constants a question names, matched structurally)."""
    recs = load_read() if recs is None else recs
    out = []
    for rid, r in sorted(recs.items()):
        fm = r["fm"]
        if fm.get("kind") != "question" or fm.get("state", "open") != "open":
            continue
        names = re.findall(r"`([A-Za-z_][\w'.]*[\w'])`", r["body"])
        out.append({"id": rid, "title": title_of(r["body"])[:200], "names": list(dict.fromkeys(names))[:40],
                    "cites": sorted(_cited(fm))})
    return {"questions": out, "count": len(out)}


# ----------------------------------------------------------------------------------------------- write log
LOG_FIELDS = {"Cascade-Research-Op": "op", "Cascade-Research-Record": "record", "Cascade-Research-Principal": "principal",
              "Cascade-Research-Commission": "commission", "Cascade-Research-Participant": "participant",
              "Cascade-Research-Alias": "alias"}


def _trailer_events(gitf, cid, rng, since):
    """Commits whose trailers name commission `cid` in the repository `gitf` reads, oldest first."""
    args = ["log", "--format=%x1e%H%x1f%aI%x1f%s%x1f%b%x1d", "--name-status", "--no-renames", "-E",
            f"--grep=^Cascade-Research-Commission: {re.escape(cid)}$"]
    if rng:
        args.append(rng)
    if since:
        args.append(f"--since={since}")
    raw = gitf(*args, check=False).stdout
    events = []
    for chunk in raw.split("\x1e"):
        if "\x1d" not in chunk:
            continue
        head_, files = chunk.split("\x1d", 1)
        parts = head_.strip("\n").split("\x1f")
        if len(parts) < 4:
            continue
        sha, at, subject, bodytxt = parts[0].strip(), parts[1], parts[2], parts[3]
        added = sorted(Path(p).stem for st, _, p in (x.partition("\t") for x in files.splitlines())
                       if st == "A" and p.startswith(RECS + "/") and p.endswith(".md"))
        t = {}
        for line in bodytxt.splitlines():
            k, _, v = line.partition(": ")
            if k in LOG_FIELDS:
                if LOG_FIELDS[k] == "alias":
                    t.setdefault("aliases", []).append(v.strip())
                else:
                    t[LOG_FIELDS[k]] = v.strip()
        if t.get("commission") != cid:
            continue
        if t.get("op") == "rekey":                     # renamed cards; it created none
            added = []
        events.append({"commit": sha, "at": at, "op": t.get("op"), "record": t.get("record"),
                       "participant": t.get("participant"), "principal": t.get("principal"), "subject": subject[:200],
                       **({"aliases": t["aliases"]} if t.get("aliases") else {}),
                       **({"records_added": added} if added else {})})
    events.reverse()
    if any(e.get("aliases") for e in events):
        # replayed from the Commissions store (a reversal): their original dates, not their place in this history
        # in the same second a replayed commit comes first, so a card write beside it is never read as earlier
        events.sort(key=lambda e: (_when(e["at"]), 0 if e.get("aliases") else 1))
    return events


def _archive():
    """The pin that ties the commission store to the card repository it left (CE-37): the card HEAD at the moment of
    transfer. Everything before it was imported with its original commit ids; everything after is read live."""
    f = CREPO / "legacy" / "ARCHIVE.json"
    return json.loads(f.read_text()) if CROOT and f.exists() else None


def _when(x):
    try:
        return dt.datetime.fromisoformat(str(x).replace("Z", "+00:00")).astimezone(dt.timezone.utc)
    except ValueError:
        return dt.datetime.min.replace(tzinfo=dt.timezone.utc)


def _events_for(cid, since):
    """(events oldest first, unavailable) for one commission. Embedded (editions, the pilot, before the transfer): the
    card repository's trailers. Separate store: the imported history (original commit ids kept, so earlier COVERS
    markers still resolve), the card writes made since the transfer point, and the store's own commits."""
    if not CROOT:
        return _trailer_events(git, cid, None, since), []
    ev, unavailable = [], []
    rank = {}               # source order, for events in the same second: history, then the store, then card writes
    leg = CREPO / "legacy" / "events" / f"{cid}.json"
    if leg.exists():
        old = [e for e in json.loads(leg.read_text()) if not since or _when(e["at"]) >= _when(since)]
        rank.update({id(e): 0 for e in old}); ev += old
    arch = _archive()
    if arch:
        h0 = arch["card_head"]
        if (git("cat-file", "-e", f"{h0}^{{commit}}", check=False).returncode == 0
                and git("merge-base", "--is-ancestor", h0, "HEAD", check=False).returncode == 0):
            new = _trailer_events(git, cid, f"{h0}..HEAD", since)
            rank.update({id(e): 2 for e in new}); ev += new
        else:
            unavailable.append(f"card repository no longer descends from the transfer point {h0[:12]}: commissioned "
                               "card writes after it cannot be listed")
    own = _trailer_events(cgit, cid, None, since)
    rank.update({id(e): 1 for e in own}); ev += own
    # Two stores share no clock tick: an event in the same second as another is ordered conservatively, a card write
    # after a store event, so a write is never read as earlier than the pass that named its neighbour.
    ev.sort(key=lambda e: (_when(e["at"]), rank[id(e)]))
    return ev, unavailable


def commission_log(b):
    """Every write the memory service committed under a commission, read from the commit trailers: records
    created, relations, maintenance, reviews, settlements, handoff versions, returns, participants. Derived from Git;
    nothing is kept by hand. Writes made outside the service, or informally (no commission), are not included."""
    cid, _ = _cid(b)
    since = b.get("since")
    if since is not None and (not isinstance(since, str) or not re.match(r"^\d{4}-\d{2}-\d{2}([T ][\d:.+Z-]*)?$", since)):
        raise Bad("since: an ISO date or time")
    events, unavailable = _events_for(cid, since)
    km = key_map()
    renamed = {}
    for e in events:                                   # cards cited by a former (dated) id read under today's key
        if e.get("record") in km:
            renamed[e["record"]] = km[e["record"]]; e["record"] = km[e["record"]]
        if e.get("records_added"):
            renamed.update({x: km[x] for x in e["records_added"] if x in km})
            e["records_added"] = [km.get(x, x) for x in e["records_added"]]
    by_op, by_part = {}, {}
    for e in events:
        by_op[e["op"]] = by_op.get(e["op"], 0) + 1
        if e["participant"]:
            by_part.setdefault(e["participant"], 0)
            by_part[e["participant"]] += 1
    out = {"commission": cid, "since": since, "events": events, "counts_by_op": by_op,
           "writes_by_participant": by_part,
           "records_created": sorted({r for e in events for r in (e.get("records_added") or [])} |
                                     {e["record"] for e in events if e["op"] == "create" and e["record"]}),
           "handoff_versions": [e["commit"] for e in events if e["op"] == "commission_handoff"],
           **({"unavailable": unavailable} if unavailable else {}),
           **({"former_ids": dict(sorted(renamed.items()))} if renamed else {}),
           "reading": "Each event is one commit by the memory service, attributed by the commission and participant "
                      "the writer was bound to; records_added lists the record files a commit added (a batch adds several). Participant attribution is who called the tool. "
                      "Earlier handoff text is in Git at the listed commits."}
    try:
        c = _cload(cid)
        filed = {m.group(1) for f in _returns(cid)
                 if (m := re.match(r"^\d{3}-((?:lead|[a-z][a-z-]{1,30}-\d{1,3}))-", f.stem))}
        quiet = [p["id"] for p in c["participants"] if p["id"] != "lead" and p["id"] not in filed]
        out["participants_without_return"] = [{"participant": p, "writes": by_part.get(p, 0)} for p in quiet]
        out["state"] = c["state"]
    except Missing:
        out["state"] = None
    return out


def _line(rid, r, active):
    fm = r["fm"]
    bits = [fm.get("kind", "?")]
    if fm.get("grade"):
        bits.append(fm["grade"])
    if fm.get("state"):
        bits.append(fm["state"] if fm["state"] != "settled" else f"settled ({settlement_label(fm)})")
    v = flag(fm, active)
    if v != "current":
        bits.append(f"{fm.get('version')} · {v}")
    if fm.get("migrated"):
        bits.append("migrated · unreviewed")
    return f"- [{card_name(rid, r['body'])}](../records/{rid}.md) — {', '.join(bits)}"


def view(name, recs=None, concept=None, record=None):
    if recs is None:
        recs, _ = load_all()
    active, _ = versions()
    hdr = f"<!-- generated by CascadeResearch from research/records; do not edit (active release {active}) -->\n"
    if PILOT and name == "exposed":
        allr = load_read()
        rows = [(k, exposure(k, allr)) for k in sorted(allr) if not retired(k, allr)]
        rows = [(k, e) for k, e in rows if e]
        out = [hdr, "# Exposed\n", "Current records whose current grounds need reconsideration, nearest cause first. "
               "Information, not assignments.\n"]
        out += [f"- {k} — {e['cause']} (via {e['via']}, distance {e['distance']})" for k, e in
                sorted(rows, key=lambda x: (x[1]["distance"], x[0]))] or ["Nothing exposed."]
        return "\n".join(out) + "\n"
    if PILOT and name != "history":
        recs = {k: v for k, v in recs.items() if not retired(k, recs)}
    sel = lambda pred: [(k, recs[k]) for k in sorted(recs, key=lambda x: (title_of(recs[x]["body"]).casefold(), x))  # noqa: E731
                        if pred(recs[k]["fm"])]
    inb = inbound_index(recs)
    if name == "register":
        out = [hdr, "# Research register — all records\n"]
        for k in KINDS:
            rows = sel(lambda f: f.get("kind") == k)
            if rows:
                out.append(f"\n## {PLURAL.get(k, k.capitalize() + 's')} ({len(rows)})\n")
                out += [_line(i, r, active) for i, r in rows]
        return "\n".join(out) + "\n"
    if name in ("findings", "opportunities", "objections"):
        k = name[:-1] if name != "opportunities" else "opportunity"
        out = [hdr, f"# {name.capitalize()}\n"]
        for _ in [None]:
            rows = sel(lambda f: f.get("kind") == k)
            for i, r in rows:
                out.append(_line(i, r, active))
                if name == "objections":
                    ans = [x for x in inb.get(i, []) if x["relation"] in ("answers", "refutes")]
                    out += [f"  - {x['relation']} by [{x['from']}](../records/{x['from']}.md)" for x in ans] or \
                           ["  - (unanswered)"]
        return "\n".join(out) + "\n"
    if name == "cross-version":
        rows = sel(lambda f: f.get("version") != active)
        out = [hdr, f"# Cross-version report (active release {active})\n",
               "A version difference is not staleness. *Checked* records list the active release in "
               "`checked_against`; *unchecked* ones have not been looked at under it.\n"]
        for fl in ("unchecked", "checked", "experimental"):
            part = [(i, r) for i, r in rows if flag(r["fm"], active) == fl]
            if part:
                out.append(f"\n## {fl.capitalize()} ({len(part)})\n")
                out += [_line(i, r, active) for i, r in part]
        return "\n".join(out) + "\n"
    if name == "settlement-candidates":
        out = [hdr, "# Settlement candidates\n", "Open records that something now answers or refutes. "
               "Settling is a deliberate act (`settle`); this view only suggests.\n"]
        for i, r in sel(lambda f: f.get("state") == "open"):
            hits = [x for x in inb.get(i, []) if x["relation"] in ("answers", "refutes")]
            if hits:
                out.append(_line(i, r, active))
                out += [f"  - {x['relation']} by [{x['from']}](../records/{x['from']}.md)" for x in hits]
        return "\n".join(out) + "\n"
    if name == "concept":
        d = on(concept or "", recs=recs, limit=500)
        out = [hdr, f"# Concept dossier — {concept}\n"]
        for k, items in d["by_kind"].items():
            out.append(f"\n## {PLURAL.get(k, k.capitalize() + 's')}\n")
            out += [_line(x["id"], recs[x["id"]], active) for x in items]
        return "\n".join(out) + "\n"
    if name == "history":
        h = history(record or "", recs=recs)
        out = [hdr, f"# History — {record}\n"]
        for n in h["nodes"]:
            out.append(_line(n["id"], recs[n["id"]], active))
        out.append("\n## Relations\n")
        out += [f"- {e['from']} —{e['relation']}→ {e['to']}" for e in h["edges"]]
        return "\n".join(out) + "\n"
    if name == "preservation":
        rows = preservation_outstanding()
        out = [hdr.replace("research/records", "research/commissions"), "# Preservation outstanding\n",
               "Commissions whose evidence an archivist PRESERVE pass has not yet taken in: stopped commissions never "
               "preserved, and any commission with returns, a handoff or writes newer than its last completed pass. "
               "Derived from the commissions and Git; nothing is kept by hand.\n"]
        for r in rows:
            out.append(f"- **{r['commission']}** ({r['state']}): " + "; ".join(r["outstanding"]))
        if not rows:
            out.append("Nothing outstanding.")
        return "\n".join(out) + "\n"
    raise Bad("view must be one of register, findings, opportunities, objections, cross-version, "
              "settlement-candidates, concept, history, preservation")


def regenerate_views(recs=None, repo=None):
    if recs is None:
        recs, _ = load_all()
    d = (repo or REPO) / VIEWS
    d.mkdir(parents=True, exist_ok=True)
    want = {"register.md": view("register", recs)}
    for n in ("findings", "opportunities", "objections", "cross-version", "settlement-candidates"):
        want[f"{n}.md"] = view(n, recs)
    for p in d.glob("*.md"):
        if p.name not in want:
            p.unlink()
    for n, t in want.items():
        if not (d / n).exists() or (d / n).read_text() != t:
            (d / n).write_text(t)


# ------------------------------------------------------------------------------------------------ reads

def tokens(s):
    return [t for t in re.findall(r"[\w][\w'-]*", normalize_text(s)) if len(t) > 1]


def lean_matches(fm, query):
    """Return matching attached declaration names, preferring an exact qualified or leaf name.

    These are record citations, not assertions that the declarations exist in the active build.
    """
    q = query.strip().lower()
    if not q:
        return []
    return sorted({x["decl"] for x in citations(fm)
                   if isinstance(x, dict) and isinstance(x.get("decl"), str)
                   and q in x["decl"].lower()})


def lean_match_score(fm, query):
    q = query.strip().lower()
    hits = lean_matches(fm, query)
    return max((14 if q in (n.lower(), n.lower().rsplit(".", 1)[-1]) else 6 for n in hits), default=0)


def match(rid, r, f):
    fm = r["fm"]
    for k in ("kind", "grade", "state", "version"):
        if f.get(k) and fm.get(k) != f[k]:
            return False
    if f.get("concept") and normalize_text(f["concept"]) not in [normalize_text(c) for c in fm.get("concepts") or []]:
        return False
    if f.get("migrated") is not None and bool(fm.get("migrated")) != f["migrated"]:
        return False
    for key, index in (("origin_commission", 0), ("source_commission", 1)):
        if f.get(key):
            query = source_commissions(f[key])
            if len(query) != 1 or query[0] not in provenance(r, rid)[index]:
                return False
    return True


def search(b, recs=None):
    if recs is None:
        recs = load_read()
    active, _ = versions()
    q = b.get("query") or ""
    if not isinstance(q, str) or len(q) > 500:
        raise Bad("query must be text up to 500 characters")
    limit = b.get("limit", 20)
    if not isinstance(limit, int) or not 1 <= limit <= 200:
        raise Bad("limit must be 1..200")
    decl = b.get("decl")
    if decl is not None and (not isinstance(decl, str) or not decl.strip() or len(decl) > 300):
        raise Bad("decl: one Lean declaration name")
    if decl or (q and QUAL_RE.fullmatch(q.strip())):
        return decl_lookup((decl or q).strip(), recs, b, limit)
    qt = tokens(q)
    phrase = normalize_text(q).strip()
    exact_commission = source_commissions(q) if SOURCE_COMMISSION_RE.fullmatch(q.strip()) else []
    want_open = b.get("open") is True
    hits, in_open = [], {}
    for rid, r in recs.items():
        if not match(rid, r, b):
            continue
        fm, body = r["fm"], r["body"]
        sec = None
        if want_open:
            if not open_card(fm):
                sec = open_sections(body)
                if not sec:
                    continue
                in_open[rid] = sec
        if not qt:
            hits.append((0, rid)); continue
        title, text = normalize_text(title_of(body)), normalize_text(sec[1] if sec else body)
        concepts = [normalize_text(x) for x in fm.get("concepts") or []]
        cons = " ".join(concepts)
        sc = lean_match_score(fm, q)
        if exact_commission:
            origin, associated = provenance(r, rid)
            sc += 20 * (exact_commission[0] in origin) + 8 * (exact_commission[0] in associated)
        for t in qt:
            sc += 5 * (t in cons.split() or any(t in c.split() for c in concepts)) \
                + 3 * (t in title) + min(text.count(t), 5) + 2 * (t in rid)
        if phrase and len(qt) > 1 and phrase in text:
            sc += 6
        if all(t in text or t in cons for t in qt):
            sc += 4
        if sc > 0:
            hits.append((sc, rid))
    sc_map = {rid: sc for sc, rid in hits}
    demote_superseded(sc_map, recs)
    via = collapse(sc_map, recs)
    hits = sorted(((v, k) for k, v in sc_map.items()), key=lambda x: (-x[0], x[1]))
    out = []
    about_commissions = bool(exact_commission or b.get("origin_commission") or b.get("source_commission"))
    for sc, rid in hits[:limit]:
        s = summary(rid, recs[rid], active, recs=recs, commissions=about_commissions)
        if via.get(rid):
            s["matched_through"] = via[rid]
        if rid in in_open:
            s["matched_section"] = in_open[rid][0]
            s["open_items"] = open_items(in_open[rid][1])
        if qt:
            s["score"] = round(sc, 1)
            s["excerpt"] = excerpt(in_open[rid][1] if rid in in_open else recs[rid]["body"], qt)
            cited = lean_matches(recs[rid]["fm"], q)
            if cited:
                s["matched_lean"] = cited
        out.append(s)
    return {"active_release": active, "count": len(hits), "shown": len(out), "complete": len(out) == len(hits), "results": out}


def open_card(fm):
    """A card that is itself open: an open question, hypothesis or obligation, or an opportunity."""
    return fm.get("kind") == "opportunity" or (fm.get("kind") in STATEFUL and fm.get("state", "open") == "open")


def open_sections(body):
    """(heading, text) of an account's openings: its sections headed Open… (## Open, ## Open questions), joined;
    None if it has none."""
    found = [(h, body[a:z].strip()) for h, a, z in sections_of(body) if re.match(r"(?i)(?:[\d.]+\s*)?open\b", h)]
    if not found:
        return None
    return found[0][0], "\n\n".join(t for _h, t in found)


def open_items(text):
    """How many openings an Open section lists (its bullets, or 1 for prose)."""
    return max(1, len(re.findall(r"(?m)^\s*[-*]\s+\S", text)))


def excerpt(body, qt, n=320):
    text = " ".join(body.split())
    low = normalize_text(text)
    pos = min([low.find(t) for t in qt if low.find(t) >= 0] or [0])
    start = max(0, pos - 80)
    return ("…" if start else "") + text[start:start + n] + ("…" if start + n < len(text) else "")


def get(b, recs=None):
    if recs is None:
        recs = load_read()
    rid = b.get("id", "")
    if rid not in recs:
        raise Missing(f"no record {rid!r}" + (f": deleted ({deleted()[rid][:200]}); Git keeps its text"
                                               if rid in deleted() else ""))
    active, _ = versions()
    r = recs[rid]
    sec = b.get("section")
    if sec == "revisions":
        return revisions_of(rid, r)
    if sec is not None:                       # targeted expansion: one section, or the table of sections
        if sec == "sources":
            fm = r["fm"]
            links = list(dict.fromkeys(u.rstrip(".,;") for u in re.findall(r"https://github\.com/[^\s<>\]\)]+", r["body"])))
            pinned = []
            for u in links:
                m = re.fullmatch(r"https://github\.com/WillWhittakerDHP/Cascade-Development-Environment/blob/([0-9a-f]{40})/(COMMISSIONS/[^#]+)(?:#.*)?", u)
                if m:
                    pinned.append({"url": u, "source_read": {"source": "exp:" + m[1], "path": m[2]}})
            candidates = []
            for item in citations(fm):
                if item.get("path"):
                    continue
                pin = str(item.get("build", "")).removeprefix("exp:")
                paths = [p["source_read"] for p in pinned if p["source_read"]["source"] == "exp:" + pin
                         and p["source_read"]["path"].endswith(".lean")]
                if paths:
                    candidates.append({"name": item["decl"], "candidate_sources": paths[:10]})
            return {"id": rid, "version": fm.get("version"), "version_source": fm.get("version_source"),
                    "origin_commissions": provenance(r, rid)[0], "source_commissions": provenance(r, rid)[1],
                    "checked_against": fm.get("checked_against") or [],
                    "inspection_candidates": candidates,
                    "compiled_inspections": [{"source": x["source"], "path": x["path"], "name": x["decl"],
                                              "expected_build": x["build"]} for x in citations(fm) if str(x.get("source", "")).startswith(("exp:", "archive:")) and x.get("path")],
                    "lean": citations(fm), "indexed_lean": fm.get("indexed_lean") or [], "source_links": links, "pinned_source_reads": pinned,
                    "note": "Cited source and verification links, not independently verified receipts. Experimental declarations are not part of the adopted build."}
        secs = sections_of(r["body"])
        toc = [{"section": h, "chars": e - a} for h, a, e in secs]
        if sec in ("", "toc", "sections"):
            return {"id": rid, "title": title_of(r["body"]), "flags": flags(r["fm"], active, rid, recs), "sections": toc,
                    "relations": [f"{rel} {t}" for rel, t, _n in rels(r["fm"])],
                    "inbound": len(inbound_index(recs).get(rid, []))}
        hit = [(h, a, e) for h, a, e in secs if h.lower() == str(sec).lower()] or \
              [(h, a, e) for h, a, e in secs if str(sec).lower() in h.lower()]
        if not hit:
            raise Missing(f"{rid} has no section {sec!r}; sections: {[t['section'] for t in toc]}")
        h, a, e = hit[0]
        return {"id": rid, "title": title_of(r["body"]), "section": h, "text": r["body"][a:e].strip(),
                "flags": flags(r["fm"], active, rid, recs), "other_sections": [t["section"] for t in toc if t["section"] != h]}
    if PILOT and retired(rid, recs):
        return {"now": now_block(rid, recs), "record": {**summary(rid, r, active, inbound_index(recs).get(rid, []), recs),
                "frontmatter": r["fm"], "body": r["body"], "revision": revision_of(r["fm"], r["body"])},
                "active_release": active,
                "note": "This record is retired: its mathematics now lives in the current account(s) under `now` "
                        "(the part it carried, and whether as stated). The original follows unchanged, as history."}
    formers = former_ids(rid)
    return {"record": {**summary(rid, r, active, inbound_index(recs).get(rid, []), recs),
                       **({"former_ids": formers} if formers else {}), "frontmatter": r["fm"],
                       "body": r["body"], "revision": revision_of(r["fm"], r["body"]),
                       "reviews": [{k: v for k, v in x.items() if k != "text"} for x in reviews_of(rid)]},
            "active_release": active,
            "note": "version_flag 'unchecked' means nobody has confirmed this record's meaning under the active "
                    "release; read its terms in its own version's vocabulary."}


# ----------------------------------------------------------------------------------------------- retrieval
# Three depths over the same ranking (deterministic: no model calls). orient (the default): one line per record,
# enough to see what is known, contested and open, within a small budget. dossier: the top records' substance (the
# claim as written, its Lean, relations and settlement grounds), excerpted at paragraph boundaries with the cut
# marked. full: every matching record's summary, as before. research_get(id, section=…) expands one record.
ORIENT_BUDGET, DOSSIER_BUDGET = 7000, 24000
KIND_ORDER = ("finding", "objection", "hypothesis", "question", "opportunity", "obligation", "decision", "note")


def rank(query, recs, concept=None):
    """(score, id) for every record bearing on `query`: concept tags, title, body, id and attached declaration names, one scale. Matches
    of every query word count for more than repeated mentions of one; records many matched records point to get a
    small lift. Newer, formal or settled records get no preference."""
    qt = tokens(query)
    if not qt:
        return []
    phrase = " ".join(qt)
    c = normalize_text(concept or query).strip()
    exact_commission = source_commissions(query) if SOURCE_COMMISSION_RE.fullmatch(query.strip()) else []
    scored = {}
    for rid, r in recs.items():
        fm, body = r["fm"], r["body"]
        cons = [normalize_text(x) for x in fm.get("concepts") or []]
        title, text = normalize_text(title_of(body)), normalize_text(body)
        sc = lean_match_score(fm, query) + 8.0 * (c in cons) + sum(3.0 * any(t in x.split() for x in cons) for t in qt)
        sc += sum(3.0 * (t in title) + min(text.count(t), 6) * 0.5 + 1.0 * (t in rid) for t in qt)
        if exact_commission:
            origin, associated = provenance(r, rid)
            sc += 20 * (exact_commission[0] in origin) + 8 * (exact_commission[0] in associated)
        if len(qt) > 1 and phrase in text:
            sc += 5
        if len(qt) > 1 and all(t in text or t in " ".join(cons) for t in qt):
            sc += 3
        if sc > 0:
            scored[rid] = sc
    for rid in list(scored):                      # hubs: records several matched records relate to
        n = sum(1 for o in scored if o != rid and any(t == rid for _r, t, _n in rels(recs[o]["fm"])))
        scored[rid] += min(n, 4) * 0.75
    demote_superseded(scored, recs)
    _READ["via"] = collapse(scored, recs)
    return sorted(((v, k) for k, v in scored.items()), key=lambda x: (-x[0], x[1]))


def lead_of(body, n=200):
    """The claim's first sentence (or first n characters), from the body after the title."""
    text = " ".join(body.split("\n", 1)[1].split()) if "\n" in body else ""
    text = re.sub(r"[#*`>_]", "", text).strip()
    m = re.match(r"(.{20,%d}?[.?!])(\s|$)" % n, text)
    out = m.group(1) if m else text[:n]
    return out + ("…" if len(out) < len(text) and not m else "")


def flags(fm, active, rid=None, recs=None):
    f = []
    v = flag(fm, active)
    if v != "current":
        f.append(f"{fm.get('version')} {v}")
    if fm.get("checked_against"):
        f.append("checked against " + ", ".join(fm["checked_against"]))
    if fm.get("migrated"):
        f.append("migrated")
    if fm.get("state") == "settled":
        f.append("settled: " + settlement_label(fm))
    elif fm.get("state") == "withdrawn":
        f.append("withdrawn")
    if rid is not None and recs is not None and rid in recs:
        f.extend(pilot_flags(rid, recs))
        f.extend(dev_flags(rid, recs))
    return f


def orient_line(rid, r, active, recs=None):
    fm = r["fm"]
    kind = "/".join(x for x in (fm.get("kind"), fm.get("grade"), fm.get("state")) if x and x != "open")
    out_rel = [f"{rel} {t}" for rel, t, _n in rels(fm) if rel in ("objects_to", "refutes", "answers", "supersedes",
                                                                   "refines", "depends_on")][:2]
    bits = [f"{rid} · {kind} · {title_of(r['body'])}", f"— {lead_of(r['body'])}"]
    if out_rel:
        bits.append("[" + "; ".join(out_rel) + "]")
    fl = flags(fm, active, rid, recs)
    if fl:
        bits.append("(" + "; ".join(fl) + ")")
    sec = None if open_card(fm) else open_sections(r["body"])
    if sec:
        bits.append(f"[open: {open_items(sec[1])} in section {sec[0]!r}]")
    return " ".join(bits)


def sections_of(body):
    """(heading, start, end) of the body's ## sections; the part before the first is the claim."""
    marks = [(m.group(1).strip(), m.start()) for m in re.finditer(r"^#{2,4}\s+(.+)$", body, re.M)]
    first = body.find("\n") + 1 if "\n" in body else len(body)
    out = [("claim", first, marks[0][1] if marks else len(body))]
    for i, (h, pos) in enumerate(marks):
        out.append((h, pos, marks[i + 1][1] if i + 1 < len(marks) else len(body)))
    return [(h, a, b) for h, a, b in out if body[a:b].strip()]


def excerpt_paragraphs(text, n):
    """Up to n characters, cut at a paragraph (or sentence) boundary; says what was left out."""
    text = text.strip()
    if len(text) <= n:
        return text, None
    cut = text.rfind("\n\n", 0, n)
    if cut < n * 0.5:
        cut = max(text.rfind(". ", 0, n) + 1, int(n * 0.8))
    return text[:cut].rstrip(), len(text) - cut


def dossier_entry(rid, r, recs, active, per):
    fm, body = r["fm"], r["body"]
    secs = sections_of(body)
    claim = body[secs[0][1]:secs[0][2]] if secs else ""
    text, left = excerpt_paragraphs(claim, per)
    e = {"id": rid, "title": title_of(body), "kind": fm.get("kind"), "grade": fm.get("grade"),
         "state": fm.get("state"), "flags": flags(fm, active, rid, recs), "claim": text}
    if left:
        e["claim_cut"] = (f"{left} more characters of the claim not shown (qualifications may be among them): "
                          f"research_get(id, section='claim')")
    if len(secs) > 1:
        e["sections"] = [f"{h} ({b - a} chars)" for h, a, b in secs[1:]]
    if citations(fm):
        e["lean"] = [x["decl"] for x in citations(fm)]
    if fm.get("bridge"):
        e["bridge"] = fm["bridge"][:400]
    rl = [f"{rel} {t}: {title_of(recs[t]['body'])[:90]}" for rel, t, _n in rels(fm) if t in recs]
    if rl:
        e["relations"] = rl[:12]
    if isinstance(fm.get("resolution"), dict) and fm.get("state") == "settled":
        res = fm["resolution"]
        e["settled"] = {k: res[k] for k in ("as", "claim_type", "scope", "examined", "revised_since") if k in res}
        e["settled_by"] = fm.get("settled_by")
    return e


def on(concept, recs=None, limit=None, depth="orient", offset=0, budget=None):
    """What the memory holds on a concept, at a chosen depth (see the retrieval note above)."""
    if recs is None:
        recs = load_read()
    if not isinstance(concept, str) or not concept.strip() or len(concept) > 100:
        raise Bad("concept is required (up to 100 characters)")
    if depth not in ("orient", "dossier", "full"):
        raise Bad("depth: orient (default: one line each), dossier (the top records' substance) or full")
    active, _ = versions()
    ranked = rank(concept, recs, concept)
    total = len(ranked)
    if not isinstance(offset, int) or offset < 0:
        raise Bad("offset: a non-negative integer")
    ranked = ranked[offset:]
    cons = {}
    for _sc, rid in ranked[:40]:
        for x in recs[rid]["fm"].get("concepts") or []:
            if x.lower() != concept.lower().strip():
                cons[x] = cons.get(x, 0) + 1
    related = [k for k, _v in sorted(cons.items(), key=lambda kv: (-kv[1], kv[0]))[:12]]
    base = {"concept": concept, "active_release": active, "depth": depth, "matched": total, "offset": offset}
    if depth == "full":
        lim = limit if isinstance(limit, int) and 1 <= limit <= 200 else 60
        by_kind = {}
        for _sc, i in ranked[:lim]:
            by_kind.setdefault(recs[i]["fm"].get("kind"), []).append(summary(i, recs[i], active, recs=recs))
        shown = min(lim, len(ranked))
        return dict(base, shown=shown, complete=offset + shown >= total, related_concepts=related,
                    by_kind=dict(sorted(by_kind.items(), key=lambda kv: KIND_ORDER.index(kv[0]) if kv[0] in KIND_ORDER else 99)))
    if depth == "orient":
        cap = budget if isinstance(budget, int) and 1000 <= budget <= 40000 else ORIENT_BUDGET
        lim = limit if isinstance(limit, int) and 1 <= limit <= 200 else 200
        groups, used, shown = {}, 0, 0
        counts = {}
        for _sc, i in ranked:
            k = recs[i]["fm"].get("kind")
            counts[k] = counts.get(k, 0) + 1
        for _sc, i in ranked[:lim]:
            ln = orient_line(i, recs[i], active, recs)
            if _READ.get("via", {}).get(i):
                ln += " [matched through former formulation " + ", ".join(_READ["via"][i][:2]) + "]"
            if used + len(ln) > cap:
                break
            groups.setdefault(recs[i]["fm"].get("kind"), []).append(ln)
            used += len(ln); shown += 1
        out = dict(base, shown=shown, complete=offset + shown >= total,
                   counts_by_kind=dict(sorted(counts.items(), key=lambda kv: KIND_ORDER.index(kv[0]) if kv[0] in KIND_ORDER else 99)),
                   records=dict(sorted(groups.items(), key=lambda kv: KIND_ORDER.index(kv[0]) if kv[0] in KIND_ORDER else 99)),
                   related_concepts=related)
        out["next"] = ("research_on(concept, depth='dossier') for the top records' substance; research_get(id) or "
                       "research_get(id, section=…) for one record" +
                       ("" if out["complete"] else f"; research_on(concept, offset={offset + shown}) for the next "
                        f"{total - offset - shown} lines"))
        out["reading"] = ("Lines are ranked by relevance (tags, title, text, links), never by date, grade or state. "
                          "Each shows the claim's first sentence only: qualifications, rival accounts and evidence "
                          "are in the record. Flags: version not confirmed under the active release; migrated "
                          "(transcribed from the earlier register, not yet reviewed); how it was settled.")
        return out
    cap = budget if isinstance(budget, int) and 2000 <= budget <= 60000 else DOSSIER_BUDGET
    lim = limit if isinstance(limit, int) and 1 <= limit <= 30 else 8
    per = max(600, min(2400, cap // max(lim, 1) - 400))
    entries, used = [], 0
    for _sc, i in ranked[:lim]:
        e = dossier_entry(i, recs[i], recs, active, per)
        if _READ.get("via", {}).get(i):
            e["matched_through"] = _READ["via"][i]
        n = len(json.dumps(e, ensure_ascii=False))
        if entries and used + n > cap:
            break
        entries.append(e); used += n
    return dict(base, shown=len(entries), complete=offset + len(entries) >= total, records=entries,
                related_concepts=related,
                next=("research_get(id, section=…) expands a record; research_on(concept, depth='dossier', "
                      f"offset={offset + len(entries)}) continues"),
                reading=("Each claim is the record's own text, excerpted at a paragraph boundary; a cut is marked "
                         "with what was left out. Grades say what kind of warrant a record has (formal: Lean "
                         "establishes it as stated; argued; conjectured; remarked). Interpretation is yours."))


def history(rid, recs=None, depth=2):
    if recs is None:
        recs = load_read()
    if rid not in recs:
        raise Missing(f"no record {rid!r}" + (f": deleted ({deleted()[rid][:200]}); Git keeps its text"
                                               if rid in deleted() else ""))
    if not isinstance(depth, int) or not 1 <= depth <= 4:
        raise Bad("depth must be 1..4")
    active, _ = versions()
    inn = inbound_index(recs)
    seen, frontier, edges = {rid}, [rid], set()
    for _ in range(depth):
        nxt = []
        for n in frontier:
            for rel, t, _note in rels(recs[n]["fm"]):
                if t in recs:
                    edges.add((n, rel, t))
                    if t not in seen:
                        seen.add(t); nxt.append(t)
            for x in inn.get(n, []):
                edges.add((x["from"], x["relation"], n))
                if x["from"] not in seen:
                    seen.add(x["from"]); nxt.append(x["from"])
        frontier = nxt
    made = _created(recs)                     # in the order the cards were made (keys carry no order)
    nodes = [summary(i, recs[i], active, recs=recs, commissions=True) for i in sorted(seen, key=lambda i: (made.get(i, ""), i))]
    return {"record": rid, "nodes": nodes, "edges": [{"from": a, "relation": r, "to": c} for a, r, c in sorted(edges)]}


def _reserved_role_participants():
    """Participants issued before reserved roles were refused (CE-37): any `owner` or `informal` role carries authority
    it should not. Reported so the Owner can see whether any exist; none is changed here."""
    out = []
    d = CREPO / COMS
    for f in sorted(d.glob("*/commission.yaml")) if d.is_dir() else []:
        try:
            for p in (yaml.safe_load(f.read_text()) or {}).get("participants", []):
                if p.get("role") in RESERVED_ROLES - {"lead"}:
                    out.append(f"{f.parent.name}:{p.get('id')}")
        except (OSError, yaml.YAMLError):
            continue
    return out


def status():
    recs, perr = load_all()
    active, releases = versions()
    errs = validate_all(recs, perr)
    counts = {}
    for r in recs.values():
        counts[r["fm"].get("kind", "?")] = counts.get(r["fm"].get("kind", "?"), 0) + 1
    ps = json.loads(PUSH_STATE.read_text()) if PUSH_STATE.exists() else None
    ahead = None
    if REMOTE and git("rev-parse", "--verify", "-q", f"origin/{BRANCH}", check=False).returncode == 0:
        ahead = int(git("rev-list", "--count", f"origin/{BRANCH}..HEAD").stdout.strip() or 0)
    return {"service": "cascade-research", "service_sha256": SERVICE_SHA256, "edition": EDITION, "head": head(), "branch": BRANCH, "remote": REMOTE or None,
            "revision": revision_identity(),
            "commissions": {"store": "separate" if CROOT else "embedded", "paused": PAUSE.exists(),
                            "head": cgit("rev-parse", "HEAD", check=False).stdout.strip() or None,
                            "archive": (_archive() or {}).get("card_head"),
                            "reserved_role_participants": _reserved_role_participants()},
            "unpushed_commits": ahead, "last_push": ps, "records": len(recs), "by_kind": counts,
            "migrated_unreviewed": sum(bool(r["fm"].get("migrated")) for r in recs.values()),
            "active_release": active, "valid": not errs, "errors": errs[:30]}


def schema():
    return {"format": "research/FORMAT.md in the record repository", "kinds": KINDS,
            "graded_kinds": sorted(GRADED), "stateful_kinds": sorted(STATEFUL), "grades": GRADES,
            "states": STATES, "relations": RELATIONS,
            "preserved": list(PRESERVED) + ["body (title and claim)"],
            "revised": "research_revise changes the body, title and Lean citations, and may lower the grade; id, kind, "
                       "version, version_source and bridge never change",
            "maintained": ["concepts", "checked_against", "migrated → false",
                           "indexed_lean (append existing inline citations with their pinned compiler receipts)",
                           "added relations", "state/settled_by via settle"],
            "provenance": "Cards carry no provenance: no author, origin or books. Who wrote a card and under which "
                          "commission is in the memory's Git history and commit trailers (research_log, research_changes; "
                          "origin_commission in research_search reads the creating commit).",
            "version_source": {"version": "archive:sha256:<full digest> for archive vocabularies, exp:<commit> for Git experiments",
                               "fields": ["locator (where the original is durably kept; required for archive versions)",
                                          "member (optional: the file or passage inside it)",
                                          "foundation (optional: the exact earlier vocabulary an experimental result was built on)"],
                               "evidence": "Keep inspect_experimental.lean_citation in lean; checked_against records a later applicability check.",
                               "scope": "Where a claim applies, and what is proved versus proposed, is mathematics: state it in "
                                        "the claim (hypotheses, scope), or as its own card related to this one."},
            "ids": "Each card's id is a key the service issues (eight letters and digits, e.g. k7q2mxwh): no date, order, "
                   "Book, commission, author or grade, never reused. Cite a card as '<key> — <title>'; a retitle keeps "
                   "the key. Former dated ids (YYYY-MM-DD-slug) are kept in research/keys/former-ids.json: reading "
                   "tools resolve them, writes refuse them.",
            "overlap": "Batch preview suggests candidates. Record independent evidence with supports; same_claim_as needs human grounds.",
            "recovery": "RR-01 etc. is a retrospective investigation, with issued participants and no development phase.",
            "rules": [
                "A grade records the kind of warrant, not importance. It is never raised in place: write a new record "
                "at the higher grade that supports or answers the old one. A revision may lower it.",
                "formal: the claim AS STATED is established by the referenced Lean declarations at the named build, "
                "subject to their assumptions. If an interpretation is needed to reach the claim, record it as "
                "`bridge` and grade the record argued.",
                "Agents writing during an investigation default to remarked or conjectured unless they attach Lean "
                "meeting the formal test, or a complete argument.",
                "version is the vocabulary the record's terms mean in; it never changes. When a later version leaves "
                "the meaning unchanged, add it to checked_against once someone has confirmed that.",
                "Adding a relation is always allowed; removing or retyping one needs a reason.",
                "Settling (state ≠ open) names the settling record; reopening is allowed with a reason.",
                "Settling records its grounds (FORMAT §8): reason, settling record, and any scope, ledger-verified "
                "draws and reviews. Only conclusion=true is held to the firm rule: stated scope, a completed draw or "
                "concluded sealed examination under the settling commission, and a research_review from another "
                "commission at the record's current revision. A later revision withdraws a conclusion and marks an "
                "ordinary settlement as revised since. Only the lead or the Owner changes a state; adoption is Will's.",
                "Correcting a record's own claim (its wording, its scope, a mistake in it) is a revision "
                "(research_revise, with a reason): the record keeps its id, the earlier text, the reason and who "
                "revised it stay readable (research_get section=\"revisions\"), reviews stay with the revision they "
                "read, and a conclusion resting on the earlier text is withdrawn. A genuinely different claim is a new "
                "record, related to the old one (supersedes, refines, refutes…).",
                "Deleting a record (research_maintain delete=<why>) is for a commission's lead or archivist; Git "
                "keeps its text and the reason.",
                "When unsure of the kind, use note."],
            "body": "Give title separately. Put the entire Markdown body in claim, including all discussion, "
                    "examples, sections and open questions. Check stored.sections and stored.body_chars on writes.",
            "outside_body": "context is informal attribution only (ignored within a commission). A reason is "
                            "recorded in history. Neither contributes text to the body.",
            "citation_correction": "research_revise with expected_revision, reason and lean_correct pairs of old "
                                   "and new (decl, build, exact source and path when present). Omit receipts. "
                                   "This is substantive and separate from lean_add."}


# ----------------------------------------------------------------------------------------------- writes

def idempotent(op, b, fn):
    rid = b.get("request_id", "")
    if not REQ_RE.match(rid or ""):
        raise Bad("request_id must be 6-64 characters of [A-Za-z0-9._-], starting with a letter "
                  f"(got {str(rid)[:80]!r})")
    params = {k: v for k, v in b.items() if k not in ("request_id", "principal")}
    fp = hashlib.sha256(canon({"op": op, **params}).encode()).hexdigest()
    REQ.mkdir(exist_ok=True)
    rf = REQ / f"{rid}.json"
    rec = json.loads(rf.read_text()) if rf.exists() else None
    if rec and rec.get("stage") == "refused":
        rec = None                      # a refused write committed nothing: the id may be retried, corrected
    if rec and rec["fingerprint"] != fp:
        raise Conflict("request_id already used with different parameters; use a new id")
    if rec and rec.get("stage") == "complete":
        return dict(_rekeyed(rec["result"]), replayed=True)
    if not rec:
        rec = {"request_id": rid, "op": op, "principal": b.get("principal"), "fingerprint": fp,
               "params": params, "accepted_at": now(), "stage": "accepted"}
        atomic(rf, json.dumps(rec, indent=1, default=str))
    try:
        result = fn()
    except Bad as e:                    # refusals happen before any commit (writes roll back on refusal)
        rec.update(stage="refused", refused_at=now(), error=str(e)[:2000])
        atomic(rf, json.dumps(rec, indent=1, default=str))
        raise
    rec.update(stage="complete", completed_at=now(), result=result)
    atomic(rf, json.dumps(rec, indent=1, default=str))
    return dict(result, replayed=False)


def _rekeyed(x):
    """A stored result as it reads now: any value that is exactly a former card id becomes the card's key."""
    if isinstance(x, dict):
        return {k: _rekeyed(v) for k, v in x.items()}
    if isinstance(x, list):
        return [_rekeyed(v) for v in x]
    return current_id(x) if isinstance(x, str) else x


def principal(b):
    p = b.get("principal")
    if not isinstance(p, str) or not p.strip() or len(p) > 120:
        raise Bad("principal missing (the gateway supplies it)")
    return p.strip()


def commit(paths_changed, op, rid, title, reason, who, push=True, bound=None):
    """Validate the whole set as it now stands on disk; on any error restore and refuse; else commit + push.
    bound: the commission binding (bind()); recorded as commit trailers, so git log shows who wrote what under which
    commission."""
    recs, perr = load_all()
    errs = validate_all(recs, perr)
    if errs:
        git("checkout", "-q", "--", RECS, check=False)
        git("clean", "-q", "-fd", "--", RECS, check=False)
        raise Bad("refused: the record set would be invalid: " + "; ".join(errs[:10]))
    regenerate_views(recs)
    git("add", "-A", "research")
    if git("diff", "--cached", "--quiet", check=False).returncode == 0:
        return {"committed": False, "note": "no change"}
    msg = f"research {op}: {rid} — {title}"[:200]
    if reason:
        msg += f"\n\n{reason.strip()}"
    msg += f"\n\nCascade-Research-Op: {op}\nCascade-Research-Record: {rid}\nCascade-Research-Principal: {who}"
    if bound and bound.get("commission"):
        msg += (f"\nCascade-Research-Commission: {bound['commission']}"
                f"\nCascade-Research-Participant: {bound['participant_id']}")
    elif bound:
        msg += "\nCascade-Research-Via: informal (no commission)"
        if bound.get("context"):
            msg += f"\nCascade-Research-Context: {bound['context']}"
    git("-c", f"user.name={who} via CascadeResearch", "-c", "user.email=cascade-research@users.noreply.github.com",
        "commit", "-q", "-m", msg)
    out = {"committed": True, "commit": head()}
    if op in ("create", "revise"):
        out["stored"] = write_summary(recs[rid]["fm"], recs[rid]["body"])
    if push and REMOTE:
        out["push"] = remote_sync()
    return out


def _text(b, k, n, required=True):
    v = b.get(k)
    if v is None and not required:
        return None
    if isinstance(v, str) and len(v) > n:
        raise Bad(f"{k} is too long ({len(v)} characters; at most {n})")
    if not isinstance(v, str) or not v.strip():
        raise Bad(f"{k} is required (text up to {n} characters)" if required else f"{k} must be text ≤{n}")
    return v.strip()


def _list(b, k, rx, n=20):
    v = b.get(k) or []
    if not isinstance(v, list) or len(v) > n or not all(isinstance(x, str) and rx.match(x) for x in v):
        raise Bad(f"{k} must be a list of up to {n} short labels")
    return v


CREATE_CONTROL = {"principal", "owner", "request_id", "commission", "participant_id", "context", "reason", "migrated",
                  "store"}


def new_record(b, who, used_ids, seed):
    """A new card from research_record fields. Its key is issued from `seed`, the creation's identity (the request
    for a single record, the item's request identity in a batch), so a retry or a preview gets the same key."""
    named = sorted(k for k in ("date", "slug", "id") if b.get(k) is not None)
    if named:
        raise Bad(f"the service issues every card's key; the title is its readable name (drop {named})")
    unknown = b.keys() - CREATE_FIELDS - CREATE_CONTROL
    if unknown:
        raise Bad(f"unknown fields {sorted(unknown)}")
    kind = b.get("kind")
    if kind not in KINDS:
        raise Bad(f"kind must be one of {KINDS} (when unsure, note)")
    title = _text(b, "title", 300)
    claim = _text(b, "claim", 50_000)
    if claim.startswith("# "):
        raise Bad("give the title in `title`; `claim` is the body after it")
    version = b.get("version") or versions()[0]
    rid = issue_key(seed, used_ids)
    fm = {"id": rid, "kind": kind}
    if kind in GRADED:
        fm["grade"] = b.get("grade") or "remarked"
    elif b.get("grade"):
        raise Bad(f"kind {kind} carries no grade")
    fm["version"] = version
    if kind in STATEFUL:
        fm["state"] = "open"
    fm["concepts"] = [unicodedata.normalize("NFC", c.lower()) for c in _list(b, "concepts", re.compile(r"^.{1,60}$"))]
    if b.get("version_source") is not None:
        fm["version_source"] = b["version_source"]
    if b.get("lean"):
        fm["lean"] = b["lean"]
    if b.get("bridge"):
        fm["bridge"] = _text(b, "bridge", 4000)
    relations = b.get("relations") or []
    if not isinstance(relations, list) or len(relations) > 50:
        raise Bad("relations must be a list of {relation: target_id, note?}")
    fm["relations"] = relations
    if b.get("migrated"):
        fm["migrated"] = True
    body = f"# {title}\n\n{claim}"
    return rid, fm, body


def create(b):
    who = principal(b)
    bound = bind(b, "create")

    def do():
        recs, _ = load_all()
        rid, fm, body = new_record(b, who, taken_ids(recs), f"create\n{who}\n{b.get('request_id')}")
        errs = check_record(rid, fm, body, set(recs) | {rid}, versions()[0])
        if errs:
            raise Bad("; ".join(errs))
        p = REPO / RECS / f"{rid}.md"
        p.write_text(render(fm, body))
        res = commit([p], "create", rid, title_of(body), b.get("reason"), who, bound=bound)
        if b.get("context") or b.get("reason"):
            res["outside_body"] = [k for k in ("context", "reason") if b.get(k)]
        return {"id": rid, "name": card_name(rid, body), "file": f"{RECS}/{rid}.md", "grade": fm.get("grade"), **res}
    return idempotent("create", b, do)


CREATE_FIELDS = {"kind", "title", "claim", "grade", "version", "version_source", "concepts", "relations",
                 "lean", "bridge"}


def overlap_candidates(recs, added):
    """Shortlist records to read. Shared vocabulary or a declaration is not mathematical equivalence."""
    index = {}
    for rid, record in recs.items():
        if retired(rid, recs):
            continue
        fm = record["fm"]
        index[rid] = (normalize_text(title_of(record["body"])), {x["decl"] for x in citations(fm)},
                      {normalize_text(c) for c in fm.get("concepts") or []})
    candidates = {}
    for rid in added:
        title, decls, concepts = index[rid]
        hits = []
        for other, (t, d, c) in index.items():
            if other == rid:
                continue
            common, tags = sorted(decls & d), sorted(concepts & c)
            if title == t or common or tags:
                score = (bool(common), title == t, len(tags))
                hits.append((score, other, {"id": other, "same_title": title == t, "declarations": common[:3],
                                           "concepts": tags[:5], "version": recs[other]["fm"]["version"]}))
        if hits:
            candidates[rid] = [v for _, _, v in sorted(hits, reverse=True)[:5]]
    return candidates


ITEMS = "research/batches/items"


def _item_receipt_path(who, irid):
    return f"{ITEMS}/{hashlib.sha256(f'{who}\n{irid}'.encode()).hexdigest()[:40]}.json"


def changed_since(base):
    """Record ids whose files changed (or vanished) between `base` and HEAD: what a batch previewed at `base` may
    have read before another writer moved the memory."""
    if not isinstance(base, str) or not re.fullmatch(r"[0-9a-f]{7,40}", base) or \
            git("cat-file", "-e", f"{base}^{{commit}}", check=False).returncode:
        raise Bad("expected_head: not a commit of this memory (pass the head the preview returned)")
    if git("merge-base", "--is-ancestor", base, "HEAD", check=False).returncode:
        raise Bad("expected_head: not an earlier state of this memory; preview again")
    out = git("diff", "--name-only", base, "HEAD", "--", RECS).stdout.split()
    return {Path(x).stem for x in out if x.endswith(".md")}


def _relation_targets(item):
    return {v for r in item.get("relations") or [] if isinstance(r, dict)
            for k, v in r.items() if k not in REL_META and isinstance(v, str)}


def plan_items(items, who, base=None, commit_ok=False):
    """Per-item plan for a batch (#264). Each item has a request identity (its own `request_id`, or one derived
    from its content) and an outcome: written (would_write in a preview), already_written (that identity was
    committed before, with the same content), or refused with the reason. An item is refused, and the rest go on,
    when it is invalid, when its identity was used for different content, when it relates to a record that changed
    since `base` (the head its author previewed), or when it relates to a refused item of the same batch."""
    if not isinstance(items, list) or not 1 <= len(items) <= 50:
        raise Bad("records must contain 1 to 50 new records")
    recs, errors = load_all()
    changed = changed_since(base) if base and base != head() else set()
    outcomes, pending, seen = [], [], {}
    for index, raw in enumerate(items, 1):
        o = {"index": index}
        outcomes.append(o)
        if not isinstance(raw, dict):
            o.update(outcome="refused", reason="expected an object with research_record fields"); continue
        item = dict(raw)
        irid = item.pop("request_id", None)
        fp = hashlib.sha256(canon({"principal": who, **item}).encode()).hexdigest()
        if irid is None:
            irid = "item-" + fp[:32]
        o["request_id"] = irid
        if not isinstance(irid, str) or not REQ_RE.match(irid):
            o.update(outcome="refused", reason="request_id: 6-64 characters of [A-Za-z0-9._-], starting with a letter")
            continue
        if item.keys() - CREATE_FIELDS:
            o.update(outcome="refused", reason=f"unknown fields {sorted(item.keys() - CREATE_FIELDS)}"); continue
        if irid in seen:
            o.update(outcome="refused", reason=f"request_id repeats item {seen[irid]} of this batch"); continue
        seen[irid] = index
        rp = REPO / _item_receipt_path(who, irid)
        if rp.is_file():
            prior = json.loads(rp.read_text())
            if prior["fingerprint"] != fp:
                o.update(outcome="refused", reason="request_id already used for a different record; use a new id")
            else:
                o.update(outcome="already_written", id=current_id(prior["id"]),
                         commit=git("log", "-1", "--format=%H", "--", _item_receipt_path(who, irid)).stdout.strip())
            continue
        hit = sorted(_relation_targets(item) & changed)
        if hit:
            o.update(outcome="refused", conflict=hit,
                     reason=f"conflict: {', '.join(hit)} changed after {base[:12]} (the head you previewed): read "
                            "it again, then resend this item")
            continue
        pending.append((o, item, fp))
    added = {}
    taken = taken_ids(recs)
    for o, item, fp in pending:                 # keys come from each item's identity, as the preview issued them
        try:
            rid, fm, body = new_record(item, who, taken, f"item\n{who}\n{o['request_id']}")
            taken.add(rid)
        except (TypeError, ValueError, AttributeError, Bad) as exc:
            o.update(outcome="refused", reason=str(exc)[:1000]); continue
        recs[rid] = {"fm": fm, "body": body, "file": f"{RECS}/{rid}.md"}
        o["id"], o["_fp"] = rid, fp
        added[rid] = o
    for _ in range(len(added) + 1):             # drop invalid items; items resting on them fall in the next pass
        problems = validate_all(recs, errors)
        bad, other = {}, []
        for x in problems:
            rid = x.split(":", 1)[0]
            (bad.setdefault(rid, []).append(x) if rid in added else other.append(x))
        if other:
            raise Bad("the record set is already invalid, so nothing can be added: " + "; ".join(other[:5]))
        if not bad:
            break
        for rid, xs in bad.items():
            o = added.pop(rid); recs.pop(rid)
            o.pop("id"); o.pop("_fp")
            o.update(outcome="refused", reason="; ".join(xs)[:1000])
    for o in added.values():
        o["outcome"] = "written" if commit_ok else "would_write"
        if not commit_ok:
            r = recs[o["id"]]
            o["preview"] = write_summary(*parse(render(r["fm"], r["body"])))
    return recs, outcomes, list(added), changed


def _public(outcomes):
    return [{k: v for k, v in o.items() if not k.startswith("_")} for o in outcomes]


def create_batch(b):
    """Register up to 50 records. Preview (dry_run, the default) writes nothing. A commit writes every item that can
    be written in one commit and reports each item's outcome; a refused item never blocks the others (#264)."""
    who = principal(b)
    unknown = b.keys() - {"principal", "owner", "commission", "participant_id", "context", "request_id",
                          "records", "dry_run", "expected_head"}
    if unknown:
        raise Bad(f"unknown batch fields {sorted(unknown)}")
    if not isinstance(b.get("dry_run", True), bool):
        raise Bad("dry_run must be a boolean")
    if b.get("dry_run", True):
        bind(b, "create")
        recs, outcomes, ids, _ = plan_items(b.get("records"), who)
        return {"dry_run": True, "committed": False, "ids": ids, "head": head(), "items": _public(outcomes),
                **({"outside_body": ["context"]} if b.get("context") else {}),
                "nearby_records": overlap_candidates(recs, ids)}
    key = b.get("request_id")
    if not isinstance(key, str) or not REQ_RE.fullmatch(key):
        raise Bad("provide a valid request_id to commit a batch")
    # The receipt shares the Git commit with the records. It survives a crash after publication
    # but before the request journal is completed, including a retry on another calendar date.
    receipt = f"research/batches/{key}.json"
    signature = hashlib.sha256(canon(b).encode()).hexdigest()

    def apply():
        if (REPO / receipt).is_file():
            saved = json.loads((REPO / receipt).read_text())
            if saved["fingerprint"] != signature:
                raise Conflict("batch request_id already used with different parameters")
            revision = git("log", "-1", "--format=%H", "--", receipt).stdout.strip()
            items = saved.get("items") or [{"index": i, "outcome": "written", "id": x}
                                           for i, x in enumerate(saved["ids"], 1)]
            items = [dict(o, id=current_id(o["id"])) if o.get("id") else o for o in items]   # a card since rekeyed
            result = {"committed": True, "ids": [current_id(x) for x in saved["ids"]], "commit": revision,
                      "items": items}
            if REMOTE:
                result["push"] = remote_sync()
            return result
        bound = bind(b, "create")
        base = b.get("expected_head")
        if git("status", "--porcelain", "--", "research").stdout:
            raise Conflict("research checkout has pending changes; batch was not applied")
        recs, outcomes, ids, changed = plan_items(b.get("records"), who, base, commit_ok=True)
        result = {"items": _public(outcomes), "ids": ids}
        if changed:
            result["rebased"] = {"from": base, "onto": head(), "changed_meanwhile": sorted(changed)[:50],
                                 "note": "other writes landed after your preview; items that don't rest on them "
                                         "were written on top"}
        if not ids:
            return dict(result, committed=False, note="nothing new to write: see each item's outcome")
        # Prepare an entire revision off the live branch. Readers only see the fast-forward.
        with tempfile.TemporaryDirectory(prefix="record-batch-", dir=ROOT) as tmp:
            work = Path(tmp) / "work"
            git("worktree", "add", "--detach", "-q", str(work), "HEAD")
            try:
                for rid in ids:
                    r = recs[rid]
                    (work / r["file"]).write_text(render(r["fm"], r["body"]))
                regenerate_views(recs, repo=work)
                (work / ITEMS).mkdir(parents=True, exist_ok=True)
                for o in outcomes:
                    if o.get("outcome") == "written":
                        p = work / recs[o["id"]]["file"]
                        o["stored"] = write_summary(*parse(p.read_text()))
                        (work / _item_receipt_path(who, o["request_id"])).write_text(canon(
                            {"request_id": o["request_id"], "principal": who, "fingerprint": o["_fp"],
                             "id": o["id"], "batch": key}) + "\n")
                result["items"] = _public(outcomes)
                (work / receipt).write_text(canon({"fingerprint": signature, "ids": ids,
                                                   "items": _public(outcomes)}) + "\n")
                git("-C", str(work), "add", "--", "research")
                trailers = [f"Cascade-Research-Principal: {who}", "Cascade-Research-Op: batch"]
                if bound.get("commission"):
                    trailers.extend([f"Cascade-Research-Commission: {bound['commission']}",
                                     f"Cascade-Research-Participant: {bound['participant_id']}"])
                else:
                    trailers.append("Cascade-Research-Via: informal (no commission)")
                    if bound.get("context"):
                        trailers.append(f"Cascade-Research-Context: {bound['context']}")
                refused = sum(1 for o in outcomes if o.get("outcome") == "refused")
                git("-C", str(work), "-c", f"user.name={who} via CascadeResearch", "-c",
                    "user.email=cascade-research@users.noreply.github.com", "commit", "-qm",
                    f"research batch: {key} ({len(ids)} records" + (f", {refused} refused" if refused else "") + ")",
                    "-m", "\n".join(trailers))
                revision = git("-C", str(work), "rev-parse", "HEAD").stdout.strip()
                git("merge", "--ff-only", revision)
            finally:
                git("worktree", "remove", "--force", str(work), check=False)
        for o in result["items"]:
            if o.get("outcome") == "written":
                o["commit"] = revision
        result.update(committed=True, commit=revision)
        if REMOTE:
            result["push"] = remote_sync()
        return result

    result = idempotent("batch", {**b, "batch_principal": who}, apply)
    if b.get("context"):
        result["outside_body"] = ["context"]
    return result


def _load_one(rid):
    if isinstance(rid, str) and rid in key_map():
        k = key_map()[rid]
        q = REPO / RECS / f"{k}.md"
        name = card_name(k, parse(q.read_text(), q.name)[1]) if q.exists() else k
        raise Missing(f"{rid!r} is a former name: the card is now {name}; write to it by its key {k}")
    p = REPO / RECS / f"{rid}.md" if isinstance(rid, str) else None
    if not isinstance(rid, str) or not (KEY_RE.match(rid) or DATED_ID_RE.match(rid)) or not p.exists():
        raise Missing(f"no record {rid!r}")
    fm, body = parse(p.read_text(), p.name)
    return p, fm, body


def relate(b):
    who = principal(b)
    bound = bind(b, "relate")

    def do():
        rid, rel, target = b.get("id"), b.get("relation"), b.get("target")
        p, fm, body = _load_one(rid)
        if rel == "same_claim_as" and not b.get("remove") and not b.get("note"):
            raise Bad("same_claim_as needs a note explaining why the claims agree, including their scope")
        if rel not in RELATIONS:
            raise Bad(f"relation must be one of {RELATIONS}")
        cur = list(fm.get("relations") or [])
        existing = [i for i, (r, t, _n) in enumerate(rels(fm)) if r == rel and t == target]
        if rel in ("carries", "depends_on") and not b.get("remove") and (rel == "carries" or b.get("part")):
            # one item per part: a carry-over per part taken up, a dependence per section rested on
            same = [i for i, it in enumerate(cur) if isinstance(it, dict) and it.get(rel) == target]
            existing = [i for i in same if cur[i].get("part") == b.get("part")]
            bare = [i for i in same if not cur[i].get("part")]
            if rel == "depends_on" and not existing and bare:
                cur[bare[0]] = dict(cur[bare[0]], part=b["part"])     # name the section a whole dependence rested on
                fm["relations"] = cur
                p.write_text(render(fm, body))
                return dict(commit([p], "relate", rid, title_of(body), f"depends_on {target}: rests on part "
                                   f"{b['part']!r}", who, bound=bound), id=rid, narrowed_to_part=b["part"])
            if rel == "carries" and existing:
                # a carry-over of this part already exists: repeating it updates where it now lives, how it is
                # preserved, its bridge, or finishes it (complete=true); nothing else about it changes
                old = cur[existing[0]]
                upd = {k: b[k] for k in ("into", "preserves", "bridge") if b.get(k) is not None
                       and b[k] != old.get(k)}
                if b.get("complete") is True and not old.get("complete"):
                    upd["complete"] = True
                if upd:
                    if "preserves" in upd and upd["preserves"] not in ("as_stated", "reformulated"):
                        raise Bad('preserves is "as_stated" or "reformulated"')
                    cur[existing[0]] = dict(old, **upd)
                    fm["relations"] = cur
                    p.write_text(render(fm, body))
                    what = ", ".join(f"{k} {v!r}" if k != "bridge" else "bridge" for k, v in upd.items())
                    return dict(commit([p], "relate", rid, title_of(body), f"carries {target}: {what}", who,
                                       bound=bound), id=rid, updated=sorted(upd))
        if b.get("remove"):
            reason = _text(b, "reason", 2000)          # removing or retyping a relation is substantive
            if not existing:
                raise Missing(f"{rid} has no {rel} → {target}")
            for i in reversed(existing):
                cur.pop(i)
            new_rel = b.get("retype_as")
            if new_rel:
                if new_rel not in RELATIONS:
                    raise Bad(f"retype_as must be one of {RELATIONS}")
                cur.append({new_rel: target, **({"note": b["note"]} if b.get("note") else {})})
            op, why = ("retype", reason) if new_rel else ("unrelate", reason)
        else:
            if existing:
                return {"id": rid, "committed": False, "note": "relation already present"}
            item = {rel: target}
            note = _text(b, "note", 2000 if rel == "carries" else 500, False)
            if note:
                item["note"] = note
            for k in ("part", "into", "preserves", "bridge", "bridge_check", "complete", "because"):
                if b.get(k) is not None:
                    item[k] = b[k]
            cur.append(item)
            op, why = "relate", b.get("reason")
        before = revision_of(_load_one(rid)[1], body)
        fm["relations"] = cur
        withdrawn = withdraw_if_revised(fm, body, before, f"{op} {rel} → {target}")
        if withdrawn:
            why = ((why or "") + f"\n\n{withdrawn[0].upper()}{withdrawn[1:]}").strip()
        p.write_text(render(fm, body))
        out = {"id": rid, **commit([p], op, rid, f"{rel} → {target}", why, who, bound=bound)}
        if withdrawn:
            out["acceptance_withdrawn"] = withdrawn
        return out
    return idempotent("relate", b, do)


def maintain(b):
    """Editorial maintenance: concepts, checked_against (add), indexed citations, migrated → false (review).
    Never the claim, kind, grade, version, lean or bridge."""
    who = principal(b)
    bound = bind(b, "maintain")

    def do():
        rid = b.get("id")
        p, fm, body = _load_one(rid)
        reason = _text(b, "reason", 2000)
        ch = b.get("set") or {}
        if not isinstance(ch, dict):
            raise Bad("set must be an object")
        bad = set(ch) - {"concepts"}
        if b.get("delete") is not None:
            return _delete(rid, p, b, who, bound)
        if bad:
            raise Bad(f"{sorted(bad)} cannot be maintained: cards carry no provenance (author, origin, books: Git "
                      "keeps who wrote what); anything that changes the substance of a claim is a revision or a new "
                      "record; state changes go through settle; relations through relate")
        for k, v in ch.items():
            fm[k] = [unicodedata.normalize("NFC", x.lower()) for x in v] if k == "concepts" and isinstance(v, list) else v
        for v in b.get("add_checked_against") or []:
            if not isinstance(v, str) or not VERSION_RE.match(v):
                raise Bad("add_checked_against: versions only")
            if v == fm.get("version"):
                raise Bad("a record is trivially current in its own version")
            fm["checked_against"] = sorted(set(fm.get("checked_against") or []) | {v})
        incoming = b.get("index_citations")
        if incoming is not None:
            if not isinstance(incoming, list) or not 1 <= len(incoming) <= 50:
                raise Bad("index_citations requires 1-50 compiled citations")
            indexed = list(fm.get("indexed_lean") or [])
            for item in incoming:
                check_indexed_citation(item, body)
                if not any(all(old.get(k) == item[k] for k in ("decl", "source", "path", "build"))
                           for old in (fm.get("lean") or []) + indexed):
                    indexed.append(item)
            fm["indexed_lean"] = indexed
        if b.get("mark_reviewed"):
            if b.get("owner") is not True:
                raise Bad("mark_reviewed is the Owner's review: only the Owner's own connection (issued with "
                          "--owner) may clear `migrated`")
            if not fm.get("migrated"):
                raise Bad("record is not marked migrated")
            fm["migrated"] = False
        p.write_text(render(fm, body))
        return {"id": rid, **commit([p], "maintain", rid, title_of(body), reason, who, bound=bound)}
    return idempotent("maintain", b, do)


# ----------------------------------------------------------------------------------------------- rekey (CE-09)
# One commit through the service renames every card with a dated id to a key: the card's file, its id, every exact
# reference to it (relations, settled_by, exact references in its text and other cards' texts, its reviews' folder)
# and the key map, research/keys/former-ids.json, which keeps each former id traceable outside card content. A
# revision digest reads references in their former form (revision_of), so no review goes stale, no conclusion is
# withdrawn and nothing becomes exposed; Git history follows each card through the map. Dry run first (the default):
# it writes nothing and returns the plan, its checks and the head it read; apply names that head.

def _rx_count(rx, text):
    return len(rx.findall(text)) if rx and isinstance(text, str) else 0


def rekey_record(fm, body, km):
    """(frontmatter, body, counts) of a card with former ids replaced by keys under the key map km. Field-aware:
    exact values where a field holds an id, whole references outside URLs where it holds text. Genuine dates, Lean
    citations, sources, digests and other objects' identifiers are untouched."""
    _KEYS_OVERRIDE.append(km)
    try:
        rx = _rx("fwd")
        n = {"id": 0, "relations": 0, "settled_by": 0, "text_references": 0, "references_in_urls_kept": 0}

        def text(t):
            if not isinstance(t, str) or not rx:
                return t
            new = rekey_text(t)
            if new != t:
                n["text_references"] += _rx_count(rx, t) - _rx_count(rx, new)
            n["references_in_urls_kept"] += _rx_count(rx, new)
            return new
        nfm = copy.deepcopy(fm)
        if nfm.get("id") in km:
            nfm["id"] = km[nfm["id"]]; n["id"] = 1
        items = []
        for it in nfm.get("relations") or []:
            if isinstance(it, dict):
                it = dict(it)
                for k in list(it):
                    if k not in REL_META and isinstance(it[k], str) and it[k] in km:
                        it[k] = km[it[k]]; n["relations"] += 1
                if "note" in it:
                    it["note"] = text(it["note"])
            items.append(it)
        if "relations" in nfm:
            nfm["relations"] = items
        if isinstance(nfm.get("settled_by"), str) and nfm["settled_by"] in km:
            nfm["settled_by"] = km[nfm["settled_by"]]; n["settled_by"] = 1

        def walk(x, k=None):
            if isinstance(x, dict):
                return {kk: walk(v, kk) for kk, v in x.items()}
            if isinstance(x, list):
                return [walk(v, k) for v in x]
            if isinstance(x, str):
                return km[x] if x in km else text(x) if k in ("why", "scope", "reason", "context") else x
            return x
        for k in ("resolution", "revisions"):
            if k in nfm:
                nfm[k] = walk(nfm[k])
        if isinstance(nfm.get("bridge"), str):
            nfm["bridge"] = text(nfm["bridge"])
        return nfm, text(body), n
    finally:
        _KEYS_OVERRIDE.pop()


DATED_REF_RE = re.compile(r"(?<![\w-])\d{4}-\d{2}-\d{2}-[a-z0-9]+(?:-[a-z0-9]+)*(?![\w-])")


def _graph(recs, f=lambda x: x):
    return sorted({(f(rid), r, f(t)) for rid, rec in recs.items() for r, t, _n in rels(rec["fm"])}, key=str)


def _rekey_state(recs, f=lambda x: x):
    """What the rekey must leave unchanged, in current names: each card's revision, state, settled_by, reviews that
    count at its revision, exposure and retirement."""
    out = {}
    for rid, r in recs.items():
        fm = r["fm"]
        rev = revision_of(fm, r["body"])
        out[f(rid)] = {"revision": rev, "state": fm.get("state"), "settled_by": f(fm.get("settled_by")),
                       "resolution_as": (fm.get("resolution") or {}).get("as") if isinstance(fm.get("resolution"), dict) else None,
                       "reviews_current": sorted(x["review_id"] for x in reviews_of(rid) if x.get("revision") == rev),
                       "reviews": len(reviews_of(rid)), "title": title_of(r["body"]),
                       "exposed": (exposure(rid, recs) or {}).get("cause") is not None if PILOT else None,
                       "retired": retired(rid, recs)}
    return out


def rekey_plan(recs=None):
    """The rekey migration's plan over the live records: the key map (existing assignments kept, new ones issued
    deterministically, so a retry or a second dry run gives the same map), every card's new text, and the checks."""
    recs = recs if recs is not None else load_all()[0]
    prior = dict(key_map())
    dated = sorted(r for r in recs if DATED_ID_RE.match(r) and not KEY_RE.match(r))
    taken = taken_ids(recs)
    km = dict(prior)
    for old in dated:
        if old not in km:
            km[old] = issue_key(f"rekey\n{old}", taken)
            taken.add(km[old])
    if len(set(km.values())) != len(km) or any(k in recs and k not in km.values() for k in km.values()):
        raise Bad("the key map is not one-to-one; nothing was written")
    new, counts, exceptions = {}, {"cards": len(recs), "renamed": len(dated), "cards_rewritten": 0}, []
    unresolved, deleted_refs = {}, {}
    dels = deleted()
    for rid, r in recs.items():
        nfm, nbody, n = rekey_record(r["fm"], r["body"], km)
        for k, v in n.items():
            counts[k] = counts.get(k, 0) + v
        nid = km.get(rid, rid)
        if nfm != r["fm"] or nbody != r["body"] or nid != rid:
            counts["cards_rewritten"] += 1
        new[nid] = {"fm": nfm, "body": nbody, "file": f"{RECS}/{nid}.md", "from": rid}
        _KEYS_OVERRIDE.append(km)
        try:
            if unkey_text(rekey_text(r["body"])) != unkey_text(r["body"]):
                exceptions.append(f"{rid}: its text holds a string equal to an issued key; the digest would move")
        finally:
            _KEYS_OVERRIDE.pop()
        for t in DATED_REF_RE.findall(nbody):    # dated references left in text: inside URLs, deleted, or unknown
            if t in km:
                continue
            (deleted_refs if t in dels else unresolved).setdefault(t, set()).add(nid)
    reviews = sorted(old for old in km if old in recs and (REPO / REVIEWS / old).is_dir())
    f = lambda x: km.get(x, x) if isinstance(x, str) else x  # noqa: E731
    before_graph = _graph(recs, f)
    _KEYS_OVERRIDE.append(km)
    try:
        after_graph = _graph(new)
        after_revs = {k: revision_of(v["fm"], v["body"]) for k, v in new.items()}
    finally:
        _KEYS_OVERRIDE.pop()
    rev_moved = sorted(f(rid) for rid, r in recs.items() if revision_of(r["fm"], r["body"]) != after_revs[f(rid)])
    if before_graph != after_graph:
        exceptions.append("the typed relation graph would change under the map")
    if rev_moved:
        exceptions.append(f"revision digests would move for {rev_moved[:20]}")
    sample = [{"former_id": o, "key": km[o], "name": card_name(km[o], recs[o]["body"])} for o in dated[:5]]
    return {"head": head(), "map": km, "new": new, "dated": dated, "review_folders": reviews,
            "counts": dict(counts, relations_in_graph=len(before_graph), review_folders=len(reviews)),
            "exceptions": exceptions, "sample": sample,
            "references_to_deleted_cards_kept": {k: sorted(v) for k, v in sorted(deleted_refs.items())},
            "unresolved_dated_references": {k: sorted(v) for k, v in sorted(unresolved.items())}}


def rekey(b):
    """The rekey migration (CE-09), by a commission's lead or the Owner. dry_run (the default) returns the plan:
    counts, a sample of former id → key and name, references left as they are (to deleted cards, inside URLs,
    unresolved before the migration), and any exception. Applying needs expected_head, the head the dry run read:
    if the memory moved since, run the dry run again. A second run with nothing left to rename does nothing."""
    who = principal(b)
    bound = bind(b, "rekey")
    if bound.get("role") not in ("lead", "owner"):
        raise Bad("the rekey migration is for a commission's lead or the Owner")
    plan = rekey_plan()
    public = {k: plan[k] for k in ("head", "counts", "exceptions", "sample", "references_to_deleted_cards_kept",
                                   "unresolved_dated_references")}
    public["key_map"] = {"file": KEYS_FILE, "entries": len(plan["map"]), "new_entries": len(plan["dated"])}
    if b.get("include_map"):
        public["key_map"]["map"] = {o: plan["map"][o] for o in plan["dated"]}
    if b.get("dry_run", True) is not False:
        return dict(public, dry_run=True, nothing_to_do=not plan["dated"])

    def do():
        if not plan["dated"]:
            return dict(public, dry_run=False, nothing_to_do=True, committed=False,
                        note="no card has a dated id: the migration has nothing left to do")
        if b.get("expected_head") != plan["head"]:
            raise Conflict(f"expected_head: the dry run must read the head the migration applies to "
                           f"({plan['head']}); run the dry run again and pass its head")
        if plan["exceptions"]:
            raise Bad("not applied: " + "; ".join(plan["exceptions"]))
        if head() != plan["head"]:
            raise Conflict("the memory moved since the plan was read; run the dry run again")
        if git("status", "--porcelain", "--", "research").stdout:
            raise Conflict("research checkout has pending changes; nothing was written")
        recs = load_all()[0]
        before = _rekey_state(recs, lambda x: plan["map"].get(x, x) if isinstance(x, str) else x)
        try:
            for nid, r in plan["new"].items():
                if r["from"] != nid:
                    (REPO / RECS / f"{r['from']}.md").unlink()
            for nid, r in plan["new"].items():
                (REPO / RECS / f"{nid}.md").write_text(render(r["fm"], r["body"]))
            for old in plan["review_folders"]:
                (REPO / REVIEWS / old).rename(REPO / REVIEWS / plan["map"][old])
            (REPO / KEYS_FILE).parent.mkdir(parents=True, exist_ok=True)
            prior = json.loads((REPO / KEYS_FILE).read_text()) if (REPO / KEYS_FILE).exists() else {}
            atomic(REPO / KEYS_FILE, json.dumps({
                "schema": KEYS_SCHEMA,
                "reading": "Each former (dated) card id and the key the card has had since. Cards are cited by key; "
                           "a former id stays traceable here, and Git history before each migration commit names "
                           "cards by their former ids.",
                "migrations": (prior.get("migrations") or []) + [{
                    "before": plan["head"], "at": now(), "commission": bound.get("commission"),
                    "renamed": len(plan["dated"])}],
                "keys": dict(sorted(plan["map"].items()))}, indent=1, ensure_ascii=False) + "\n")
            _KEYS.clear(); _READ.clear(); _CREATED.clear()
            after_recs = load_all()[0]
            after = _rekey_state(after_recs)
            moved = sorted(k for k in before if before[k] != after.get(k))
            if moved or set(before) != set(after):
                raise Bad("not applied: the rekey would change what it must leave alone for "
                          f"{moved[:10] or sorted(set(before) ^ set(after))[:10]}: " +
                          "; ".join(f"{k}: {before.get(k)} → {after.get(k)}" for k in moved[:3]))
            reason = (f"Card keys (CE-09): {len(plan['dated'])} cards renamed from dated ids to keys; former ids in "
                      f"{KEYS_FILE}. An address change: no claim, revision, review, settlement or exposure changed.")
            res = commit([], "rekey", "corpus", "dated ids become card keys", reason, who, bound=bound)
        except Exception:
            git("reset", "-q", "HEAD", "--", "research", check=False)     # commit() may have staged everything
            git("checkout", "-q", "HEAD", "--", "research", check=False)
            git("clean", "-q", "-fd", "--", "research", check=False)
            _KEYS.clear(); _READ.clear(); _CREATED.clear()
            raise
        return dict(public, dry_run=False, committed=res.get("committed"), commit=res.get("commit"),
                    **({"push": res["push"]} if "push" in res else {}),
                    unchanged={"cards": len(after), "revisions": "all", "reviews_current": "all",
                               "settlements": "all", "exposure": "all" if PILOT else "pilot off"})
    return idempotent("rekey", {k: v for k, v in b.items() if k != "include_map"}, do)


def _delete(rid, p, b, who, bound):
    """Remove a record from the corpus: Git keeps its text; nothing commemorates it. What depends_on it stays
    pointed at it and is exposed (warrant lost); other relations to it are dropped, and anything it settled is
    reopened, since its settlement has lost its ground."""
    if bound.get("role") not in ("lead", "archivist", "owner"):
        raise Bad("deletion is for a commission's lead or archivist")
    why = b.get("delete")
    if not isinstance(why, str) or not why.strip() or len(why) > 1000:
        raise Bad("delete: why this mathematics goes (false, redundant, unproductive, an unwarranted distinction); "
                  "1-1000 characters")
    recs = load_all()[0]
    changed, reopened, resurfaced = [p], [], []
    before = {k for k in recs if retired(k, recs)}
    for k, r in recs.items():
        if k == rid:
            continue
        fm, body, touched = r["fm"], r["body"], False
        keep = []
        for it in fm.get("relations") or []:
            if isinstance(it, dict) and any(it.get(x) == rid for x in RELATIONS) and "depends_on" not in it:
                touched = True
                continue
            keep.append(it)
        if touched:
            fm["relations"] = keep
        if fm.get("settled_by") == rid:
            fm["state"] = "open"; fm.pop("settled_by", None); fm.pop("resolution", None)
            touched = True; reopened.append(k)
        if touched:
            q = REPO / RECS / f"{k}.md"
            q.write_text(render(fm, body)); changed.append(q)
    p.unlink()
    _PENDING_DELETE[rid] = why.strip()
    after = load_all()[0]
    resurfaced = sorted(k for k in before if k in after and not retired(k, after))
    _READ.pop("deleted_key", None)
    try:
        res = commit(changed, "delete", rid, title_of(recs[rid]["body"]), why.strip() + "\n\n" +
                     (_text(b, "reason", 2000, False) or ""), who, bound=bound)
    finally:
        _PENDING_DELETE.pop(rid, None)
        _READ.pop("deleted_key", None)
    exposed = sorted(k for k, r in after.items() if any(rel == "depends_on" and t == rid for rel, t, _n in rels(r["fm"])))
    return {"id": rid, "deleted": True, "exposed": exposed, "reopened": reopened, "returned_to_current": resurfaced,
            **res}


SETTLERS = ("lead", "owner", "informal")   # commissioned specialists review; they never settle (design #79)


def settle(b):
    who = principal(b)
    bound = bind(b, "settle")
    if bound["role"] not in SETTLERS:
        raise Bad(f"{bound['participant_id']} is a specialist ({bound['role']}): specialists don't settle, withdraw or "
                  "reopen records; report to the lead, who settles under the commission")

    def do():
        rid, state = b.get("id"), b.get("state")
        p, fm, body = _load_one(rid)
        if fm.get("kind") not in STATEFUL:
            raise Bad(f"kind {fm.get('kind')} has no state")
        if state not in STATES:
            raise Bad(f"state must be one of {STATES}")
        reason = _text(b, "reason", 2000)
        extra = []
        if state == "open":
            if fm.get("state") == "open":
                raise Bad("record is already open")
            fm["state"] = "open"; fm.pop("settled_by", None); fm.pop("resolution", None)
            pb = b.get("prompted_by")
            if pb:                            # the prompting record states the connection
                pp, pfm, pbody = _load_one(pb)
                if not any(t == rid for _r, t, _n in rels(pfm)):
                    pfm["relations"] = list(pfm.get("relations") or []) + [{"relates": rid, "note": "prompted reopening"}]
                    pp.write_text(render(pfm, pbody)); extra.append(pp)
            op = "reopen"
        else:
            sb = b.get("settled_by")
            _load_one(sb)
            if sb == rid:
                raise Bad("a record cannot settle itself")
            if state == "settled":
                fm["resolution"] = resolution(rid, fm, body, b, bound, conclusion=b.get("conclusion") is True)
            else:
                fm.pop("resolution", None)
            fm["state"], fm["settled_by"] = state, sb
            op = "settle"
        p.write_text(render(fm, body))
        return {"id": rid, "state": state, **commit([p, *extra], op, rid, title_of(body), reason, who, bound=bound)}
    return idempotent("settle", b, do)


SERVICE_EMAIL = "cascade-research@users.noreply.github.com"
REVISED_BY_SERVICE = ("grade", "lean")      # beside the body: what research_revise may change (grade only downward)


def _step_changes(path, ofm, obody, nfm, nbody):
    """What one step did to a record's preserved content: [(field, message)]."""
    out = []
    for k in PRESERVED:
        if ofm.get(k) != nfm.get(k):
            out.append((k, f"{path}: preserved field {k} changed"))
    was = ofm.get("indexed_lean") or []
    if (nfm.get("indexed_lean") or [])[:len(was)] != was:
        out.append(("indexed_lean", f"{path}: existing indexed Lean citations changed or were removed"))
    if obody.strip() != nbody.strip():
        out.append(("body", f"{path}: claim body changed"))
    gone = [(r, t) for r, t, _ in rels(ofm) if (r, t) not in [(r2, t2) for r2, t2, _ in rels(nfm)]]
    out += [("relation", f"{path}: relation {r} → {t} removed or retyped") for r, t in gone]
    return out


def _authorized(field, op, ofm, nfm):
    """Whether a service operation may make this change (#263)."""
    if op == "revise":
        if field == "body":
            return True
        if field == "grade":
            o, n = ofm.get("grade"), nfm.get("grade")
            return o in GRADES and n in GRADES and GRADES.index(n) >= GRADES.index(o)
        if field == "lean":
            o = ofm.get("lean") or []
            n = nfm.get("lean") or []
            if n[:len(o)] == o:
                return True
            # Only a fresh, substantive revision with an exactly replayable correction may replace evidence.
            prev, now_revs = ofm.get("revisions") or [], nfm.get("revisions") or []
            if len(now_revs) != len(prev) + 1 or now_revs[:-1] != prev:
                return False
            entry = now_revs[-1]
            try:
                return (entry.get("kind") == "substantive" and bool(entry.get("reason"))
                        and correct_citations(o, entry.get("lean_correct")) == n)
            except (Bad, AttributeError, TypeError):
                return False
        return False
    # The provenance migration (research memory commit 540f666, CE-13) moved each card's `historical` locator,
    # member and foundation into version_source. The operation is gone, but the commit stays in history and
    # validate(since=<earlier commit>) still has to judge it.
    if op == "migrate_provenance" and field == "version_source":
        h = ofm.get("historical") or {}
        return "historical" not in nfm and ofm.get("version_source") is None and \
            nfm.get("version_source") == {k: h[k] for k in VERSION_SOURCE_KEYS if h.get(k)}
    return field == "relation"          # relate (remove/retype needs a reason there), maintain and delete drop relations


def immutability(base: str):
    """Changes to preserved content between BASE and HEAD that no service operation authorizes: hand edits. Each
    commit is judged by what made it. A commit made by this service (its identity and Cascade-Research-Op trailer)
    may revise a body, lower a grade or append Lean (research_revise), delete a record (research_maintain delete),
    and drop or retype relations (with the reason those operations require). Anything else is reported, including
    the same change made by hand. Returns (outside_rules, by_service)."""
    if not re.match(r"^[A-Za-z0-9][A-Za-z0-9._/~^-]{0,99}$", base or ""):
        raise Bad("since must be a commit or ref")
    if git("cat-file", "-e", f"{base}^{{commit}}", check=False).returncode:
        raise Bad(f"since: {base!r} is not a commit of this memory")
    outside, service = [], []
    paths = [ln.partition("\t")[2] for ln in git("diff", "--name-status", "--no-renames", base, "HEAD", "--",
                                                   RECS).stdout.splitlines()]
    for path in paths:
        if not path.endswith(".md"):
            continue
        commits = git("log", "--reverse", "--format=%H%x1f%ae%x1f%(trailers:key=Cascade-Research-Op,valueonly)",
                      f"{base}..HEAD", "--", path).stdout.split("\n")
        for line in filter(None, (c.strip() for c in commits)):
            c, email, op = (line.split("\x1f") + ["", ""])[:3]
            op = op.strip() if email == SERVICE_EMAIL else ""
            by = {"commit": c[:12], "op": op or "hand edit"}
            old = git("show", f"{c}^:{path}", check=False)
            new = git("show", f"{c}:{path}", check=False)
            if old.returncode and new.returncode:
                continue
            if old.returncode:                  # created here
                continue
            if new.returncode:
                if op == "rekey":               # an address change: the card lives on under its key, unchanged
                    moved = _rekey_faithful(c, path)
                    if moved is True:
                        service.append(dict(by, change=f"{path}: renamed to its key (address change; content "
                                                       "unchanged but for card references)"))
                    else:
                        outside.append(dict(by, change=f"{path}: rekey not faithful ({moved})"))
                    continue
                (service if op == "delete" else outside).append(dict(by, change=f"{path}: record deleted"))
                continue
            ofm, obody = parse(old.stdout, path)
            nfm, nbody = parse(new.stdout, path)
            if op == "rekey":                   # card references rewritten in a card that kept its id
                moved = _rekey_faithful(c, path, path)
                (service if moved is True else outside).append(dict(by, change=f"{path}: card references rewritten"
                                                                    if moved is True else f"{path}: rekey not faithful ({moved})"))
                continue
            for field, msg in _step_changes(path, ofm, obody, nfm, nbody):
                if op and _authorized(field, op, ofm, nfm):
                    service.append(dict(by, change=msg))
                else:
                    outside.append(dict(by, change=msg + ("" if op else " (not by the service)")))
    return outside, service


def _rekey_faithful(c, path, to=None):
    """True when the rekey commit `c` moved the card at `path` to its key with nothing changed but card references
    (its own id, its relations' targets, exact references in its text); otherwise why not."""
    keys = git("show", f"{c}:{KEYS_FILE}", check=False)
    if keys.returncode:
        return "no key map at the rekey commit"
    km = json.loads(keys.stdout).get("keys") or {}
    old = Path(path).stem
    if to is None and old not in km:
        return f"{old} is not in the key map"
    before = git("show", f"{c}^:{path}", check=False)
    after = git("show", f"{c}:{to or f'{RECS}/{km[old]}.md'}", check=False)
    if before.returncode or after.returncode:
        return "the card's text is missing on one side of the rename"
    _KEYS_OVERRIDE.append(km)
    try:
        ofm, obody = parse(before.stdout, path)
        want = render(*rekey_record(ofm, obody, km)[:2])
    finally:
        _KEYS_OVERRIDE.pop()
    return True if want == after.stdout else "its content changed beyond card references"


def validate(b):
    recs, perr = load_all()
    errs = validate_all(recs, perr)
    res = {"records": len(recs), "valid": not errs, "errors": errs}
    if b.get("since"):
        outside, service = immutability(b["since"])
        res["changed_outside_rules"] = outside
        res["changed_by_service"] = service
        res["since"] = b["since"]
    return res


# ----------------------------------------------------------------------------------------------- resolution
# Settlement keeps its reason, scope, evidence and reviews where they were given, so the different intellectual
# events (answered at a scope, superseded, refuted, concluded) stay visible without a lifecycle. Only a settlement
# the lead marks as a CONCLUSION is held to the firm rule (GUIDANCE/README.md#conclusions-and-resolution;
# design #79 §3): a stated scope, a completed draw or concluded sealed examination under the settling commission (or
# one it continues), and a review from another commission at the record's current revision. A later revision
# withdraws a conclusion (the record reopens, saying why) and marks an ordinary settlement as revised since.
REVIEWS = "research/reviews"
VERDICTS = ("stands", "narrowed", "fails")


def revision_of(fm, body):
    """The claim's revision: a digest of what a review is about (body, kind, grade, version, Lean, bridge,
    dependencies: its depends_on relations). Other relations, state, scope, tags and attribution are not part of it:
    saying what a record supports, answers or relates to doesn't change what it claims."""
    # Card references are read in their former (dated) form, so the rekey migration changes no revision: renaming
    # a card, or a card it depends on, is an address change, not a change to what the claim says (CE-09).
    deps = sorted({unkey_text(t) if isinstance(t, str) else t for r, t, _n in rels(fm) if r in REVISION_RELATIONS})
    fields = {k: fm.get(k) for k in REVISION_FIELDS}
    if isinstance(fields.get("bridge"), str):
        fields["bridge"] = unkey_text(fields["bridge"])
    return hashlib.sha256(canon({**fields, "depends_on": deps,
                                 "body": unkey_text(body.strip())}).encode()).hexdigest()[:16]


def reviews_of(rid):
    d = REPO / REVIEWS / rid
    out = []
    for f in sorted(d.glob("*.md")) if d.exists() else []:
        fm, body = parse(f.read_text(), f.name)
        out.append(dict(fm, review_id=f.stem, text=body))
    return out


def revisions_of(rid, r):
    """The record's revisions, oldest first (#263): for each, the text it had, when and why it was revised and by
    whom, and the reviews that examined that text. Earlier texts come from Git, matched by revision digest."""
    paths = record_paths(rid)
    texts = {}
    for c in git("log", "--format=%H", "--", *paths, check=False).stdout.split():
        old = next((x for x in (git("show", f"{c}:{q}", check=False) for q in paths) if not x.returncode), None)
        if old is None:
            continue
        ofm, obody = parse(old.stdout, paths[0])
        texts.setdefault(revision_of(ofm, obody), {"commit": c, "title": title_of(obody), "body": obody.strip(),
                                                    "grade": ofm.get("grade"), "lean": ofm.get("lean") or []})
    reviews = {}
    for x in reviews_of(rid):
        reviews.setdefault(x.get("revision"), []).append({k: x.get(k) for k in ("review_id", "verdict", "commission",
                                                                                 "participant_id", "filed_at")})
    fm, body = r["fm"], r["body"]
    out = []
    for e in fm.get("revisions") or []:
        rev = e.get("from_revision")
        out.append({"revision": rev, "text": texts.get(rev), "reviews": reviews.get(rev, []),
                    "then": {k: e.get(k) for k in ("at", "kind", "reason", "by", "commission", "sections")}})
    cur = revision_of(fm, body)
    out.append({"revision": cur, "current": True, "reviews": reviews.get(cur, []),
                "text": {"title": title_of(body), "body": body.strip(), "grade": fm.get("grade"),
                         "lean": fm.get("lean") or []}})
    return {"id": rid, "revisions": out,
            "note": "each revision's reviews examined that text; a review of an earlier revision does not count for "
                    "the current one"}


def chain(cid):
    """The commission and every commission it continues: one line of work, never independent of itself."""
    seen, cur = [], cid
    while cur and cur not in seen and (_cdir(cur) / "commission.yaml").exists():
        seen.append(cur)
        cur = (_cload(cur) or {}).get("continues")
    return seen or [cid]


def record_paths(rid):
    """Every path a card's file has had: its key's, then its former ids' (CE-09)."""
    return [f"{RECS}/{rid}.md"] + [f"{RECS}/{o}.md" for o in former_ids(rid)]


def creator_commission(rid):
    log = git("log", "--diff-filter=A", "--no-renames", "--format=%x1e%B", "--", *record_paths(rid), check=False).stdout
    m = [re.findall(r"^Cascade-Research-Commission: (\S+)$", c, re.M) for c in log.split("\x1e")
         if c.strip() and not REKEY_TRAILER_RE.search(c)]
    m = [x[-1] for x in m if x]
    return m[-1] if m else None


def review(b):
    """A review of a record, pinned to its current revision; never edited after filing."""
    who = principal(b)
    bound = bind(b, "review")
    rid = b.get("id")
    verdict = b.get("verdict")
    if verdict not in VERDICTS:
        raise Bad(f"verdict: one of {VERDICTS} (narrowed: it stands at a narrower scope, given in `scope`)")
    text = _text(b, "text", 20000)
    rscope = _text(b, "scope", 2000, required=(verdict == "narrowed"))

    def do():
        p, fm, body = _load_one(rid)
        rev = revision_of(fm, body)
        d = REPO / REVIEWS / rid
        d.mkdir(parents=True, exist_ok=True)
        n = len(list(d.glob("*.md"))) + 1
        name = f"{n:03d}-{bound['commission']}-{bound['participant_id']}"
        meta = {"record": rid, "revision": rev, "commission": bound["commission"],
                "participant_id": bound["participant_id"], "verdict": verdict, "scope": rscope, "filed_at": now(),
                "filed_by": who}
        head = yaml.safe_dump(meta, sort_keys=False, allow_unicode=True)
        atomic(d / f"{name}.md", f"---\n{head}---\n\n{text.strip()}\n")
        res = commit([d / f"{name}.md"], "review", rid, f"{verdict} by {bound['participant_id']} of "
                     f"{bound['commission']}", None, who, bound=bound)
        return {"id": rid, "review_id": name, "revision": rev, "verdict": verdict, **res}
    return idempotent("review", b, do)


CLAIM_TYPES = ("formal", "interpretive", "both")


def resolution(rid, fm, body, b, bound, conclusion=False):
    """What a settlement rests on, recorded on the record. Ordinary settlements need only the reason and the
    settling record; whatever scope, evidence and reviews exist are kept and shown. A conclusion is refused unless
    the firm rule's checkable parts hold."""
    scope = b.get("scope")
    if scope is not None and (not isinstance(scope, str) or len(scope) > 2000):
        raise Bad("scope: text up to 2000 characters")
    scope = (scope or "").strip() or None
    claim_type = b.get("claim_type")
    if conclusion:
        if not bound.get("commission"):
            raise Bad("a conclusion is commissioned research: name the commission it concludes (ordinary settlements "
                      "don't need one)")
        if claim_type not in CLAIM_TYPES:
            raise Bad(f"claim_type: what the conclusion asserts, one of {CLAIM_TYPES}: formal (a mathematical statement: "
                      "proof plus independent review), interpretive (an account of the phenomena Cascade describes: "
                      "independent draws plus independent review), or both")
    line = chain(bound["commission"]) if bound.get("commission") else []
    given = [e for e in (b.get("_evidence") or []) if isinstance(e, dict)]
    ev = [e for e in given if e.get("commission") in line and e.get("kind") in ("closed-draw", "sealed-examination")
          and not e.get("rejected") and (not str(e.get("commission")).startswith("RR-")
              or current_id(e.get("claim_record")) in {rid, b.get("settled_by")} - {None})]
    rev = revision_of(fm, body)
    origin = creator_commission(rid)
    own = set(line) | ({origin} if origin else set())
    at_rev = [r for r in reviews_of(rid) if r.get("revision") == rev]
    independent = [r for r in at_rev if r.get("commission") not in own]
    fails = [r["review_id"] for r in independent if r.get("verdict") == "fails"]
    good = [r for r in independent if r.get("verdict") in ("stands", "narrowed")]
    if conclusion:
        missing = []
        if not scope:
            missing.append("scope: state the scope of the conclusion")
        if claim_type in ("formal", "both") and not (fm.get("grade") == "formal" and fm.get("lean")):
            missing.append("formal: the record must be graded formal with its Lean declarations (Lean establishing "
                           "the claim as stated); a proof of something narrower is a different record")
        if claim_type in ("interpretive", "both") and not ev:
            missing.append(f"evidence: at least one completed bank draw or concluded sealed examination under "
                           f"{bound['commission']}" + (f" (or {', '.join(line[1:])}, which it continues)" if line[1:] else "")
                           + "; name its request id in `evidence`" +
                           (f"; given but not qualifying: {[e.get('request_id') for e in given]}" if given else ""))
        if fails:
            missing.append(f"reviews: {fails} found that it fails at this revision")
        if PILOT and (ex := exposure(rid, load_read())):
            missing.append("current grounds: it is exposed (" + ex["cause"] + "); re-establish it first")
        if not good:
            stale = len(reviews_of(rid)) - len(at_rev)
            missing.append("review: at least one review (research_review, verdict stands or narrowed) from a "
                           f"commission other than {sorted(own)}, made at the current revision {rev}"
                           + (f"; {stale} earlier review(s) were of an earlier revision" if stale else ""))
        if missing:
            raise Bad("not concluded: a conclusion needs " + "; ".join(missing) + ". To record that the question "
                      "is answered, superseded or refuted without claiming a conclusion, settle without "
                      "conclusion=true")
    out = {"as": "conclusion" if conclusion else "settled", "revision": rev, "commission": bound["commission"],
           "participant_id": bound["participant_id"], "at": now(),
           **({"claim_type": claim_type} if conclusion else {}),
           **({"via": "informal", "context": bound.get("context")} if not bound.get("commission") else {}),
           # independently examined: an independent review that stands, and the evidence the claim calls for
           "examined": bool(good) and not fails and (bool(ev) or (claim_type == "formal" or not conclusion)
                                                     and fm.get("grade") == "formal" and bool(fm.get("lean")))}
    if scope:
        out["scope"] = scope
    if ev:
        out["evidence"] = [{k: e.get(k) for k in ("request_id", "kind", "commission")} for e in ev]
    if given and len(ev) < len(given):
        out["evidence_not_counted"] = [e.get("request_id") for e in given if e not in ev]
    if good:
        out["reviews"] = [r["review_id"] for r in good]
    if fails:
        out["reviews_failing"] = fails
    return out


def withdraw_if_revised(fm, body, before, what):
    """A revision after settlement: a conclusion is withdrawn (the record reopens, saying why); an ordinary
    settlement stays settled and is marked as revised since, so its reviews are seen to be of an earlier revision."""
    if fm.get("state") != "settled" or revision_of(fm, body) == before:
        return None
    res = fm.get("resolution") if isinstance(fm.get("resolution"), dict) else {}
    why = f"revised after settlement ({what}); its reviews were of revision {before}"
    if res.get("as") == "conclusion":
        fm["state"] = "open"
        fm.pop("settled_by", None)
        fm["resolution"] = {"withdrawn": True, "at": now(), "why": why, "was": "conclusion"}
        return "conclusion withdrawn: " + why
    fm["resolution"] = dict(res, revised_since={"at": now(), "why": why})
    return None


# ----------------------------------------------------------------------------------------------- commissions
# A commission's thread in the lab: research/commissions/<ID>/ holds commission.yaml (identity, phase, state,
# participants), COMMISSION.md (the text), HANDOFF.md (the lead's handoff, updated in place; git keeps every version;
# not for Phase A and B), returns/<NNN>-<participant>-<request id>.md (filed reports, never edited after filing) and
# reads.yaml (who read which return, which later commission took it up).
#
# Phase A and B mathematical commissions keep their mathematics in the current cards (Owner, 9 Dec 2026). Their lead
# writes no handoff and files no report of its own: a predecessor's narrative steered successors toward its reading
# before they had met the question. Specialists still file returns (the lead's evidence, held if the lead stopped).
# Lead handoffs and lead returns filed before this stay in Git history; commission_status no longer presents them.
COMS = "commissions" if CROOT else "research/commissions"
# A001, B001 (from 8 Dec 2026): a phase (A or B) and a three-digit index; no Book. Historical identifiers keep
# working: B3-A14 (also written B3-A-14: a Book, its phase and an index), CE-01 (engineering; no phase skill), RR-13.
CID_RE = re.compile(r"^(?:B(\d{1,2})-([AB])-?(\d{2,3})|(CE|CT|RR)-?(\d{2,3})|([ABC])(\d{3}))$")
ROLE_RE = re.compile(r"^[a-z][a-z-]{1,30}$")
RESERVED_ROLES = {"lead", "owner", "informal"}      # roles with authority of their own: never issued as a specialist
PART_RE = re.compile(r"^(?:lead|[a-z][a-z-]{1,30}-\d{1,3})$")
# C001 (from 15 Dec 2026, CE-23): Phase C consolidation, one bounded reconstruction of a subject. CT-01 is a trial of
# Phase C (engineering tests of the C route), numbered apart so trials never take a live C number.
PHASE_SKILL = {"A": "phase-a-investigator", "B": "phase-b-synthesizer", "C": "phase-c-consolidator", "E": None}
COM_STATES = ("open", "stopped", "closed")
CARDS_ONLY_PHASES = ("A", "B", "C")    # mathematical commissions: no lead handoff, no lead return
CARDS_NOTE = ("Phase A and B keep their mathematics in the current cards. Start from the question in the brief: "
              "research_on for its concepts; research_search(origin_commission=<id>) finds the current cards first "
              "written under a commission. Specialist returns are listed for the lead to examine and use.")
NO_LEAD_NARRATIVE = ("Phase A and B commissions keep no lead handoff or lead report: put findings, arguments, "
                     "qualifications, objections and open questions in the relevant cards (research_record, "
                     "research_revise, research_relate). At the end the lead may list, in its final message, the "
                     "cards it created, compressed, revised or touched. A question or opening worth keeping that the "
                     "lead can no longer put in a card goes to the archivist as an openings return "
                     "(report_request_id openings-…); nothing else is filed.")
# A lead's openings return (Phase A and B): questions, extensions, conjectures and limitations the lead could not
# itself put into cards, addressed to the archivist. commission_status lists it for its own commission (its lead and its
# archivist), marked for preservation, and never in a successor's view of its predecessor; PRESERVE turns it into cards,
# and it counts as outstanding until a pass covers it. (Listed by default: archivists dispatched from sessions that
# started before 9 Dec could not see a new parameter, and every PRESERVE pass of openings missed them.) It is not a report: the harm of a handoff was that successors read it.
OPENINGS_PREFIX = "openings-"
# Returns filed from this time on count as outstanding preservation even in a commission that never stopped; earlier
# ones are history, for the recovery program rather than for every successor's startup note.
UNCOVERED_SINCE = "2026-12-09T23:00:00Z"


def cards_only(c):
    """A Phase A or B mathematical commission (A001, B001, historical B3-A14): its record is the cards."""
    return (c or {}).get("phase") in CARDS_ONLY_PHASES


def _lead_return(part):
    return part == "lead"


def _openings(part, rq):
    """A lead's openings return: for the archivist, never presented to successors."""
    return _lead_return(part) and str(rq or "").startswith(OPENINGS_PREFIX)


def _cid(b, k="commission"):
    v = b.get(k)
    m = CID_RE.match(v or "") if isinstance(v, str) else None
    if not m:
        raise Bad(f"{k}: a commission number A{{index}}, B{{index}} or C{{index}} (phase and three digits, e.g. B001), a "
                  f"historical one such as B3-A14, an engineering commission CE-{{index}}, a Phase C trial CT-{{index}} "
                  f"or recovery RR-{{index}} (got {v!r:.60})")
    if m.group(6):
        return f"{m.group(6)}{m.group(7)}", m                           # A001, B001
    if m.group(4):
        return f"{m.group(4)}-{m.group(5)}", m                          # one canonical form: CE-01
    return f"B{m.group(1)}-{m.group(2)}{m.group(3)}", m      # one canonical form: B3-A14


def _cdir(cid):
    return CREPO / COMS / cid


PAUSE = (CROOT or ROOT) / "commissions-paused"      # cutover and reversal: commission mutations wait, reads and card writes go on


def _paused():
    """A cutover or reversal holds the commission store still: a mutation is refused (retry the same request id once it
    is lifted; a refused request commits nothing). Reads, bindings and card writes are not affected."""
    if PAUSE.exists():
        raise Bad("commission writes are paused for a moment while the Commissions store is moved or restored "
                  f"({PAUSE.read_text().strip()[:200] or 'maintenance'}); retry the same request id shortly")


def _cload(cid):
    f = _cdir(cid) / "commission.yaml"
    if not f.exists():
        raise Missing(f"commission {cid} is not open in the lab (commission_open first)")
    return yaml.safe_load(f.read_text())


def _csave(c):
    d = _cdir(c["id"]); d.mkdir(parents=True, exist_ok=True)
    atomic(d / "commission.yaml", yaml.safe_dump(c, sort_keys=False, allow_unicode=True))


def _ccommit(cid, op, title, who):
    cgit("add", "-A", COMS)
    if cgit("diff", "--cached", "--quiet", check=False).returncode == 0:
        return {"committed": False}
    cgit("-c", f"user.name={who} via CascadeResearch", "-c", "user.email=cascade-research@users.noreply.github.com",
         "commit", "-q", "-m", f"commission {op}: {cid} — {title}"[:200] +
         f"\n\nCascade-Research-Op: commission_{op}\nCascade-Research-Commission: {cid}\nCascade-Research-Principal: {who}")
    out = {"committed": True, "commit": cgit("rev-parse", "HEAD").stdout.strip()}
    if CROOT:
        if CREMOTE:
            p = cgit("push", "-q", "origin", "HEAD:refs/heads/main", check=False)
            out["push"] = {"remote": "commissions", "pushed": p.returncode == 0,
                           **({} if p.returncode == 0 else {"why": (p.stderr or "").strip()[-300:]})}
    elif REMOTE:
        out["push"] = remote_sync()
    return out


def _writable(c, op):
    if c["state"] == "closed":
        raise Bad(f"commission {c['id']} is closed; nothing more can be written to it")
    if c["state"] == "stopped" and op not in ("handoff", "return", "participant:archivist"):
        what = ("specialists' returns, the lead's openings return" if cards_only(c) else "the handoff, filed returns")
        raise Bad(f"commission {c['id']} is stopped ({c.get('stopped_reason', '')[:200]}): only {what} "
                  "and an archivist for preservation may be written; start the continuing commission "
                  "for anything else")


def _participant(c, b, k="participant_id"):
    v = b.get(k)
    if not isinstance(v, str) or not PART_RE.match(v):
        raise Bad(f"{k}: an issued participant id such as lead or critic-2 (got {v!r:.60}); a lead issues one with "
                  "participant_issue")
    if v not in {p["id"] for p in c["participants"]}:
        raise Bad(f"{k}: {v} was not issued in commission {c['id']}; issued: "
                  + ", ".join(p["id"] for p in c["participants"]))
    if c["id"].startswith("RR-"):
        assigned = next(p["principal"] for p in c["participants"] if p["id"] == v)
        if assigned != principal(b):
            raise Bad("recovery participant belongs to a different authenticated principal")
    return v


LEAD_AFTER_STOP = ("handoff", "return")      # what a stopped commission still accepts from its lead


# Writes that preserve ideas work without a commission (the Owner, 4 Dec): a conversation that produces something
# worth remembering shouldn't need a commission, a participant or a handoff. They are stamped with the authenticated
# connection, the time and an optional one-line context instead. Writes whose integrity depends on independence
# (bank evidence, reviews, conclusions, library reviews and assessments, publishing) still need a commission.
INFORMAL_OPS = {"create", "relate", "maintain", "settle",
                "workspace_create", "file_write", "file_edit", "workspace_sync", "workspace_retire",
                "bank_open", "bank_find", "bank_note", "bank_add", "bank_flag", "bank_casebook", "bank_survey",
                "library_register:source", "library_register:card", "library_register:question"}


def bind(b, op):
    """Commissioned writes name an open commission and a participant issued in it (design #79, step 3). A stopped
    commission refuses its lead's calls, except the handoff and returns; specialists already running finish their
    work and file. A closed commission refuses everything. The Owner's own connection may write as participant
    `owner` under any open commission.
    Without a commission, an op in INFORMAL_OPS is an informal write: binding role `informal`, provenance from the
    connection. Returns the binding: commission (None if informal), participant, role and the commission's state."""
    if b.get("commission") in (None, ""):
        if op in INFORMAL_OPS:
            if b.get("participant_id") not in (None, ""):
                raise Bad("participant_id belongs to a commission: give the commission too, or leave both out for "
                          "informal work")
            ctx = b.get("context")
            if ctx is not None and (not isinstance(ctx, str) or len(ctx) > 200):
                raise Bad("context: one line, up to 200 characters (e.g. 'conversation with Will about state')")
            return {"commission": None, "participant_id": None, "role": "informal", "state": None,
                    "context": (ctx or "").strip() or None}
        raise Bad("commission: required for this write (the commission number, e.g. B001, from the launch prompt "
                  "or the lead): bank evidence, reviews, conclusions and publishing belong to a commission. Recording "
                  "ideas, sources and exploratory work doesn't need one")
    cid, _ = _cid(b)
    c = _cload(cid)
    if b.get("participant_id") in (None, ""):
        raise Bad("participant_id: required on every call that writes: lead, or the id the lead issued you with "
                  "participant_issue (e.g. critic-2)")
    if b.get("participant_id") == "owner":
        if b.get("owner") is not True:          # the gateway asserts it from the connection (design #79 §1)
            raise Bad("participant_id owner: only the Owner's own connection (issued with --owner) writes as owner")
        part, role = "owner", "owner"
    else:
        part = _participant(c, b)
        participant = next(p for p in c["participants"] if p["id"] == part)
        role = participant["role"]
    if c["state"] == "closed":
        raise Bad(f"commission {cid} is closed; nothing more can be written under it")
    if op == "handoff" and cards_only(c):
        raise Bad(f"commission {cid} is Phase {c['phase']}: no handoff. " + NO_LEAD_NARRATIVE)
    if c["state"] == "stopped" and part == "lead" and op not in LEAD_AFTER_STOP:
        may = ("file the returns of specialists already running, and its own openings return (openings-…)"
               if cards_only(c)
               else "post the handoff and file returns")
        raise Bad(f"commission {cid} is stopped ({c.get('stopped_reason', '')[:200]}): its lead may only {may}; "
                  "running specialists finish and file theirs; anything new belongs to the continuing commission")
    # `line`: this commission and every commission it continues (the bank scopes draw exclusions to it)
    return {"commission": cid, "participant_id": part, "role": role, "state": c["state"], "line": chain(cid)}


def commission_check(b):
    """The gateway's check before a bank, library or workspace write (no write here)."""
    op = b.get("op")
    if not isinstance(op, str) or not re.match(r"^[a-z_]{2,40}(?::[a-z_]{2,20})?$", op):
        raise Bad("op: the operation being checked")
    return bind(b, op)


def commission_open(b):
    who = principal(b)
    cid, m = _cid(b, "commission")
    text = _text(b, "text", 60000)
    title = _text(b, "title", 200, required=False) or title_of(text) or cid
    cont = b.get("continues")
    if cont is not None:
        cont, _ = _cid(b, "continues")
        _cload(cont)

    phase_c = bool(re.fullmatch(r"C\d{3}|CT-\d{2,3}", cid))
    if phase_c and not EDITION:
        raise Bad(f"commission {cid} is Phase C: it opens only in a working edition (commission_open with "
                  "store=\"edition:<name>\"), never in production")
    if EDITION and not phase_c:
        raise Bad(f"this is working edition {EDITION}: only Phase C commissions (C001, CT-01) open here")

    def run():
        _paused()
        if (_cdir(cid) / "commission.yaml").exists():
            raise Conflict(f"commission {cid} is already open in the lab")
        book, phase = ((None, m.group(6)) if m.group(6) else
                       (None, {"CE": "E", "CT": "C", "RR": None}[m.group(4)]) if m.group(4) else (int(m.group(1)), m.group(2)))
        c = {"id": cid, "book": book, "phase": phase, "phase_skill": PHASE_SKILL.get(phase), "title": title,
             "state": "open", "continues": cont, "opened_by": who, "opened_at": now(),
             "participants": [{"id": "lead", "role": "lead", "issued_at": now(), "issued_by": who}]}
        if CROOT:
            c["card_head"] = head()       # the card store as it stood when this commission opened (reuse pins)
        c["revision"] = _revision_stamp()
        if cid.startswith("CT-"):
            c["kind"] = "trial"
        if EDITION:
            c["edition"] = EDITION
        if cid.startswith("RR-"):
            c["kind"] = "retrospective-recovery"
            c["participants"][0]["principal"] = who
        _csave(c)
        atomic(_cdir(cid) / "COMMISSION.md", text.rstrip() + "\n")
        return {"commission": cid, "phase": phase, "phase_skill": PHASE_SKILL.get(phase), "continues": cont,
                **_ccommit(cid, "open", title, who)}
    return idempotent("commission_open", b, run)


def participant_issue(b):
    who = principal(b)
    cid, _ = _cid(b)
    role = b.get("role")
    if not isinstance(role, str) or not ROLE_RE.match(role) or role in RESERVED_ROLES:
        raise Bad("role: the specialist's type in lowercase, e.g. critic, formalizer, banker, librarian, archivist "
                  f"({', '.join(sorted(RESERVED_ROLES))} are not specialist roles and are never issued)")
    issuer = b.get("issuer_participant")
    if issuer is not None and not (issuer == "lead" or (issuer == "owner" and b.get("owner") is True)):
        raise Bad(f"issuer_participant: only the lead (or the Owner) issues participants; {str(issuer)[:40]!r} cannot")

    def run():
        _paused()
        c = _cload(cid); _writable(c, "participant:archivist" if role == "archivist" else "participant")
        if role == "archivist" and c["state"] == "stopped":
            _preservation_gate(cid, c)
        recovery = cid.startswith("RR-")
        if recovery and who != c["opened_by"] and not b.get("owner"):
            raise Bad("only the recovery lead or owner issues its participants")
        assigned = _text(b, "assigned_principal", 120, False) or who
        asked = b.get("requested_by")      # the specialist that saw the need: attribution only, it confers nothing
        if asked is not None and (not isinstance(asked, str) or asked not in {p["id"] for p in c["participants"]}):
            raise Bad(f"requested_by: {str(asked)[:40]!r} was not issued in commission {cid}")
        n = 1 + sum(1 for p in c["participants"] if p["role"] == role)
        pid = f"{role}-{n}"
        c["participants"].append({"id": pid, "role": role, "issued_at": now(), "issued_by": who,
                                  **({"issuer_participant": issuer} if issuer else {}),
                                  **({"requested_by": asked} if asked else {}),
                                  **({"principal": assigned} if recovery else {}),
                                  "purpose": (b.get("purpose") or "")[:300]})
        _csave(c)
        return {"commission": cid, "participant_id": pid, **_ccommit(cid, "participant", pid, who)}
    return idempotent("participant_issue", b, run)


PRESERVE_LEASE_SECS = int(os.environ.get("CASCADE_PRESERVE_LEASE_SECS", "3600"))


def _preservation_gate(cid, c):
    """After a stop, successive PRESERVE passes are allowed, one at a time (Owner, CE-23 #423.2). A pass is active
    from its archivist's issue until that archivist files a preserve-… return (complete or interrupted); one that
    files nothing within PRESERVE_LEASE_SECS counts as interrupted (a session lost mid-pass), and the next pass
    recovers it. A new pass is issued only when something is outstanding, so passes never duplicate each other."""
    since = str(c.get("stopped_at") or "")
    filed = set()
    for f in _returns(cid):
        mm = re.match(r"^\d{3}-(archivist-\d{1,3})-(preserve-.+)$", f.stem)
        if mm:
            filed.add(mm.group(1))
    t_now = dt.datetime.now(dt.timezone.utc)
    for p in c["participants"]:
        if p.get("role") != "archivist" or str(p.get("issued_at") or "") < since or p["id"] in filed:
            continue
        try:
            age = (t_now - dt.datetime.fromisoformat(str(p["issued_at"]).replace("Z", "+00:00"))).total_seconds()
        except ValueError:
            age = PRESERVE_LEASE_SECS
        if age < PRESERVE_LEASE_SECS:
            raise Conflict(f"{p['id']}'s preservation pass is active (issued {p['issued_at']}): one pass at a time. "
                           f"Wait for its return; if its session was lost, a new pass may be issued "
                           f"{int((PRESERVE_LEASE_SECS - age) // 60) + 1} min from now.")
    st = preservation_state(cid)
    if not st["outstanding"]:
        raise Conflict(f"nothing is outstanding for {cid}: the last pass covers its returns and writes "
                       f"(covered through {st.get('covered_through')}); a new pass would duplicate it")


def handoff_post(b):
    who = principal(b)
    cid, _ = _cid(b)
    text = _text(b, "text", 100000)

    def run():
        _paused()
        c = _cload(cid)
        if cards_only(c):
            raise Bad(f"commission {cid} is Phase {c['phase']}: no handoff. " + NO_LEAD_NARRATIVE)
        _writable(c, "handoff"); part = _participant(c, b)
        hdr = f"<!-- handoff for {cid}, posted {now()} by {part} ({who}); earlier versions: git history -->\n"
        atomic(_cdir(cid) / "HANDOFF.md", hdr + text.rstrip() + "\n")
        return {"commission": cid, **_ccommit(cid, "handoff", f"handoff by {part}", who)}
    return idempotent("handoff_post", b, run)


def _returns(cid):
    d = _cdir(cid) / "returns"
    return sorted(d.glob("*.md")) if d.exists() else []


def _reads(cid):
    f = _cdir(cid) / "reads.yaml"
    return yaml.safe_load(f.read_text()) or {} if f.exists() else {}


def return_file(b):
    who = principal(b)
    cid, _ = _cid(b)
    text = _text(b, "text", 200000)
    rq = b.get("report_request_id")
    if not isinstance(rq, str) or not REQ_RE.match(rq):
        raise Bad("report_request_id: the request id of the work being reported, 6-64 characters of [A-Za-z0-9._-], "
                  "starting with a letter")

    def run():
        _paused()
        c = _cload(cid); _writable(c, "return"); part = _participant(c, b)
        if cards_only(c) and _lead_return(part) and not _openings(part, rq):
            raise Bad(f"commission {cid} is Phase {c['phase']}: return_file is for specialists' reports, filed "
                      "under their issued ids, and for the lead's openings for the archivist (report_request_id "
                      f"{OPENINGS_PREFIX}…), not a report from the lead. " + NO_LEAD_NARRATIVE)
        for f in _returns(cid):
            if f.name.split("-", 1)[1] == f"{part}-{rq}.md":
                raise Conflict(f"a return for {part} / {rq} was already filed as {f.stem}; returns are never edited")
        n = len(_returns(cid)) + 1
        rid = f"{n:03d}-{part}-{rq}"
        fm = {"commission": cid, "return_id": rid, "participant_id": part, "report_request_id": rq,
              "filed_at": now(), "filed_by": who, "compacted": bool(b.get("compacted")),
              **({"card_head": _card_head()} if CROOT else {}), "revision": _revision_stamp()}
        (_cdir(cid) / "returns").mkdir(parents=True, exist_ok=True)
        head = yaml.safe_dump(fm, sort_keys=False, allow_unicode=True)   # not render(): that keeps record fields only
        atomic(_cdir(cid) / "returns" / f"{rid}.md", f"---\n{head}---\n\n{text.strip()}\n")
        out = {"commission": cid, "return_id": rid, **_ccommit(cid, "return", rid, who)}
        lines = reuse_lines_report(cid, text)       # additive: what the reuse lines in this return say (never refuses)
        return dict(out, reuse_lines=lines) if lines else out
    return idempotent("return_file", b, run)


def return_mark(b):
    """Mark returns read by a participant of this or a later commission, or taken up by a later commission."""
    who = principal(b)
    cid, _ = _cid(b)
    ids = b.get("return_ids")
    if not isinstance(ids, list) or not ids or not all(isinstance(x, str) for x in ids):
        raise Bad("return_ids: a list of return ids from commission_status")
    by, _ = _cid(b, "by_commission")
    taken = bool(b.get("taken_up"))
    bind({**b, "commission": by, "participant_id": b.get("participant_id") or "lead"}, "read")

    def run():
        _paused()
        c = _cload(cid); later = _cload(by)
        if by.startswith("RR-") and who != later["opened_by"] and not b.get("owner"):
            raise Bad("only the recovery lead or owner marks the uptake of returns")
        if taken and by == cid:
            raise Bad("by_commission: a return is taken up by a LATER commission, not its own")
        known = {f.stem for f in _returns(cid)}
        bad = [x for x in ids if x not in known]
        if bad:
            raise Missing(f"return_ids: not filed in {cid}: {bad[:5]}")
        r = _reads(cid)
        for x in ids:
            e = r.setdefault(x, {"read_by": [], "taken_up_by": None})
            if by not in e["read_by"]:
                e["read_by"].append(by)
            if taken:
                if e["taken_up_by"] and e["taken_up_by"] != by:
                    raise Conflict(f"{x} was already taken up by {e['taken_up_by']}")
                e["taken_up_by"] = by
        atomic(_cdir(cid) / "reads.yaml", yaml.safe_dump(r, sort_keys=True))
        return {"commission": cid, "marked": ids, "by_commission": by, "taken_up": taken,
                **_ccommit(cid, "read", f"{len(ids)} returns by {by}", who)}
    return idempotent("return_mark", b, run)


COVERS_RE = re.compile(r"^COVERS:\s*returns\s+(?P<returns>.*?);\s*handoff\s+(?P<handoff>\S+?);\s*research log through\s+(?P<log>[0-9a-f]{7,40}|none)\s*$", re.M)


def _handoff_ids(cid):
    """Identifiers a COVERS marker may use for the commission's current handoff, or None when it has none. The commit
    that last changed HANDOFF.md in this repository; and, in a separate store, every earlier card-repository commit
    whose HANDOFF.md held exactly this text (imported), so a marker written before the transfer still names it."""
    hf = f"{COMS}/{cid}/HANDOFF.md"
    last = cgit("log", "-1", "--format=%H", "--", hf, check=False).stdout.strip()
    if not last:
        return None
    ids = [last]
    if CROOT:
        blob = cgit("rev-parse", f"HEAD:{hf}", check=False).stdout.strip()
        meta = CREPO / "legacy" / "commissions.json"
        if blob and meta.exists():
            ids += [v["commit"] for v in (json.loads(meta.read_text()).get(cid, {}).get("handoff_versions") or [])
                    if v.get("blob") == blob]
    return ids


RETRACTS_RE = re.compile(r"^RETRACTS:\s*(?P<ids>\d{3}-[a-z][\w.-]*(?:\s*,\s*\d{3}-[a-z][\w.-]*)*)\s*$", re.M)
SHOWN = 5          # ids a compact answer lists before "+N more"


def _few(ids):
    ids = list(ids)
    return ", ".join(ids[:SHOWN]) + (f" (+{len(ids) - SHOWN} more; ask for the full state)" if len(ids) > SHOWN else "")


def preservation_state(cid, full=False):
    """Whether an archivist PRESERVE pass has taken in this commission's evidence. A pass is complete when its
    return (participant archivist-N, request id preserve-…) ends with a COVERS line naming the returns, the handoff
    commit and the last research-log commit it read. Outstanding: returns not covered (PRESERVE returns excepted),
    a handoff changed since, or commissioned writes after the covered log commit by anyone but a preserving
    archivist; and a stopped commission never preserved. Derived; nothing is stored.
    Phase A and B: preservation is of mathematics into cards, from specialists' returns and the commission's own
    writes, and from the lead's openings returns; an earlier lead handoff or lead return is history, so neither
    counts as outstanding. A return filed since UNCOVERED_SINCE that no pass covers is outstanding whether or not the
    commission stopped: a commission that simply ended leaves its specialists' returns and openings to preserve.

    A pass that claimed too much is corrected by a later preserve-… return with a `RETRACTS: <return id>[, …]` line:
    the retracted pass no longer counts, what it covered is outstanding again, and nothing is claimed in its place
    (no pass is invented). Ordinary answers are compact: counts and the first few ids. `full=True` adds every
    outstanding return id and write, the examined boundary (every return now filed, the handoff version, the log head
    and the mathematical revision) and what could not be established; a pass that cites that boundary through
    `preservation_covers` leaves later writes outstanding."""
    c = _cload(cid)
    if c.get("phase") == "E":
        # Engineering commissions carry no preservation into mathematics (Owner, 19 Dec 2026): their returns are
        # engineering reports, kept with the commission and in the PRs and issues they name.
        return {"commission": cid, "state": c["state"], "passes": 0, "interrupted_passes": 0, "outstanding": [],
                "not_applicable": "engineering commission: no preservation of mathematics is owed"}
    narrative_free = cards_only(c)
    rets = []
    for f in _returns(cid):
        fm, body = parse(f.read_text(), f.name)
        m = re.match(r"^\d{3}-((?:lead|[a-z][a-z-]{1,30}-\d{1,3}))-(.+)$", f.stem)
        part = fm.get("participant_id") or (m.group(1) if m else None)
        rq = fm.get("report_request_id") or (m.group(2) if m else "")
        if narrative_free and _lead_return(part) and not _openings(part, rq):
            continue
        rets.append({"id": f.stem, "participant": part, "rq": str(rq), "body": body, "filed_at": fm.get("filed_at")})
    preserve = [r for r in rets if (r["participant"] or "").startswith("archivist-") and r["rq"].startswith("preserve-")]
    preservers = {r["participant"] for r in preserve}
    retracted = {x.strip() for r in preserve for m in RETRACTS_RE.finditer(r["body"]) for x in m.group("ids").split(",")}
    done = [(r, mm) for r in preserve if r["id"] not in retracted and (mm := COVERS_RE.search(r["body"]))]
    corrections = [r for r in preserve if RETRACTS_RE.search(r["body"]) and not COVERS_RE.search(r["body"])]
    handoff = None if narrative_free else _handoff_ids(cid)
    out = {"commission": cid, "state": c["state"], "passes": len(done),
           "interrupted_passes": len(preserve) - len(done) - len(corrections)
           - sum(1 for r in preserve if r["id"] in retracted and COVERS_RE.search(r["body"])), "outstanding": []}
    if retracted:
        out["retracted_passes"] = sorted(retracted & {r["id"] for r in preserve})
    unavailable = []
    returns_out, writes_out = [], []
    covered_through = None
    if not done:
        if c["state"] == "stopped":
            out["outstanding"].append("stopped and never preserved"
                                      + (f" ({len(preserve)} interrupted pass(es))" if preserve else ""))
        recent = [r["id"] for r in rets if r not in preserve and str(r["filed_at"] or "") >= UNCOVERED_SINCE]
        returns_out = recent
        if recent and c["state"] != "stopped":
            out["outstanding"].append(f"{len(recent)} return(s) never preserved: " + _few(recent))
        log_base = None
    else:
        last, mm = done[-1]
        # Passes are incremental: a return any completed pass covered stays covered (B011: pass 008 covered 001-006,
        # pass 012 covered 007-011, and reading only the last pass listed 001-006 as outstanding again).
        covered = {x for _r, m in done for x in re.findall(r"\d{3}-[a-z][\w.-]*", m.group("returns"))}
        newer = [r["id"] for r in rets if r["id"] not in covered and r not in preserve]
        returns_out = newer
        if newer:
            out["outstanding"].append(f"{len(newer)} return(s) not covered: " + _few(newer))
        hcov = mm.group("handoff")
        if handoff and not (hcov != "none" and any(h.startswith(hcov[:7]) for h in handoff)):
            out["outstanding"].append("handoff changed since the last pass")
        logc = log_base = mm.group("log")
        # The log base is what the last pass says it had read. "none" is a real claim (no commissioned write existed)
        # and every write after it is later; a base that cannot be found says nothing about which writes were read, so
        # coverage of writes is unavailable, never established (CE-37: both used to cover silently).
        lg = commission_log({"commission": cid})
        ev = lg["events"]
        unavailable += list(lg.get("unavailable") or [])
        if logc == "none":
            idx = -1
        else:
            idx = next((i for i, e in enumerate(ev)
                        if any(x.startswith(logc) for x in [e["commit"], *e.get("aliases", [])])), None)
        if idx is None:
            out["outstanding"].append(f"research log base {logc} is unavailable: writes covered by the last pass "
                                      "cannot be established")
            unavailable.append(f"research log through {logc}")
        else:
            later = [e for e in ev[idx + 1:]
                     if e["participant"] not in preservers and not str(e["op"] or "").startswith("commission_")]
            writes_out = later
            if later:
                out["outstanding"].append(f"{len(later)} write(s) since the last pass")
        covered_through = out["covered_through"] = {"return": last["id"], "log": logc}
    if unavailable:
        out["unavailable"] = unavailable
    out["counts"] = {"returns": len(returns_out), "writes": len(writes_out)}
    if full:
        out["returns_outstanding"] = list(returns_out)
        out["writes_outstanding"] = [{k: e.get(k) for k in ("commit", "op", "participant", "at", "record")} for e in writes_out]
        evs = commission_log({"commission": cid})["events"]
        out["boundary"] = {
            "returns": [r["id"] for r in rets if r not in preserve],
            "handoff": (handoff[0] if handoff else None),
            "log": (evs[-1]["commit"] if evs else "none"),
            "revision": _revision_stamp()}
    return out


def preservation_covers(b):
    """The COVERS line for a pass, generated from what it examined (CE-37), so a pass never claims what it did not
    read. `examined` names the returns read (ids), whether the handoff was read, and the log commit read through (the
    `boundary.log` the pass was given, or "none"). Anything named that is not there is refused, and nothing outside
    the examined items is covered: a return filed after the boundary, or a write after the log commit, stays
    outstanding. Read-only: the pass still files its own return."""
    cid, _ = _cid(b)
    c = _cload(cid)
    ex = b.get("examined")
    if not isinstance(ex, dict):
        raise Bad("examined: {returns: [return ids], handoff: true|false, log: <commit>|none}")
    have = [f.stem for f in _returns(cid)]
    ids = ex.get("returns") or []
    if not isinstance(ids, list) or not all(isinstance(x, str) for x in ids):
        raise Bad("examined.returns: a list of return ids")
    missing = [x for x in ids if x not in have]
    if missing:
        raise Bad("no such return in this commission: " + _few(missing))
    handoff = None if cards_only(c) else _handoff_ids(cid)
    hid = (handoff[0][:12] if handoff else "none") if ex.get("handoff") else "none"
    if ex.get("handoff") and not handoff:
        raise Bad("examined.handoff: this commission has no handoff")
    logc = ex.get("log", "none")
    if not isinstance(logc, str) or not re.fullmatch(r"none|[0-9a-f]{7,40}", logc):
        raise Bad("examined.log: a commit id from the boundary, or none")
    if logc != "none":
        evs = commission_log({"commission": cid})["events"]
        if not any(x.startswith(logc) for e in evs for x in [e["commit"], *e.get("aliases", [])]):
            raise Bad(f"examined.log: {logc} is not in this commission's log: take the boundary from the full state")
        logc = logc[:12]
    return {"commission": cid, "covers": f"COVERS: returns {', '.join(ids) or 'none'}; handoff {hid}; "
                                         f"research log through {logc}"}


def commission_preservation(b):
    """Read-only: the preservation state of one commission. full=true adds every outstanding id and the boundary."""
    cid, _ = _cid(b)
    return preservation_state(cid, full=b.get("full") is True)


def preservation_outstanding():
    d = CREPO / COMS
    rows = []
    for f in sorted(d.glob("*/commission.yaml")) if d.is_dir() else []:
        try:
            st = preservation_state(f.parent.name)
        except Bad:
            continue
        if st["outstanding"]:
            rows.append(st)
    return rows


def commission_status(b):
    """The commission, its brief, its filed returns (unread first) and, for a continuation, its predecessor's.
    Phase A and B (cards_only): no handoff and no lead returns are presented, its own or a predecessor's; the brief
    gives the question and the cards hold the mathematics. Other commissions keep the handoff and every return."""
    cid, _ = _cid(b)
    c = _cload(cid)
    return _status(cid, c, b.get("include_text") is True, narrative_free=cards_only(c), include_openings=True)


_LEGACY = {"mtime": None, "data": {}}


def _legacy_meta():
    """What the transfer recorded about the card repository's history of each commission (CE-37): the commit that
    first added its brief, every version of its handoff (commit and blob), and for each return the commit that filed
    it and, where the file itself dropped them, who filed it and when. {} for an embedded store."""
    f = CREPO / "legacy" / "commissions.json"
    if not CROOT or not f.exists():
        return {}
    mt = f.stat().st_mtime_ns
    if _LEGACY["mtime"] != mt:
        _LEGACY.update(mtime=mt, data=json.loads(f.read_text()))
    return _LEGACY["data"]


def _return_origin(cid, f):
    """['<iso time>|<author>'] of the commit that added a return file, newest first, as git log prints it."""
    m = _legacy_meta().get(cid, {}).get("returns", {}).get(f.stem)
    if m and m.get("filed_at"):
        return [f"{m['filed_at']}|{m.get('filed_by') or ''}"]
    return cgit("log", "--diff-filter=A", "--format=%aI|%an", "--", str(f.relative_to(CREPO)),
                check=False).stdout.strip().splitlines()


def _status(cid, c, include_text, narrative_free, include_openings=False):
    """include_openings: list the lead's openings returns (a commission's own status; never a predecessor's)."""
    reads = _reads(cid)
    rets = []
    for f in _returns(cid):
        fm, body = parse(f.read_text(), f.name)
        if not fm.get("participant_id"):      # filed before 4 Dec 05:40 UTC: metadata was dropped; recover, don't edit
            m = re.match(r"^\d{3}-((?:lead|[a-z][a-z-]{1,30}-\d{1,3}))-(.+)$", f.stem)
            first = _return_origin(cid, f)
            when, by = (first[-1].split("|", 1) + [None])[:2] if first else (None, None)
            fm = dict(fm, participant_id=m.group(1) if m else None, report_request_id=m.group(2) if m else None,
                      filed_at=when, filed_by=(by or "").replace(" via CascadeResearch", "") or None,
                      metadata="recovered from the return id and the git history")
        if narrative_free and _lead_return(fm.get("participant_id")):
            # a lead's own report is history, never handed to a successor; its openings go to the archivist only
            if not (include_openings and _openings(fm.get("participant_id"), fm.get("report_request_id"))):
                continue
        e = reads.get(f.stem, {})
        is_open = narrative_free and _openings(fm.get("participant_id"), fm.get("report_request_id"))
        rets.append({"return_id": f.stem, "participant_id": fm.get("participant_id"), "filed_at": fm.get("filed_at"),
                     **({"openings": "the lead's openings, for preservation: give each a home in the cards"}
                        if is_open else {}),
                     "report_request_id": fm.get("report_request_id"), "compacted": fm.get("compacted", False),
                     "read_by": e.get("read_by", []), "taken_up_by": e.get("taken_up_by"),
                     "unread": not e.get("read_by"), **({"metadata": fm["metadata"]} if fm.get("metadata") else {}),
                     **({"text": body} if include_text else {"chars": len(body)})})
    rets.sort(key=lambda r: (not r["unread"], r["return_id"]))
    h = _cdir(cid) / "HANDOFF.md"
    br = _cdir(cid) / "COMMISSION.md"
    out = {"commission": c, "brief": br.read_text() if br.exists() else None,
           **({} if narrative_free else {"handoff": h.read_text() if h.exists() else None}),
           "returns": rets, "unread": sum(r["unread"] for r in rets),
           "continued_by": sorted(x.parent.name for x in (CREPO / COMS).glob("*/commission.yaml")
                                  if (yaml.safe_load(x.read_text()) or {}).get("continues") == cid)}
    if narrative_free:
        out["cards"] = CARDS_NOTE
        if any(r.get("openings") for r in rets):
            out["openings_note"] = ("the lead's openings returns are listed for preservation: material for the "
                                    "cards, reconciled with what the cards now hold; not a brief for a successor")
    if not include_text:
        out["note"] = "returns are listed without their text; pass include_text=true to read them"
    try:
        out["preservation"] = {k: v for k, v in preservation_state(cid).items() if k != "commission"}
    except Exception:  # noqa: BLE001 — a derived summary never fails the status
        pass
    if c.get("continues"):
        pc = _cload(c["continues"])
        prev = _status(c["continues"], pc, include_text, narrative_free=narrative_free or cards_only(pc))
        out["predecessor"] = {"commission": c["continues"],
                              "note": "background from the commission this continues; its brief was addressed to its "
                                      "own lead, not to you"
                                      + ("; any instruction there to write a handoff or report no longer applies"
                                         if narrative_free else ""),
                              "brief": prev["brief"],
                              **({} if narrative_free else {"handoff": prev.get("handoff")}),
                              "unread_returns": [r for r in prev["returns"] if not r["taken_up_by"]]}
    return out


TRANSCRIPTS = (CROOT or ROOT) / "transcripts"       # outside the record repository: never committed, never pushed (backed up)


def commission_transcript(b):
    """A compacted session's transcript, kept on the server only: it can hold reader packets, so it never enters the
    record repository. Readable by the Owner on the server (cascade-admin commission transcripts ID)."""
    import gzip
    who = principal(b)
    cid, _ = _cid(b)
    _cload(cid)
    t = b.get("transcript")
    if t is None and isinstance(b.get("transcript_gz_b64"), str):
        import base64
        try:
            t = gzip.decompress(base64.b64decode(b["transcript_gz_b64"])).decode("utf-8", errors="replace")
        except (ValueError, OSError):
            raise Bad("transcript_gz_b64: not base64 of gzip")
    if not isinstance(t, str) or not t:
        raise Bad("transcript: required (the session's JSONL transcript)")
    if len(t) > 50_000_000:
        raise Bad("transcript: at most 50 MB")
    _paused()
    sid = re.sub(r"[^A-Za-z0-9_.-]", "_", str(b.get("session_id") or "unknown"))[:80]
    aid = re.sub(r"[^A-Za-z0-9_.-]", "_", str(b.get("agent_id") or ""))[:80]
    d = TRANSCRIPTS / cid
    d.mkdir(parents=True, exist_ok=True)
    name = f"{time.strftime('%Y%m%dT%H%M%SZ', time.gmtime())}-{sid}{'-' + aid if aid else ''}.jsonl.gz"
    with gzip.open(d / name, "wt", encoding="utf-8") as f:
        f.write(t)
    meta = {"commission": cid, "file": name, "session_id": sid, "agent_id": aid or None,
            "participant_id": b.get("participant_id"), "trigger": b.get("trigger"), "filed_by": who, "filed_at": now(),
            "truncated_head_chars": b.get("truncated_head_chars") or 0,
            "chars": len(t)}
    with open(d / "index.jsonl", "a", encoding="utf-8") as f:
        f.write(json.dumps(meta) + "\n")
    return {"commission": cid, "transcript": name, "stored": "server only (not in the record repository)"}


def commission_pause(b):
    """Hold commission mutations still for a cutover or reversal (CE-37). Only the cutover tool calls it, on the
    server's own socket: the gateway forwards no such path. The service lock means every mutation already running has
    finished when this returns; refused ones commit nothing and are retried with the same request id."""
    who = principal(b)
    if not who.startswith("cutover:"):
        raise Bad("only the cutover tool pauses commission writes")
    if b.get("on") is True:
        atomic(PAUSE, f"{who} {now()} {str(b.get('reason') or 'maintenance')[:120]}\n")
    elif b.get("on") is False:
        PAUSE.unlink(missing_ok=True)
    else:
        raise Bad("on: true or false")
    return {"paused": PAUSE.exists(), "store": "separate" if CROOT else "embedded",
            "commissions_head": cgit("rev-parse", "HEAD", check=False).stdout.strip() or None, "card_head": head()}


def commission_state(b):
    """stop: the ordinary end of a commission (the lead finished, or its session ended); afterwards only handoff,
    returns and a preserving archivist are accepted, so late specialist work is never lost. close: an immutable
    record, for exceptional cases only; nothing more is accepted. Leads and successors administer both (Owner,
    19 Dec 2026: no Owner-only administrative gate). A commission the Owner's own connection closed is reopened
    only by the Owner; any other closure can be reopened by whoever administers the line of work, with a reason."""
    who = principal(b)
    cid, _ = _cid(b)
    to = b.get("state")
    if to not in COM_STATES:
        raise Bad("state: open, stopped or closed")
    reason = _text(b, "reason", 1000)

    def run():
        _paused()
        c = _cload(cid)
        if cid.startswith("RR-") and to != "stopped" and who != c["opened_by"] and not b.get("owner"):
            # Stopping is the ordinary end and anyone administering the line of work may do it (Owner, 19 Dec 2026);
            # reopening or closing a recovery investigation stays with its lead or the Owner.
            raise Bad("only the recovery lead or owner reopens or closes the investigation")
        if c["state"] == "closed" and to != "closed" and c.get("closed_owner") and not b.get("owner"):
            raise Bad("this commission was closed by the Owner's own connection; only the Owner reopens it")
        c.update(state=to, **{f"{to}_reason": reason, f"{to}_at": now(), f"{to}_by": who})
        if to == "closed":
            c["closed_owner"] = bool(b.get("owner"))
        _csave(c)
        return {"commission": cid, "state": to, **_ccommit(cid, to, reason[:80], who)}
    return idempotent("commission_state", b, run)


# ----------------------------------------------------------------------------------------------- structure
# What joins two subjects, and which unlinked cards keep turning up beside one (structural search). Computed from the
# current register only: a record retired by carry-over or supersession is not a card here; a subject naming one is
# resolved to its current heads. Nothing is stored. A result is deterministic for a HEAD (no timestamps, every list
# sorted) and self-contained: the cards and full relation objects it cites travel with it, under a schema id, so an
# investigator, the archivist, the teacher or a page renderer can read the same JSON unchanged. Two views are always
# computed: "all" (every relation) and "specific" (every relation except `relates`), so a reader can see what a
# connection rests on.
STRUCT_SCHEMA = "cascade.structure/1"
STRUCT_VIEWS = ("all", "specific")
STRUCT_PATH_CAP = 20000          # enumerated paths per view; beyond this the result says it is truncated
STRUCT_PHRASE_SEEDS = 30         # a phrase subject is its top-ranked current records, at most this many


_AT = {}


def load_at(rev):
    """(records, commit) as they stood at a memory commit, read from Git in one cat-file pass (cached, 4 commits)."""
    if not isinstance(rev, str) or not re.fullmatch(r"[0-9a-fA-F]{7,40}|HEAD(~\d{1,4})?", rev):
        raise Bad("at: a commit of the research memory (hex), or HEAD~n")
    r = git("rev-parse", "--verify", "-q", rev + "^{commit}", check=False)
    if r.returncode:
        raise Bad(f"at: no commit {rev} in the research memory")
    c = r.stdout.strip()
    if c in _AT:
        return _AT[c], c
    names = [x for x in git("ls-tree", "-r", "--name-only", c, "--", RECS).stdout.splitlines() if x.endswith(".md")]
    out = subprocess.run(["git", "-C", str(REPO), "cat-file", "--batch"], input="".join(f"{c}:{n}\n" for n in names).encode(),
                         capture_output=True, check=True).stdout
    recs, pos = {}, 0
    for n in names:
        nl = out.index(b"\n", pos)
        size = int(out[pos:nl].split()[2])
        text = out[nl + 1: nl + 1 + size].decode("utf-8", errors="replace")
        pos = nl + 1 + size + 1
        try:
            fm, body = parse(text, n)
        except Exception:  # noqa: BLE001 — a record unreadable at that commit is skipped, as load_all does
            continue
        recs[Path(n).stem] = {"fm": fm, "body": body, "file": n}
    if len(_AT) >= 4:
        _AT.pop(next(iter(_AT)))
    _AT[c] = recs
    return recs, c


def load_at_current(rev):
    """load_at, with cards named by their current keys: a state from before the rekey migration read in today's
    names (its texts' card references too), so it can be compared with today's (CE-09)."""
    recs, c = load_at(rev)
    km = key_map()
    if not km or not any(k in km for k in recs):
        return recs, c
    ck = ("current", c, len(km))
    if ck in _AT:
        return _AT[ck], c
    out = {}
    for rid, r in recs.items():
        fm, body, _n = rekey_record(r["fm"], r["body"], km)
        nid = km.get(rid, rid)
        out[nid] = {"fm": fm, "body": body, "file": f"{RECS}/{nid}.md"}
    if len(_AT) >= 8:
        _AT.pop(next(iter(_AT)))
    _AT[ck] = out
    return out, c


def _release(b):
    """The release whose vocabulary flags are computed against: b["release"] if given (must be registered),
    else the active one. Recorded in every result's query, so repeating the query reproduces the flags."""
    active, releases = versions()
    rel = b.get("release") or active
    if rel != active and rel not in releases:
        raise Bad(f"release: {rel!r} is not a registered release ({', '.join(releases) or 'none'})")
    return rel


def _struct_recs(b, recs):
    if recs is not None:
        return recs, head()
    if b.get("at"):
        return load_at(b["at"])
    return load_read(), head()


def _struct_graph(recs):
    """Current cards and their relations as full objects, cached with the read cache."""
    if _READ.get("struct_key") == id(recs):
        return _READ["struct"]
    cur = sorted(r for r in recs if not retired(r, recs))
    cs = set(cur)
    arcs = []
    for rid in cur:
        for item in recs[rid]["fm"].get("relations") or []:
            if not isinstance(item, dict):
                continue
            ks = [k for k in item if k not in REL_META]
            if len(ks) != 1 or item[ks[0]] not in cs or item[ks[0]] == rid:
                continue
            a = {"source": rid, "verb": ks[0], "target": item[ks[0]]}
            a.update({k: item[k] for k in sorted(REL_META) if k in item and item[k] not in (None, "", [])})
            arcs.append(a)
    arcs.sort(key=lambda a: (a["source"], a["verb"], a["target"]))
    g = {"cur": cs, "arcs": arcs, "inc": {}, "nb": {}}
    for v in STRUCT_VIEWS:
        inc = {r: [] for r in cur}
        for i, a in enumerate(arcs):
            if v == "specific" and a["verb"] == "relates":
                continue
            inc[a["source"]].append(i)
            inc[a["target"]].append(i)
        g["inc"][v] = inc
        g["nb"][v] = {r: {arcs[i]["target"] if arcs[i]["source"] == r else arcs[i]["source"] for i in inc[r]} for r in cur}
    _READ["struct_key"], _READ["struct"] = id(recs), g
    return g


def _between_arcs(g, v, x, y):
    return [i for i in g["inc"][v][x] if {g["arcs"][i]["source"], g["arcs"][i]["target"]} == {x, y}]


def _subject(spec, recs, g):
    """Resolve a subject to current card ids. spec: a string or a list of strings, each one of
    <record id> | commission:<ID> (origin) | decl:<qualified Lean name> (exact citation) | concept:<tag> |
    query:<phrase> (or any other text: a phrase, via the same ranking as research_on)."""
    parts = spec if isinstance(spec, list) else [spec]
    if not parts or not all(isinstance(p, str) and p.strip() for p in parts) or len(parts) > 50:
        raise Bad("subject: a non-empty string, or a list of at most 50")
    members, how = set(), []
    for p in (x.strip() for x in parts):
        kind, _, val = p.partition(":")
        kind = kind.lower()
        if p in recs:
            hs = sorted({h for h, _ in heads(p, recs)} & g["cur"])
            members |= set(hs)
            how.append({"spec": p, "as": "record" if hs == [p] else "record, resolved to its current heads", "members": hs})
        elif kind == "commission" and val:
            want = source_commissions(val)
            if not want:
                raise Bad(f"subject {p}: not a commission ID")
            hs = sorted(r for r in g["cur"] if want[0] in provenance(recs[r])[0])
            members |= set(hs)
            how.append({"spec": p, "as": f"cards whose origin names {want[0]}", "members": hs})
        elif kind == "decl" and val:
            hs = sorted(r for r in g["cur"] if val.strip() in _cited(recs[r]["fm"]))
            members |= set(hs)
            how.append({"spec": p, "as": "cards citing exactly this declaration", "members": hs})
        elif kind == "concept" and val:
            c = normalize_text(val).strip()
            hs = sorted(r for r in g["cur"] if c in [normalize_text(x).strip() for x in recs[r]["fm"].get("concepts") or []])
            members |= set(hs)
            how.append({"spec": p, "as": "cards tagged with this concept", "members": hs})
        else:
            q = val if kind == "query" and val else p
            ranked = [(sc, r) for sc, r in rank(q, recs) if r in g["cur"]][:STRUCT_PHRASE_SEEDS]
            hs = [r for _, r in ranked]
            members |= set(hs)
            how.append({"spec": p, "as": f"top {len(hs)} current cards ranked for this phrase (research_on's ranking)",
                        "members": sorted(hs), "scores": {r: round(sc, 2) for sc, r in ranked}})
    if not members:
        raise Bad(f"subject {spec!r} matches no current card")
    return members, how


def _paths(g, v, A, B, avoid, max_len):
    """Simple paths from A to B of length <= max_len whose interior avoids A, B and `avoid`."""
    nb, out, trunc = g["nb"][v], [], False
    for a in sorted(A):
        stack = [[a]]
        while stack:
            path = stack.pop()
            for m in sorted(nb[path[-1]], reverse=True):
                if m in path or m in avoid:
                    continue
                if m in B:
                    out.append(path + [m])
                elif m not in A and len(path) < max_len:
                    stack.append(path + [m])
                if len(out) >= STRUCT_PATH_CAP:
                    trunc = True
                    break
            if trunc:
                break
        if trunc:
            break
    out.sort(key=lambda p: (len(p), p))
    return out, trunc


def _steps(g, v, path):
    return [_between_arcs(g, v, x, y) for x, y in zip(path, path[1:])]


def _greedy_disjoint(paths):
    used, n = set(), 0
    for p in paths:
        inner = set(p[1:-1])
        if not inner & used:
            n += 1
            used |= inner
    return n


def _between_view(g, v, A, B, shared, max_len, limits):
    import math as _m
    N = len(g["cur"])
    paths, trunc = _paths(g, v, A, B, shared, max_len)
    deg = {r: len(g["nb"][v][r]) for r in g["cur"]}
    mids = []
    for w in sorted(g["cur"] - A - B - shared):
        na, nb_ = g["nb"][v][w] & A, g["nb"][v][w] & B
        if na and nb_:
            spec = len(na) * len(nb_) / (deg[w] ** 2 * len(A) * len(B) / N ** 2)
            mids.append({"card": w, "degree": deg[w], "reaches_a": sorted(na), "reaches_b": sorted(nb_),
                         "specificity": round(spec, 1),
                         "score": round((len(na) + len(nb_)) * _m.log(max(spec, 1.0)), 3)})
    mids.sort(key=lambda m: (-m["score"], m["degree"], m["card"]))
    interior = {}
    for p in paths:
        for w in set(p[1:-1]):
            interior[w] = interior.get(w, 0) + 1
    hub = min(interior, key=lambda w: (-interior[w], w)) if interior else None
    without = [p for p in paths if hub not in p[1:-1]] if hub else paths
    # witnesses: every direct link; 2-step paths through the most specific middles (each middle at most twice);
    # 3-step paths by their least-connected interior, always present when nothing shorter connects the subjects
    rank_mid = {m["card"]: i for i, m in enumerate(mids)}
    direct = [p for p in paths if len(p) == 2][: limits["direct"]]
    two = sorted((p for p in paths if len(p) == 3), key=lambda p: (rank_mid.get(p[1], 10 ** 6), p))
    three = sorted((p for p in paths if len(p) == 4), key=lambda p: (max(deg[p[1]], deg[p[2]]), p))
    # reserve one witness of each nonempty length first (the best of each), then fill under the diversity limit
    use, wit = {}, []
    for pool in (two, three):
        if pool and len(wit) < limits["paths"]:
            wit.append(pool[0])
            for x in pool[0][1:-1]:
                use[x] = use.get(x, 0) + 1
    q3 = limits["paths"] if not direct and not two else max(3, limits["paths"] // 3)
    for pool, cap in ((two, limits["paths"] - min(q3, len(three))), (three, q3)):
        n = sum(1 for p in wit if len(p) == len(pool[0])) if pool else 0
        for p in pool:
            if n >= cap or len(wit) >= limits["paths"]:
                break
            if p in wit:
                continue
            if all(use.get(x, 0) < 2 for x in p[1:-1]):
                wit.append(p)
                n += 1
                for x in p[1:-1]:
                    use[x] = use.get(x, 0) + 1
    wit.sort(key=lambda p: (len(p), (rank_mid.get(p[1], 10 ** 6) if len(p) == 3 else 0), p))
    sigs = {}
    for p in paths:
        s = " → ".join("/".join(sorted({g["arcs"][i]["verb"] for i in st})) for st in _steps(g, v, p))
        sigs[s] = sigs.get(s, 0) + 1
    return {
        "counts": {"paths": len(paths), "truncated": trunc,
                   "by_length": {str(n): sum(1 for p in paths if len(p) - 1 == n) for n in range(1, max_len + 1)},
                   "endpoint_pairs": len({(p[0], p[-1]) for p in paths}), "interior_cards": len(interior),
                   "disjoint_witnesses_greedy": _greedy_disjoint(paths), "middles": len(mids)},
        "dominant_interior": None if not hub else {
            "card": hub, "degree": deg[hub], "on_paths": interior[hub], "share": round(interior[hub] / len(paths), 3),
            "paths_without_it": len(without), "disjoint_witnesses_without_it": _greedy_disjoint(without),
            "is_middle": hub in rank_mid},
        "middles": mids[: limits["middles"]],
        "witnesses": {"direct": [{"path": p, "steps": _steps(g, v, p)} for p in direct],
                      "paths": [{"path": p, "length": len(p) - 1, "steps": _steps(g, v, p)} for p in wit]},
        "verb_sequences": [{"sequence": s, "paths": n} for s, n in sorted(sigs.items(), key=lambda x: (-x[1], x[0]))[:8]],
    }


def _partners_view(g, v, S, limits):
    import math as _m
    nb = g["nb"][v]
    deg = {r: len(nb[r]) for r in g["cur"]}
    linked = set().union(*(nb[s] for s in S)) | S
    cand = {}
    for s in sorted(S):
        for w in nb[s]:
            for o in nb[w]:
                if o not in linked:
                    cand.setdefault(o, set()).add(w)
    rows = []
    for o, ws in cand.items():
        if len(ws) < limits["min_shared"]:
            continue
        sc = sum(1 / _m.log2(1 + deg[w]) for w in ws)
        rows.append((sc, o, sorted(ws, key=lambda w: (deg[w], w))))
    rows.sort(key=lambda x: (-x[0], x[1]))

    def shape(w, o):
        ends = []
        for end in [o] + sorted(S):
            for i in _between_arcs(g, v, w, end):
                ends.append((end == o, g["arcs"][i]["source"] == w))
        part_o = {d for is_o, d in ends if is_o}
        part_s = {d for is_o, d in ends if not is_o}
        if part_o == {True} and part_s == {True}:
            return "co-cited"           # the shared card points at both
        if part_o == {False} and part_s == {False}:
            return "co-citing"          # both point at the shared card
        return "mixed"
    out = []
    for sc, o, ws in rows[: limits["partners"]]:
        via = [{"card": w, "degree": deg[w], "shape": shape(w, o),
                "seed_steps": sorted(i for s in sorted(S) for i in _between_arcs(g, v, s, w)),
                "partner_steps": _between_arcs(g, v, o, w)} for w in ws]
        out.append({"partner": o, "score": round(sc, 3), "shared": len(ws), "via": via})
    return {"counts": {"partners": len(rows), "shown": len(out), "min_shared": limits["min_shared"]}, "partners": out}


def _struct_cards(recs, g, ids, active):
    out = {}
    for r in sorted(ids):
        fm = recs[r]["fm"]
        origin, _ = provenance(recs[r])
        out[r] = {"title": title_of(recs[r]["body"]), "kind": fm.get("kind"), "grade": fm.get("grade"),
                  "state": fm.get("state"), "version": str(fm.get("version", "")), "version_flag": flag(fm, active),
                  "origin_commissions": origin, "concepts": list(fm.get("concepts") or [])[:10],
                  "degree": {v: len(g["nb"][v][r]) for v in STRUCT_VIEWS}}
        if r in key_map():              # a pinned view from before the rekey names cards by their former ids
            out[r]["current_key"] = key_map()[r]
    return out


def _struct_pack(recs, g, ids, extra_arcs, active):
    """Cards plus every arc among them (full relation objects), renumbered; step indices are rewritten to match."""
    ids = set(ids)
    keep = sorted({i for i, a in enumerate(g["arcs"]) if a["source"] in ids and a["target"] in ids} | set(extra_arcs))
    ren = {i: n for n, i in enumerate(keep)}
    return _struct_cards(recs, g, ids, active), [g["arcs"][i] for i in keep], ren


def _renumber(obj, ren):
    if isinstance(obj, dict):
        return {k: (_renumber(x, ren) if k not in ("steps", "seed_steps", "partner_steps") else
                    ([[ren[i] for i in st] for st in x] if k == "steps" else [ren[i] for i in x])) for k, x in obj.items()}
    if isinstance(obj, list):
        return [_renumber(x, ren) for x in obj]
    return obj


def _limits(b, **d):
    out = {}
    for k, dv in d.items():
        x = b.get(k, dv)
        if not isinstance(x, int) or isinstance(x, bool) or not 1 <= x <= 200:
            raise Bad(f"{k}: an integer from 1 to 200")
        out[k] = x
    return out


def between(b, recs=None):
    """How subject a connects to subject b: paths of at most max_len steps (1-3), the cards adjacent to both
    (middles, in specificity order), witnesses with their relations, the interior card most paths pass through and
    what remains without it; for every relation and again without `relates`."""
    recs, at = _struct_recs(b, recs)
    g = _struct_graph(recs)
    active = _release(b)
    max_len = b.get("max_len", 3)
    if max_len not in (1, 2, 3):
        raise Bad("max_len: 1, 2 or 3")
    lim = _limits(b, direct=30, paths=12, middles=12)
    A, how_a = _subject(b.get("a"), recs, g)
    B, how_b = _subject(b.get("b"), recs, g)
    shared = A & B
    A2, B2 = A - shared, B - shared
    if not A2 or not B2:
        raise Bad("the two subjects coincide once cards in both are set aside")
    views = {v: _between_view(g, v, A2, B2, shared, max_len, lim) for v in STRUCT_VIEWS}
    ids, extra = set(shared), set()
    for v, r in views.items():
        for kind in ("direct", "paths"):
            for w in r["witnesses"][kind]:
                ids |= set(w["path"])
                extra |= {i for st in w["steps"] for i in st}
        ids |= {m["card"] for m in r["middles"]}
        if r["dominant_interior"]:
            ids.add(r["dominant_interior"]["card"])
    cards, arcs, ren = _struct_pack(recs, g, ids, extra, active)
    return {
        "schema": STRUCT_SCHEMA, "mode": "between", "head": at, "active_release": active,
        "query": {"a": b.get("a"), "b": b.get("b"), "max_len": max_len, **lim, "at": at, "release": active},
        "subjects": {"a": {"members": sorted(A2), "resolved": how_a}, "b": {"members": sorted(B2), "resolved": how_b},
                     "both": {"members": sorted(shared),
                              "meaning": "cards in both subjects: listed here, never endpoints, path interiors or middle evidence"}},
        "views": _renumber(views, ren), "cards": cards, "arcs": arcs,
        "reading": ("Repeating `query` (it records the memory commit `at` and the `release` flags were read against) "
                    "reproduces this JSON exactly. Steps index into arcs. A middle is a card adjacent to both subjects; specificity divides its "
                    "contacts with a and b by what its degree alone would give, and orders reading only (not a "
                    "probability). disjoint_witnesses_greedy is a lower bound. The specific view omits `relates`: what "
                    "survives there rests on typed relations. Cards are current at head; a subject naming a retired "
                    "record is resolved to its current heads."),
    }


def _partners_next(g, S, views, lim, at, active):
    """For a view with no partners, why, and the call that goes on from there. A seed card with no recorded relation
    at all has no neighbours to share: its dossier in research_view("unlinked") recovers where it came from, exact
    declaration matches and text leads, at the same memory commit and release. A connected seed whose neighbours
    share no unlinked card is a different case, said differently."""
    out = {}
    for v in STRUCT_VIEWS:
        if views[v]["partners"]:
            continue
        nb = g["nb"][v]
        alone = sorted(s for s in S if not g["nb"]["all"][s])
        here = sorted(s for s in S if not nb[s])
        if alone:
            out[v] = {"why": "no recorded relations", "cards": alone[:20],
                      "reading": "These seed cards have no relation of any kind, so no card can share a neighbour "
                                 "with them. Their dossier says where each came from, which declarations it names "
                                 "exactly, and text leads to cards it could be related to.",
                      "calls": [{"tool": "research_view", "args": {"name": "unlinked", "id": s, "at": at,
                                                                     "release": active}} for s in alone[:5]]}
            if len(alone) < len(S):
                out[v]["reading"] += " The other seed cards are connected but share no unlinked card."
        elif here:
            out[v] = {"why": "only relates links", "cards": here[:20],
                      "reading": "In this view (typed relations only) these seed cards have no neighbours: all their "
                                 "links are relates. The 'all' view counts those."}
        else:
            shared = len(set().union(*(nb[s] for s in S)))
            out[v] = {"why": "no shared neighbours", "neighbours": shared, "min_shared": lim["min_shared"],
                      "reading": f"The seed has {shared} neighbour card(s), but no unlinked card shares "
                                 f"{lim['min_shared']} or more of them. min_shared=1 lists cards sharing one; "
                                 "research_between with a candidate subject shows longer routes."}
    return out


def partners(b, recs=None):
    """Which unlinked cards share neighbours with a subject (usually one card), best first, with the shared cards,
    the relations on each side and each shared card's shape (co-cited, co-citing or mixed)."""
    recs, at = _struct_recs(b, recs)
    g = _struct_graph(recs)
    active = _release(b)
    lim = _limits(b, partners=10, min_shared=2)
    S, how = _subject(b.get("seed"), recs, g)
    views = {v: _partners_view(g, v, S, lim) for v in STRUCT_VIEWS}
    ids, extra = set(S), set()
    for r in views.values():
        for p in r["partners"]:
            ids.add(p["partner"])
            for w in p["via"]:
                ids.add(w["card"])
                extra |= set(w["seed_steps"]) | set(w["partner_steps"])
    cards, arcs, ren = _struct_pack(recs, g, ids, extra, active)
    nxt = _partners_next(g, S, views, lim, at, active)
    return {
        "schema": STRUCT_SCHEMA, "mode": "partners", "head": at, "active_release": active,
        "query": {"seed": b.get("seed"), **lim, "at": at, "release": active},
        "subjects": {"seed": {"members": sorted(S), "resolved": how}},
        "views": _renumber(views, ren), "cards": cards, "arcs": arcs,
        **({"next": nxt} if nxt else {}),
        "reading": ("Repeating `query` (memory commit `at`, `release`) reproduces this JSON exactly. "
                    "A partner is a current card with no relation to the seed that shares at least min_shared "
                    "neighbours with it; score sums 1/log2(1+degree) over the shared cards, so specific neighbours "
                    "count more than hubs. Shape: co-cited = the shared card points at both; co-citing = both point at "
                    "it. Several shared cards from one commission are reading leads, not independent confirmations: "
                    "see each card's origin_commissions. Steps index into arcs."),
    }


# ----------------------------------------------------------------------------------------------- changes
# How an area of research memory changed, read from the memory's own Git history: each commit's changed record files
# are parsed before and after, so relations added, removed or re-qualified, records created, revised, settled and
# deleted are recorded events, attributed by the commit's trailers (commission, participant, principal). Nothing is
# inferred from creation dates. Where the history runs out it says so: before the memory's first commit, for a record
# migrated from the earlier register, and for commits written outside the service (no trailers).
CHANGES_SCHEMA = "cascade.changes/1"
CHANGES_COMMIT_CAP = 3000


def _trailers(text):
    t = {}
    for line in text.splitlines():
        k, _, v = line.partition(": ")
        if k in LOG_FIELDS:
            t[LOG_FIELDS[k]] = v.strip()
        elif k == "Cascade-Research-Via":
            t["via"] = v.strip()
    return t


def _log_commits(rev_range, since=None, extra=()):
    """[(sha, first parent or None, iso time, trailers, subject, [(status, path)])], oldest first, for commits
    touching the records directory. extra: more `git log` selection arguments (--grep, -G)."""
    args = ["log", "--reverse", "--first-parent", "-m", "--format=%x1e%H%x1f%P%x1f%cI%x1f%s%x1f%B%x1d",
            "--name-status", "--no-renames"]
    if since:
        args.append(f"--since={since}")
    args += [*extra, rev_range, "--", RECS]
    out = []
    for chunk in git(*args, check=False).stdout.split("\x1e"):
        if "\x1d" not in chunk:
            continue
        head_, files = chunk.split("\x1d", 1)
        sha, parents, at, subject, body = (head_.split("\x1f") + [""] * 5)[:5]
        fl = []
        for line in files.splitlines():
            st, _, path = line.partition("\t")
            if st[:1] in "AMD" and path.startswith(RECS + "/") and path.endswith(".md"):
                fl.append((st[:1], path))
        out.append((sha.strip(), (parents.split() or [None])[0], at, _trailers(body), subject[:200], fl))
    return out


def _blobs(specs):
    """{'<commit>:<path>': text} for the given specs, in one cat-file pass; missing objects are absent."""
    specs = list(dict.fromkeys(specs))
    if not specs:
        return {}
    raw = subprocess.run(["git", "-C", str(REPO), "cat-file", "--batch"], input="".join(s + "\n" for s in specs).encode(),
                         capture_output=True, check=True).stdout
    out, pos = {}, 0
    for s in specs:
        nl = raw.index(b"\n", pos)
        head_ = raw[pos:nl].split()
        if len(head_) == 2 and head_[1] == b"missing":
            pos = nl + 1
            continue
        size = int(head_[2])
        out[s] = raw[nl + 1: nl + 1 + size].decode("utf-8", errors="replace")
        pos = nl + 1 + size + 1
    return out


def _rel_key(item):
    if not isinstance(item, dict):
        return None
    ks = [k for k in item if k not in REL_META]
    if len(ks) != 1:
        return None
    meta = {k: item[k] for k in sorted(REL_META) if k in item and item[k] not in (None, "", [])}
    return ks[0], str(item[ks[0]]), meta


def _parse_or_none(text, name):
    if text is None:
        return None
    try:
        return parse(text, name)
    except Exception:  # noqa: BLE001
        return None


def changes(b):
    """How a focus area changed between two memory commits: recorded events, oldest first, each with its commit,
    time and attribution, plus the focus's starting state so a reader can replay it."""
    until = b.get("until") or "HEAD"
    recs_u, cu = load_at_current(until)        # in today's names: history before the rekey reads as the same cards
    g = _struct_graph(recs_u)
    F, how = _subject(b.get("focus"), recs_u, g)
    lineage = set()                                     # retired predecessors carried or superseded into the focus
    stack = list(F)
    while stack:
        x = stack.pop()
        for item in recs_u.get(x, {"fm": {}})["fm"].get("relations") or []:
            k = _rel_key(item)
            if k and k[0] in ("carries", "supersedes") and k[1] in recs_u and k[1] not in F and k[1] not in lineage:
                lineage.add(k[1])
                stack.append(k[1])
    if b.get("neighbours"):
        nb = set().union(*(g["nb"]["specific" if b.get("neighbours") == "specific" else "all"][x] for x in F)) - F
    else:
        nb = set()
    focus = F | lineage | nb
    since = b.get("since")
    rng, since_date = cu, None
    if since:
        if re.fullmatch(r"\d{4}-\d{2}-\d{2}([T ][\d:.+Z-]*)?", str(since)):
            since_date = since
        else:
            _, cs = load_at(since)
            rng = f"{cs}..{cu}"
    commits = _log_commits(rng, since_date)
    truncated = len(commits) > CHANGES_COMMIT_CAP
    commits = commits[-CHANGES_COMMIT_CAP:]
    specs = []
    for sha, parent, _at, _t, _s, files in commits:
        for st, path in files:
            if st != "A" and parent:
                specs.append(f"{parent}:{path}")
            if st != "D":
                specs.append(f"{sha}:{path}")
    blobs = _blobs(specs)
    root = git("rev-list", "--max-parents=0", cu, check=False).stdout.split()
    events, touched = [], set()
    km = key_map()

    def current(text, path):
        """A historical card text parsed and read in today's names."""
        x = _parse_or_none(text, path)
        if x is None or not km:
            return x
        return rekey_record(x[0], x[1], km)[:2]
    for sha, parent, at, t, subject, files in commits:
        attributed = bool(t.get("op"))
        who = {"commit": sha, "at": at, "op": t.get("op"), "commission": t.get("commission"),
               "participant": t.get("participant"), "principal": t.get("principal"),
               "attributed": attributed, **({} if attributed else {"subject": subject})}
        sides = {}                                   # card (today's key) -> [text before, text after, path]
        for st, path in files:
            rid = current_id(Path(path).stem)
            e = sides.setdefault(rid, [None, None, path])
            if parent and st != "A":
                e[0] = blobs.get(f"{parent}:{path}")
            if st != "D":
                e[1], e[2] = blobs.get(f"{sha}:{path}"), path
        for rid, (ot, nt, path) in sides.items():
            if rid not in focus and not any(f in rekey_text(ot or "") or f in rekey_text(nt or "") for f in focus):
                continue
            old = current(ot, path)
            new = current(nt, path)
            ofm, obody = old if old else ({}, "")
            nfm, nbody = new if new else ({}, "")
            if t.get("op") == "rekey" and old and new and rid in focus:
                formers = [o for o in former_ids(rid) if f"/{o}.md" in "".join(p for _s, p in files)]
                if render(ofm, obody) == render(nfm, nbody):
                    events.append(dict(who, event="renamed", record=rid, former_id=formers[0] if formers else None,
                                       reading="an address change: the card's dated id became its key; nothing in "
                                               "it changed"))
                    touched.add(rid)
                    continue
            orels = {k[:2]: k[2] for k in map(_rel_key, ofm.get("relations") or []) if k}
            nrels = {k[:2]: k[2] for k in map(_rel_key, nfm.get("relations") or []) if k}
            rel_touch = any(rid in focus or tgt in focus for (_v, tgt) in set(orels) | set(nrels))
            if rid not in focus and not rel_touch:
                continue
            if rid in focus or (new and not old and rel_touch):
                if not old and new:
                    events.append(dict(who, event="created", record=rid, title=title_of(nbody), kind=nfm.get("kind"),
                                       **({"origin": str(nfm["origin"])[:300]} if nfm.get("origin") else {})))
                elif old and not new:
                    events.append(dict(who, event="deleted", record=rid, title=title_of(obody)))
                elif old and new:
                    ch = {}
                    if title_of(obody) != title_of(nbody):
                        ch["title"] = [title_of(obody), title_of(nbody)]
                    if obody != nbody and "title" not in ch:
                        ch["body"] = "changed"
                    for k in ("grade", "state", "kind", "version"):
                        if ofm.get(k) != nfm.get(k):
                            ch[k] = [ofm.get(k), nfm.get(k)]
                    if ch:
                        events.append(dict(who, event="revised", record=rid, changes=ch))
            for key in sorted(set(orels) | set(nrels)):
                v, tgt = key
                if rid not in focus and tgt not in focus:
                    continue
                if key in nrels and key not in orels and not (old is None and rid not in focus and tgt not in focus):
                    events.append(dict(who, event="relation added", source=rid, verb=v, target=tgt, meta=nrels[key]))
                elif key in orels and key not in nrels:
                    events.append(dict(who, event="relation removed", source=rid, verb=v, target=tgt, meta=orels[key],
                                       **({"with_record": "deleted"} if new is None else {})))
                elif key in orels and key in nrels and orels[key] != nrels[key]:
                    events.append(dict(who, event="relation qualified", source=rid, verb=v, target=tgt,
                                       before=orels[key], after=nrels[key]))
            touched.add(rid)
    # where the history runs out
    first_seen = {}
    for e in events:
        for k in ("record", "source", "target"):
            if e.get(k) and e[k] not in first_seen:
                first_seen[e[k]] = e
    limits = []
    if root and not since:
        limits.append({"where": "memory begins", "commit": root[0],
                       "reading": "the research memory's first commit; anything earlier is in the earlier register "
                                  "(RESEARCH/ on research/book-iii) and is not read here"})
    for rid in sorted(focus):
        r = recs_u.get(rid)
        if not r:
            continue
        origin = (creations().get(rid) or {}).get("origin_text", "")
        fs = first_seen.get(rid)
        if "earlier register" in origin:
            limits.append({"where": "migrated record", "record": rid, "reading": "this record came from the earlier "
                           "register; its history before migration is there, not in these events", "origin": origin[:300]})
        if not fs or fs.get("event") != "created":
            limits.append({"where": "created before the range", "record": rid,
                           "reading": "its creation lies before the events shown; the starting state includes it"})
    unattributed = sorted({e["commit"] for e in events if not e["attributed"]})
    if unattributed:
        limits.append({"where": "written outside the service", "commits": unattributed,
                       "reading": "these commits carry no service trailers: who and under which commission is unknown"})
    # starting state: the focus at the parent of the first commit read (or empty before the memory began)
    start = commits[0][1] if commits else cu
    base_cards, base_arcs = {}, []
    if start:
        recs_s, _ = load_at_current(start)
        for rid in sorted(focus & set(recs_s)):
            base_cards[rid] = {"title": title_of(recs_s[rid]["body"]), "kind": recs_s[rid]["fm"].get("kind")}
            for item in recs_s[rid]["fm"].get("relations") or []:
                k = _rel_key(item)
                if k and (k[1] in focus):
                    base_arcs.append({"source": rid, "verb": k[0], "target": k[1], **k[2]})
    cards = {}
    for rid in sorted(focus | {e.get("source") for e in events if e.get("source")} |
                      {e.get("target") for e in events if e.get("target")} | {e.get("record") for e in events if e.get("record")}):
        if not rid:
            continue
        r = recs_u.get(rid)
        cards[rid] = {"title": title_of(r["body"]) if r else None, "kind": r["fm"].get("kind") if r else None,
                      "in_focus": rid in focus, "role": "focus" if rid in F else "predecessor" if rid in lineage
                      else "neighbour" if rid in nb else "outside",
                      "current_at_until": bool(r) and rid in g["cur"], "exists_at_until": bool(r)}
    by = {}
    for e in events:
        key = e["commission"] or ("informal" if e["attributed"] else "unattributed")
        by[key] = by.get(key, 0) + 1
    return {"schema": CHANGES_SCHEMA, "head": cu, "query": {"focus": b.get("focus"), "since": since, "until": cu,
                                                              "neighbours": b.get("neighbours") or False},
            "focus": {"members": sorted(F), "resolved": how, "predecessors": sorted(lineage), "neighbours": sorted(nb)},
            "range": {"from_parent_of": commits[0][0] if commits else None, "start_state_at": start, "commits_read": len(commits),
                      "truncated": truncated},
            "start": {"cards": base_cards, "arcs": base_arcs},
            "events": events, "events_by_commission": dict(sorted(by.items(), key=lambda x: (-x[1], x[0]))),
            "cards": cards, "history_limits": limits,
            "reading": ("Events are read from Git: each changed record file is parsed before and after its commit. "
                        "Replaying the events over `start` gives the focus's relations after any commit. Attribution "
                        "comes from the service's commit trailers; `attributed: false` means a commit made outside the "
                        "service. history_limits says where the record runs out.")}


# ----------------------------------------------------------------------------------------------- discovery
# Two views for cards structural search can't reach by neighbours. `unlinked`: current cards with no relation at all,
# each with a mechanically assembled dossier: its reachable origin (the historical sources its record names, with
# the call that reads them), links it gained or lost after creation (from Git), exact declaration citations it
# shares with other cards, and text leads ranked as research_on ranks them. `outrun`: accounts several later cards
# refine, with which section each refiner takes up and whether it came after the account's last revision in place,
# so the archivist can judge whether the account's wording still holds. Both are evidence; neither judges.
GH_LINK_RE = re.compile(r"https://github\.com/WillWhittakerDHP/([\w.-]+)/(?:blob|tree)/([0-9a-f]{7,40})/([^\s)>\]#]+)")
SRC_LINE_RE = re.compile(r"\b([0-9a-f]{40})\b,?\s+([\w./-]+\.(?:md|lean|json|yaml))")
QUALIFIED_RE = re.compile(r"`([A-Z][\w']*(?:\.[\w'₀-₉]+)+)`")


def _origin_sources(rid, body):
    """Historical sources a record names (in its text, or in the origin its first committed version gave, read from
    Git), with how to read each."""
    out, seen = [], set()
    text = (creations().get(rid) or {}).get("origin_text", "") + "\n" + body
    for repo, commit, path in GH_LINK_RE.findall(text):
        key = (commit, path)
        if key in seen:
            continue
        seen.add(key)
        item = {"repository": repo, "commit": commit, "path": path,
                "url": f"https://github.com/WillWhittakerDHP/{repo}/blob/{commit}/{path}"}
        if repo.lower() == "cascade-development-environment":
            item["read_with"] = f'source_read(path="{path}", source="exp:{commit}")'
        out.append(item)
    for commit, path in SRC_LINE_RE.findall(text):
        if (commit, path) in seen:
            continue
        seen.add((commit, path))
        out.append({"repository": "Cascade-Development-Environment", "commit": commit, "path": path,
                    "url": f"https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/{commit}/{path}",
                    "read_with": f'source_read(path="{path}", source="exp:{commit}")'})
    return out


def _decl_overlap(rid, recs, g):
    fm, body = recs[rid]["fm"], recs[rid]["body"]
    own = sorted(_cited(fm))
    named = sorted(set(QUALIFIED_RE.findall(body)) - set(own))
    if "cited_by" not in g:
        g["cited_by"] = {}
        for o in sorted(g["cur"]):
            for d in _cited(recs[o]["fm"]):
                g["cited_by"].setdefault(d, []).append(o)
    cited_by = {d: [o for o in v if o != rid] for d, v in g["cited_by"].items()}
    return ([{"decl": d, "how": "cited by this card", "also_cited_by": sorted(cited_by.get(d, []))} for d in own] +
            [{"decl": d, "how": "named in this card's text", "cited_by": sorted(cited_by.get(d, []))}
             for d in named if cited_by.get(d)])


def _text_leads(rid, recs, g, n=8):
    fm, body = recs[rid]["fm"], recs[rid]["body"]
    q = " ".join([title_of(body)] + [str(c) for c in fm.get("concepts") or []])
    rows = [(sc, r) for sc, r in rank(q, recs) if r in g["cur"] and r != rid][:n]
    return [{"card": r, "score": round(sc, 2)} for sc, r in rows]


def _dossier(rid, recs, g, full, at):
    fm, body = recs[rid]["fm"], recs[rid]["body"]
    d = {"card": rid, "degree": {v: len(g["nb"][v][rid]) for v in STRUCT_VIEWS},
         "origin_commissions": provenance(recs[rid], rid)[0],
         "origin_sources": _origin_sources(rid, body), "declarations": _decl_overlap(rid, recs, g),
         **({"text_leads": _text_leads(rid, recs, g, 8)} if full else
            {"dossier": f'research_view(name="unlinked", id="{rid}") adds text leads and links gained or lost'})}
    if full:
        ch = changes({"focus": rid, "until": at})        # history up to the dossier's own memory commit, never past it
        born = next((e["commit"] for e in ch["events"] if e["event"] == "created" and e.get("record") == rid), None)
        d["subsequent_links"] = [e for e in ch["events"] if e["event"].startswith("relation") and e["commit"] != born
                                 and rid in (e.get("source"), e.get("target"))]
        d["history_limits"] = [x for x in ch["history_limits"] if x.get("record") in (None, rid)]
    return d


def _last_revised(rid, recs, at):
    """The last commit that changed the card, across its former paths; the rekey migration is not a revision."""
    paths = list(dict.fromkeys([recs[rid]["file"]] + record_paths(rid)))
    for line in git("log", "--format=%H%x1f%aI%x1f%(trailers:key=Cascade-Research-Op,valueonly,separator=%x2c)", at,
                    "--", *paths, check=False).stdout.splitlines():
        out = line.split("\x1f")
        if len(out) >= 2 and (out[2:] or [""])[0].strip() != "rekey":
            return {"commit": out[0], "at": out[1]}
    return None


def _outrun_entry(rid, recs, g, created, at):
    body = recs[rid]["body"]
    last = _last_revised(rid, recs, at)
    heads_ = [h for h, _a, _b in sections_of(body)]
    refiners = []
    for i in g["inc"]["specific"][rid]:
        a = g["arcs"][i]
        if a["verb"] != "refines" or a["target"] != rid:
            continue
        c = created.get(a["source"])
        part = a.get("part")
        refiners.append({"card": a["source"], "created": c, "part": part, "note": a.get("note"),
                         "section_found": (part in heads_) if part else None,
                         "after_last_revision": bool(c and last and _ts(c) > _ts(last["at"]))})
    refiners.sort(key=lambda x: (x["created"] or "", x["card"]))
    by_section = {}
    for r in refiners:
        by_section.setdefault(r["part"] or "(whole account, or unspecified)", []).append(r["card"])
    return {"account": rid, "created": created.get(rid), "last_revised": last, "sections": heads_,
            "refiners": refiners, "by_section": by_section,
            "refiners_after_last_revision": sum(r["after_last_revision"] for r in refiners)}


def discover(b, recs=None):
    """unlinked or outrun, as a list or (with id) for one card."""
    name = b.get("name")
    recs, at = _struct_recs(b, recs)
    g = _struct_graph(recs)
    active = _release(b)
    one = b.get("id")
    if one is not None and one not in g["cur"]:
        raise Bad(f"id: {one!r} is not a current card at this memory commit")
    if name == "unlinked":
        ids = [one] if one else sorted(r for r in g["cur"] if not g["nb"]["all"][r])
        entries = [_dossier(r, recs, g, full=bool(one), at=at) for r in ids]
        counts = {"unlinked": sum(1 for r in g["cur"] if not g["nb"]["all"][r]), "current": len(g["cur"])}
    elif name == "outrun":
        created = _created(recs, at)
        mn = b.get("min_refiners", 2)
        if not isinstance(mn, int) or isinstance(mn, bool) or not 1 <= mn <= 50:
            raise Bad("min_refiners: an integer from 1 to 50")
        cand = [one] if one else sorted(r for r in g["cur"] if sum(
            1 for i in g["inc"]["specific"][r] if g["arcs"][i]["verb"] == "refines" and g["arcs"][i]["target"] == r) >= mn)
        entries = [_outrun_entry(r, recs, g, created, at) for r in cand]
        entries.sort(key=lambda e: (-e["refiners_after_last_revision"], -len(e["refiners"]), e["account"]))
        counts = {"accounts": len(entries), "min_refiners": mn}
    else:
        raise Bad("name: unlinked or outrun")
    ids = set()
    for e in entries:
        ids |= {e.get("card") or e.get("account")}
        ids |= {x["card"] for x in e.get("text_leads", [])} | {x["card"] for x in e.get("refiners", [])}
        for dd in e.get("declarations", []):
            ids |= set(dd.get("also_cited_by") or dd.get("cited_by") or [])
        for ev in e.get("subsequent_links", []):
            ids |= {x for x in (ev.get("source"), ev.get("target")) if x in g["cur"]}
    cards, arcs, _ren = _struct_pack(recs, g, ids, set(), active)
    return {"schema": STRUCT_SCHEMA, "mode": name, "head": at, "active_release": active,
            "query": {"name": name, "id": one, **({"min_refiners": b.get("min_refiners", 2)} if name == "outrun" else {}),
                      "at": at, "release": active},
            "counts": counts, "entries": entries, "cards": cards, "arcs": arcs,
            "reading": ("Evidence for the archivist, not a judgment. unlinked: origin_sources are the historical "
                        "sources the record names, with the call that reads each; subsequent_links (single-card "
                        "dossier) are relations gained or lost after creation, read from Git; declarations are exact "
                        "citations shared with other cards; text_leads are ranked as research_on ranks them. outrun: "
                        "each refiner with the section (part) it takes up and whether it came after the account's last "
                        "revision in place. Repeating `query` reproduces this JSON exactly.")}


def _discover_view(b):
    res = discover(b)
    return {"name": b.get("name"), "markdown": discover_markdown(res), "result": res}


def discover_markdown(res):
    C = res["cards"]
    t = lambda r: C.get(r, {}).get("title") or r  # noqa: E731
    out = [f"# {res['mode']}\n", f"Memory `{res['head'][:12]}` · release {res['active_release']} · {res['counts']}\n"]
    for e in res["entries"]:
        if res["mode"] == "unlinked":
            out.append(f"## {t(e['card'])}\n`{e['card']}` · degree {e['degree']['all']}\n")
            out.append(f"- created under: {', '.join(e['origin_commissions']) or '— (no commission in Git)'}")
            for s_ in e["origin_sources"]:
                out.append(f"  - source: {s_['url']}" + (f" — read with `{s_['read_with']}`" if s_.get("read_with") else ""))
            for dd in e["declarations"]:
                who = dd.get("also_cited_by") or dd.get("cited_by") or []
                out.append(f"- `{dd['decl']}` ({dd['how']}): " + (", ".join(f"{t(x)} `{x}`" for x in who) or "no other card"))
            if "text_leads" in e:
                out.append("- text leads: " + ("; ".join(f"{t(x['card'])} `{x['card']}` ({x['score']})" for x in e["text_leads"]) or "none"))
            else:
                out.append(f"- full dossier: `{e['dossier']}`")
            for ev in e.get("subsequent_links", []):
                out.append(f"- {ev['at']} {ev['event']}: {t(ev['source'])} {ev['verb']} {t(ev['target'])} "
                           f"({ev.get('commission') or ('informal' if ev['attributed'] else 'unattributed')})")
            for x in e.get("history_limits", []):
                out.append(f"- history limit: {x['where']} — {x['reading']}")
            out.append("")
        else:
            lr = e["last_revised"] or {}
            out.append(f"## {t(e['account'])}\n`{e['account']}` · {len(e['refiners'])} refiners, "
                       f"{e['refiners_after_last_revision']} after its last revision ({lr.get('at', '?')})\n")
            for r in e["refiners"]:
                out.append(f"- {r['created'] or '?'} {t(r['card'])} `{r['card']}` refines "
                           f"{('§ ' + r['part']) if r['part'] else 'the account'}"
                           f"{' (no such section now)' if r['section_found'] is False else ''}"
                           f"{' — after last revision' if r['after_last_revision'] else ''}"
                           f"{(' — “' + r['note'][:200] + '”') if r['note'] else ''}")
            out.append("")
    return "\n".join(out)


# ----------------------------------------------------------------------------------------------- atlas
# Editions of the card atlas: every current card at a memory commit, its typed relations (full objects), a
# neighbourhood partition (greedy modularity, as the December 8 generator used) and a layout. An edition is built
# once per memory commit and kept: its JSON is the evidence a permalink returns. The layout is deterministic for its
# inputs and starts from the positions of the nearest earlier edition already built, so a card that persists stays
# where a reader last saw it; the edition records which edition it started from. The page that draws an edition
# lives in Cascade-Development-Environment on branch `atlas`; nothing about the page is stored here.
ATLAS_SCHEMA = "cascade.atlas-edition/1"
ATLAS_LAYOUT = "fr-discs/2"
ATLAS_DIR = ROOT / "atlas" / "editions"


def _atlas_partition(adj):
    """Greedy modularity on a simple undirected graph (adjacency as sets of indices); deterministic."""
    import heapq
    n = len(adj)
    twice_m = sum(map(len, adj))
    members = {i: [i] for i in range(n)}
    degree = {i: len(a) for i, a in enumerate(adj)}
    between = {i: {j: 1 for j in sorted(a)} for i, a in enumerate(adj)}
    heap = []

    def offer(i, j):
        i, j = sorted((i, j))
        gain = twice_m * between[i][j] - degree[i] * degree[j]
        if gain > 0:
            heapq.heappush(heap, (-gain, i, j))
    for i in sorted(between):
        for j in sorted(between[i]):
            if i < j:
                offer(i, j)
    nxt = n
    while heap:
        _, i, j = heapq.heappop(heap)
        if i not in members or j not in members:
            continue
        k, nxt = nxt, nxt + 1
        members[k] = members.pop(i) + members.pop(j)
        degree[k] = degree[i] + degree[j]
        comb = dict(between.pop(i))
        for x, w in between.pop(j).items():
            comb[x] = comb.get(x, 0) + w
        comb.pop(i, None); comb.pop(j, None)
        between[k] = comb
        for x in sorted(comb):
            between[x].pop(i, None); between[x].pop(j, None)
            between[x][k] = comb[x]
            offer(k, x)
    return sorted((sorted(v) for v in members.values()), key=lambda g: (-len(g), g[0]))


def _atlas_fr(pos, nodes, edges, kk, t, iters, pull=None, cell_mult=2.0):
    """Fruchterman-Reingold steps over `nodes` (grid-bounded repulsion), deterministic. edges: (i, j, weight).
    pull: {i: (cx, cy, strength)} draws a node toward a point (its neighbourhood's centre)."""
    import math as _m
    cool = t / (iters + 1)
    cell = cell_mult * kk
    for _ in range(iters):
        disp = {i: [0.0, 0.0] for i in nodes}
        grid = {}
        for i in nodes:
            grid.setdefault((int(pos[i][0] // cell), int(pos[i][1] // cell)), []).append(i)
        for (gx, gy), bucket in grid.items():
            near = [j for dx in (-1, 0, 1) for dy in (-1, 0, 1) for j in grid.get((gx + dx, gy + dy), ())]
            for i in bucket:
                xi, yi = pos[i]
                for j in near:
                    if j == i:
                        continue
                    dx, dy = xi - pos[j][0], yi - pos[j][1]
                    d2 = dx * dx + dy * dy + 1e-9
                    if d2 < cell * cell:
                        f = kk * kk / d2
                        disp[i][0] += dx * f
                        disp[i][1] += dy * f
        for i, j, w in edges:
            dx, dy = pos[i][0] - pos[j][0], pos[i][1] - pos[j][1]
            d = _m.sqrt(dx * dx + dy * dy) + 1e-9
            f = w * d / kk
            disp[i][0] -= dx * f; disp[i][1] -= dy * f
            disp[j][0] += dx * f; disp[j][1] += dy * f
        for i in nodes:
            if pull and i in pull:
                cx, cy, g = pull[i]
                disp[i][0] -= g * (pos[i][0] - cx) / kk
                disp[i][1] -= g * (pos[i][1] - cy) / kk
            dx, dy = disp[i]
            d = _m.sqrt(dx * dx + dy * dy) + 1e-12
            s_ = min(d, t) / d
            pos[i][0] += dx * s_
            pos[i][1] += dy * s_
        t = max(t - cool, 0.0015)


def _atlas_layout(ids, adj, groups, start=None):
    """Two-level deterministic layout. Neighbourhoods first: discs whose area follows their card count, drawn together
    by the relations between them and kept from overlapping. Then each card inside its own disc, drawn to its
    neighbours (lightly across neighbourhoods). start: {id: (x, y)} from an earlier edition; persisting cards and the
    neighbourhoods they form begin where they were, so they keep their place. Isolated cards: a band below."""
    import math as _m
    n = len(ids)
    group_of = {i: g for g, members in enumerate(groups) for i in members}
    linked = [i for i in range(n) if adj[i]]
    alone = [i for i in range(n) if not adj[i]]
    kk = _m.sqrt(1.0 / max(1, len(linked)))
    # --- neighbourhood centres
    G = len(groups)
    R = [kk * _m.sqrt(len(g)) * 0.95 for g in groups]
    cross = {}
    for i in linked:
        for j in adj[i]:
            a, b = group_of[i], group_of[j]
            if a < b:
                cross[(a, b)] = cross.get((a, b), 0) + 1
    cpos = []
    for g, members in enumerate(groups):
        had = [start[ids[i]] for i in members if start and ids[i] in start]
        if had:
            cpos.append([sum(p[0] for p in had) / len(had), sum(p[1] for p in had) / len(had)])
        else:
            r = 0.25 * _m.sqrt(g + 1) * kk * 6
            cpos.append([r * _m.cos(g * 2.399963), r * _m.sin(g * 2.399963)])
    order = sorted(range(G), key=lambda g: -len(groups[g]))
    for step in range(400 if not start else 150):
        t = (0.05 if not start else 0.01) * (1 - step / 400)
        disp = [[0.0, 0.0] for _ in range(G)]
        for x, a in enumerate(order):
            for b in order[x + 1:]:
                dx, dy = cpos[a][0] - cpos[b][0], cpos[a][1] - cpos[b][1]
                d = _m.sqrt(dx * dx + dy * dy) + 1e-9
                need = R[a] + R[b] + 1.5 * kk
                f = (need - d) / d * 0.5 if d < need else (R[a] + R[b]) ** 2 / (d * d) * 0.002
                disp[a][0] += dx * f; disp[a][1] += dy * f
                disp[b][0] -= dx * f; disp[b][1] -= dy * f
        for (a, b), w in cross.items():
            dx, dy = cpos[a][0] - cpos[b][0], cpos[a][1] - cpos[b][1]
            d = _m.sqrt(dx * dx + dy * dy) + 1e-9
            need = R[a] + R[b] + 1.5 * kk
            if d > need:
                f = 0.02 * _m.log1p(w) * (d - need) / d
                disp[a][0] -= dx * f; disp[a][1] -= dy * f
                disp[b][0] += dx * f; disp[b][1] += dy * f
        for g in range(G):
            disp[g][0] -= 0.03 * cpos[g][0]; disp[g][1] -= 0.03 * cpos[g][1]
            dx, dy = disp[g]
            d = _m.sqrt(dx * dx + dy * dy) + 1e-12
            s_ = min(d, max(t, 1e-4)) / d
            cpos[g][0] += dx * s_; cpos[g][1] += dy * s_
    # --- cards, each drawn to its neighbourhood's centre
    pos = {}
    for g, members in enumerate(groups):
        fresh = 0
        for i in sorted(members, key=lambda i: ids[i]):
            if start and ids[i] in start:
                pos[i] = list(start[ids[i]])
            else:
                fresh += 1
                r = R[g] * 0.8 * _m.sqrt(fresh / (len(members) + 1))
                pos[i] = [cpos[g][0] + r * _m.cos(fresh * 2.399963), cpos[g][1] + r * _m.sin(fresh * 2.399963)]
    edges = sorted({(min(i, j), max(i, j)) for i in linked for j in adj[i]})
    edges = [(i, j, 1.0 if group_of[i] == group_of[j] else 0.08) for i, j in edges]
    pull = {i: (cpos[group_of[i]][0], cpos[group_of[i]][1], 0.25) for i in linked}
    _atlas_fr(pos, linked, edges, kk, 0.012 if start else 0.08, 90 if start else 240, pull)
    xs = [pos[i][0] for i in linked] or [0.0]
    ys = [pos[i][1] for i in linked] or [0.0]
    x0, x1, y1 = min(xs), max(xs), max(ys)
    out = {ids[i]: [round(pos[i][0], 5), round(pos[i][1], 5)] for i in linked}
    width = max(x1 - x0, kk * 10)
    per_row = max(8, min(len(alone), int(_m.sqrt(len(alone)) * 2.5)))
    gap = min(width / max(per_row, 1), kk * 1.6)
    left = (x0 + x1) / 2 - gap * per_row / 2
    for k, i in enumerate(sorted(alone, key=lambda i: ids[i])):  # isolated cards: a band below the graph
        r, c = divmod(k, per_row)
        out[ids[i]] = [round(left + gap * (c + 0.5), 5), round(y1 + 3 * kk + gap * r, 5)]
    return out


_ATLAS_BUILDING = threading.Lock()


def _atlas_commit(b):
    at = b.get("at") or "HEAD"
    r = git("rev-parse", "--verify", "-q", str(at) + "^{commit}", check=False)
    if r.returncode or not re.fullmatch(r"[0-9a-fA-F]{7,40}|HEAD", str(at)):
        raise Bad(f"at: no commit {at} in the research memory")
    return r.stdout.strip()


def _atlas_prepare(commit):
    """Everything an edition needs except the layout; read under the service lock (fast)."""
    recs, c = load_at(commit)
    g = _struct_graph(recs)
    active, _ = versions()
    ids = sorted(g["cur"])
    ix = {r: i for i, r in enumerate(ids)}
    adj = [set() for _ in ids]
    arcs = []
    for a in g["arcs"]:
        i, j = ix[a["source"]], ix[a["target"]]
        adj[i].add(j); adj[j].add(i)
        arcs.append([i, j, a["verb"], {k: a[k] for k in sorted(a) if k not in ("source", "verb", "target")}])
    cards = []
    for r in ids:
        fm = recs[r]["fm"]
        cards.append({"id": r, "t": title_of(recs[r]["body"]), "k": fm.get("kind"), "g": fm.get("grade"),
                      "s": fm.get("state"), "v": str(fm.get("version", "")), "f": flag(fm, active),
                      "o": provenance(recs[r])[0], "c": [str(x) for x in (fm.get("concepts") or [])][:8],
                      **({"was": former_ids(r)} if former_ids(r) else {})})   # former dated ids (CE-09)
    when = git("show", "-s", "--format=%cI", c, check=False).stdout.strip()
    return {"commit": c, "commit_time": when, "release": active, "ids": ids, "adj": adj, "arcs": arcs, "cards": cards}


def _atlas_editions():
    out = []
    for p in sorted(ATLAS_DIR.glob("*.json")) if ATLAS_DIR.is_dir() else []:
        try:
            with open(p, encoding="utf-8") as f:
                head_ = f.read(600)
            m = re.search(r'"commit_time":\s*"([^"]+)"', head_)
            out.append({"commit": p.stem, "commit_time": m.group(1) if m else None, "bytes": p.stat().st_size})
        except OSError:
            continue
    return sorted(out, key=lambda e: (e["commit_time"] or "", e["commit"]))


def _atlas_build(prep):
    """Layout, neighbourhoods and the edition file (outside the service lock)."""
    import collections as _c
    import math as _m
    ids, adj = prep["ids"], prep["adj"]
    earlier = [e for e in _atlas_editions() if e["commit"] != prep["commit"] and e["commit_time"]
               and _ts(e["commit_time"]) <= _ts(prep["commit_time"])]
    start, started_from = None, None
    if earlier:
        started_from = earlier[-1]["commit"]
        prev = json.loads((ATLAS_DIR / f"{started_from}.json").read_text())
        start = {current_id(c["id"]): (c["x"], c["y"]) for c in prev["cards"]}   # a rekeyed card keeps its place
    groups = [g for g in _atlas_partition(adj) if len(g) > 1]
    grouped = {i for g in groups for i in g}
    groups += [[i] for i in range(len(ids)) if adj[i] and i not in grouped]   # connected, but left alone by modularity
    alone = [i for i in range(len(ids)) if not adj[i]]
    pos = _atlas_layout(ids, adj, groups, start)
    group_of = {}
    terms = [set(str(w).lower() for w in c["c"] if w) for c in prep["cards"]]
    overall = _c.Counter(w for ws in terms for w in ws)
    gl = []
    for n, g in enumerate(groups):
        for i in g:
            group_of[i] = n
        f = _c.Counter(w for i in g for w in terms[i])
        label = sorted(f, key=lambda w: (-f[w] * _m.log(1 + len(ids) / overall[w]), w))
        gl.append({"label": (" · ".join(label[:2]) or prep["cards"][g[0]]["k"]) if len(g) > 1 else prep["cards"][g[0]]["t"][:60],
                   "size": len(g),
                   "x": round(sum(pos[ids[i]][0] for i in g) / len(g), 5),
                   "y": round(sum(pos[ids[i]][1] for i in g) / len(g), 5), "isolated": False})
    if alone:
        for i in alone:
            group_of[i] = len(gl)
        gl.append({"label": "Cards with no relations", "size": len(alone),
                   "x": round(sum(pos[ids[i]][0] for i in alone) / len(alone), 5),
                   "y": round(sum(pos[ids[i]][1] for i in alone) / len(alone), 5), "isolated": True})
    for k, h in enumerate(gl):                        # each neighbourhood's reach, for drawing its disc
        mem = [i for i in range(len(ids)) if group_of[i] == k]
        h["r"] = round(max(_m.hypot(pos[ids[i]][0] - h["x"], pos[ids[i]][1] - h["y"]) for i in mem), 5)
    bridges = {}
    for a_ in prep["arcs"]:
        x, y = sorted((group_of[a_[0]], group_of[a_[1]]))
        if x != y:
            bridges[(x, y)] = bridges.get((x, y), 0) + 1
    cards = [dict(c, x=pos[c["id"]][0], y=pos[c["id"]][1], n=group_of[i]) for i, c in enumerate(prep["cards"])]
    ed = {"schema": ATLAS_SCHEMA, "commit": prep["commit"], "commit_time": prep["commit_time"],
          "release": prep["release"],
          "counts": {"cards": len(ids), "relations": len(prep["arcs"]), "neighbourhoods": len(gl),
                     "isolated": len(alone)},
          "layout": {"algorithm": ATLAS_LAYOUT, "started_from": started_from},
          "cards": cards, "arcs": prep["arcs"], "neighbourhoods": gl,
          "bridges": [[x, y, w] for (x, y), w in sorted(bridges.items())],
          "reading": ("Every current card at this memory commit, with its relations as typed in the records "
                      "(arcs: [source index, target index, verb, {note, part, into, preserves, …}]); `was` lists a "
                      "card's former dated ids (CE-09). Neighbourhoods "
                      "are a greedy modularity partition; bridges: [neighbourhood, neighbourhood, relations between them]. "
                      "Coordinates come from a deterministic two-level force layout (neighbourhood discs, then cards "
                      "within them) that started from the edition named in layout.started_from, so persisting cards keep their place. "
                      "This file is kept unchanged: a permalink to this commit returns it.")}
    ATLAS_DIR.mkdir(parents=True, exist_ok=True)
    tmp = ATLAS_DIR / f".{prep['commit']}.tmp"
    tmp.write_text(json.dumps(ed, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
    os.replace(tmp, ATLAS_DIR / f"{prep['commit']}.json")


def atlas_citations(b):
    """Immutable citation index for the exact public members of a saved Atlas edition. Called under LOCK."""
    commit = b.get("at")
    if not isinstance(commit, str) or not re.fullmatch("[0-9a-f]{40}", commit):
        raise Bad("at: a complete memory commit is required")
    edition = ATLAS_DIR / f"{commit}.json"
    if not edition.is_file():
        raise Missing("this Atlas edition has not been built")
    cache = ATLAS_DIR.parent / "citations-v1" / edition.name
    if cache.is_file():
        return cache.read_bytes()
    records, _ = load_at(commit)
    cards = {}
    for card in json.loads(edition.read_bytes())["cards"]:
        rid = card["id"]
        names = {}
        for item in citations(records[rid]["fm"]):
            if not isinstance(item, dict):
                continue
            name = item.get("decl")
            if isinstance(name, str) and name.strip():
                experimental = any(str(item.get(field, "")).startswith("exp:") for field in ("source", "build"))
                names[name] = names.get(name, 0) | (2 if experimental else 1)
        cards[rid] = names
    # Flags describe the citation's provenance, independently of a name match in the compiled release.
    raw = json.dumps({"schema": "cascade.atlas-citations/1", "commit": commit, "cards": cards},
                     ensure_ascii=False, separators=(",", ":"))
    cache.parent.mkdir(parents=True, exist_ok=True)
    atomic(cache, raw)
    return raw.encode("utf-8")


def atlas_card(b):
    """One card as it stood at a memory commit: title, body and the frontmatter a reader needs."""
    commit = _atlas_commit(b)
    recs, _ = load_at(commit)
    rid = b.get("id")
    if rid not in recs:
        raise Missing(f"no card {rid!r} at {commit[:12]}")
    fm = recs[rid]["fm"]
    active, _ = versions()
    keep = ("kind", "grade", "state", "version", "version_source", "checked_against", "concepts")
    return {"commit": commit, "id": rid, "title": title_of(recs[rid]["body"]), "body": recs[rid]["body"],
            "frontmatter": {k: fm[k] for k in keep if k in fm}, "version_flag": flag(fm, active),
            "lean": [x.get("decl") for x in citations(fm) if isinstance(x, dict)][:60],
            "retired": retired(rid, recs), "heads": [h for h, _ in heads(rid, recs)]}


# ----------------------------------------------------------------------------------------------- server

# ----------------------------------------------------------------------------------------------- reuse ledger
# When did the deck do work that would otherwise have been done again? Three outcomes, never mutually exclusive:
#   reused_unchanged   an existing card was used as stated in later work (a dependency, a citation, or an explicit
#                      application), and the commission did not change it;
#   duplicate_avoided  a finding brought forward to file was found already stated, at the proposed scope, by a card;
#   answered_from_deck a question raised in a commission was answered by results the deck already held, in full
#                      (complete) or in part with what remained to be done (partial).
# Derived wherever git, the commit trailers and the relations already establish an event (reused_unchanged from
# depends_on and citations). Mathematical judgment is captured once, as a strict line in the return an archivist or
# investigator already files (as COVERS: is), and pinned here: the card revisions, the deck as it stood, the question
# as raised. Nothing is stored and nothing is written; a card is never edited to register reuse. Silence, a blocked
# read and a search that led nowhere stay unknown. An event is counted once however many returns, retries or
# preservation passes restate it.
REUSE_SCHEMA = "cascade.reuse/1"
REUSE_LINE_RX = re.compile(r"^\s*(DUPLICATE-AVOIDED|USED-AS-STATED|ANSWERED-FROM-DECK|PART):\s*(.+?)\s*$")
REUSE_KW_RX = re.compile(r"^(covered by|scope|at|from|in|did|source|deck|repeat of|by|needs)\b[:\s]*(.*)$", re.I | re.S)
REUSE_REF_RX = re.compile(r"^([A-Za-z0-9][A-Za-z0-9-]*)(?:\s*§+\s*(.+?))?$")
REUSE_COVER = ("same", "broader")
REUSE_NEEDS = ("lemma", "hypothesis", "inference")
REUSE_OUTCOMES = ("duplicate_avoided", "reused_unchanged", "answered_from_deck")
REUSE_DEFAULT_DAYS = 14


def _rnorm(s):
    """A text as compared for identity: case, width, whitespace, markdown emphasis and edge punctuation ignored."""
    s = unicodedata.normalize("NFKC", str(s or "")).casefold().replace("*", "").replace("`", "")
    return re.sub(r"\s+", " ", s).strip(" .;:,\"'“”‘’")


def _qkey(text):
    return hashlib.sha256(_rnorm(text).encode()).hexdigest()[:12]


def _rref(s):
    m = REUSE_REF_RX.match((s or "").strip())
    if not m:
        return None
    raw = (m.group(2) or "").strip()
    # Several sections are separated by ',', '&' or 'and' only where the next item is itself a section reference
    # ('§2, §3', '§§3, 5', '§2 and §3'); a heading's own comma ('4. Where the form fails, hypothesis by hypothesis')
    # does not split it.
    secs = [x.strip().lstrip("§").strip(" .") for x in re.split(r"\s*(?:,|&|\band\b)\s*(?=§|\d)", raw) if x.strip()]
    return {"card": current_id(m.group(1)), "sections": [x for x in secs if x], "raw": raw.lstrip("§").strip(" .")}


def _ref_sections(body, ref):
    """The sections a reference names in this card body: its split items, or, when an item is not found and the whole
    text is one heading (a heading that contains ', 2' or ' and 3'), that heading."""
    secs = ref["sections"]
    if all(_find_section(body, s) for s in secs):
        return secs
    raw = ref.get("raw") or ""
    return [raw] if raw and len(secs) > 1 and _find_section(body, raw) else secs


def _seclabel(h):
    m = re.match(r"^(\d+(?:\.\d+)*)[.\s]", h + " ")
    return m.group(1) if m else h


def _find_section(body, sec):
    """(heading, text) of the section a reference names: '3', '§3', a heading or its start, or 'claim'."""
    secs = sections_of(body)
    s = _rnorm(sec).lstrip("§").strip()
    for h, a, b in secs:
        if _rnorm(h) == s:
            return h, body[a:b]
    m = re.fullmatch(r"(\d+(?:\.\d+)*)", s)
    if m:
        for h, a, b in secs:
            if re.match(rf"^{re.escape(m.group(1))}(?:\.(?!\d)|\s|$)", h):
                return h, body[a:b]
    for h, a, b in secs:
        if s and _rnorm(h).startswith(s):
            return h, body[a:b]
    return None


def parse_reuse_lines(text):
    """The strict lines of a return: [items], [problems]. One line each, fields separated by ' | ':
      DUPLICATE-AVOIDED: <the finding as it would have been filed> | covered by <card> [§<section>] | scope same|broader [| at <commit>] [| from <who>]
      USED-AS-STATED: <card> [§<sections>] | in <card> [§<section>] or return <id> | did <what it did> [| at <commit>]
      ANSWERED-FROM-DECK: <the question as raised> | source brief|return <id>|<card> | deck open|<commit> [| repeat of <question key>]
      PART: <a substantive part> | by <card> [§<section>] [as stated|explained] [| needs lemma|hypothesis|inference: <work that remained>]
      PART: <a substantive part> | needs lemma|hypothesis|inference: <work that remained>
    PART lines directly follow their ANSWERED-FROM-DECK line."""
    items, problems, deck = [], [], None
    for n, raw in enumerate((text or "").splitlines(), 1):
        m = REUSE_LINE_RX.match(raw)
        if not m:
            deck = None
            continue
        kind, rest = m.groups()
        fields = re.split(r"\s+\|\s+", rest)
        kws, errs = {}, []
        for f in fields[1:]:
            k = REUSE_KW_RX.match(f.strip())
            if k:
                kws[k.group(1).lower()] = k.group(2).strip()
            else:
                errs.append(f"unrecognised field {f.strip()[:40]!r}")
        it = {"kind": kind, "line": n, "text": fields[0].strip(), "fields": kws, "errors": errs, "parts": []}
        if kind == "PART":
            if deck is None:
                problems.append({"line": n, "problem": "PART line without an ANSWERED-FROM-DECK line directly above"})
            else:
                deck["parts"].append(it)
            continue
        items.append(it)
        deck = it if kind == "ANSWERED-FROM-DECK" else None
    return items, problems


def _scope_word(s):
    return (s or "").strip().lower().split()[0] if (s or "").strip() else ""


def _check_reuse_item(it):
    """Structural errors of one parsed item (what the line itself must say)."""
    e, f = it["errors"], it["fields"]
    if it["kind"] == "DUPLICATE-AVOIDED":
        if len(it["text"]) < 12:
            e.append("the proposed finding is missing or too short to identify it")
        if not (f.get("covered by") and _rref(f["covered by"])):
            e.append("covered by <card> [§section] is required")
        if not f.get("scope"):
            e.append("scope same|broader is required (a card that states less than was proposed does not cover it)")
    elif it["kind"] == "USED-AS-STATED":
        if not _rref(it["text"]):
            e.append("first field must be the card used: <card> [§sections]")
        if not f.get("in"):
            e.append("in <card §section | return id> is required: where it was used")
    elif it["kind"] == "ANSWERED-FROM-DECK":
        if len(it["text"]) < 12:
            e.append("the question as raised is missing")
        src = f.get("source", "")
        if not (src.lower() == "brief" or re.match(r"^return\s+\S+$", src, re.I) or _rref(src)):
            e.append("source brief | return <id> | <question card> is required")
        if not (f.get("deck", "").lower() == "open" or re.fullmatch(r"[0-9a-f]{7,40}", f.get("deck", ""))):
            e.append("deck open | <memory commit> is required: the deck as it stood when the question was raised")
        if not it["parts"]:
            e.append("at least one PART line is required")
        for p in it["parts"]:
            pf = p["fields"]
            if not (pf.get("by") and _rref(re.sub(r"\s+(as stated|explained)$", "", pf["by"], flags=re.I))) and not pf.get("needs"):
                p["errors"].append("a PART names the card that answered it (by) or what remained (needs)")
            if pf.get("needs") and _scope_word(pf["needs"]).rstrip(":") not in REUSE_NEEDS:
                p["errors"].append("needs lemma|hypothesis|inference: <work that remained>")
    return e


def reuse_lines_report(cid, text):
    """What a return's reuse lines say, checked against the memory as it now stands (returned when a return is
    filed; never refuses it, since a return is never edited: a fixing line goes in a later return and counts once)."""
    items, problems = parse_reuse_lines(text)
    if not items and not problems:
        if COVERS_RE.search(text or ""):          # a preservation pass that named nothing: unknown, not "nothing reused"
            return {"recognized": {}, "problems": [],
                    "note": ("this preservation pass wrote no reuse line. That is recorded as unknown, not as nothing "
                             "reused. If you checked a proposed finding against a card, applied a card as stated, or "
                             "answered a question raised in the commission from cards the deck held, add the line in a "
                             "later return (only for what you checked).")}
        return None
    recs, _ = load_all()
    out = {"recognized": {}, "problems": list(problems)}
    for it in items:
        errs = _check_reuse_item(it)
        refs = []
        if it["kind"] == "DUPLICATE-AVOIDED":
            refs = [it["fields"].get("covered by", "")]
        elif it["kind"] == "USED-AS-STATED":
            refs = [it["text"]]
        elif it["kind"] == "ANSWERED-FROM-DECK":
            refs = [re.sub(r"\s+(as stated|explained)$", "", p["fields"].get("by", ""), flags=re.I)
                    for p in it["parts"] if p["fields"].get("by")]
        for s in refs:
            r = _rref(s)
            if r and r["card"] not in recs:
                errs.append(f"{r['card']} is not a card in the memory")
            elif r:
                for sec in _ref_sections(recs[r["card"]]["body"], r):
                    if not _find_section(recs[r["card"]]["body"], sec):
                        errs.append(f"{r['card']} has no section {sec!r}")
        for p in it["parts"]:
            errs += p["errors"]
        if errs:
            out["problems"].append({"line": it["line"], "kind": it["kind"], "problem": "; ".join(errs)})
        else:
            out["recognized"][it["kind"]] = out["recognized"].get(it["kind"], 0) + 1
    out["note"] = ("Recognized lines are pinned to this return's commit and counted once however often they are "
                   "restated. A line with a problem is not counted; correct it in a later return.")
    return out


# ---- derivation from git
def _rev_in(recs, rid):
    r = recs.get(rid)
    return revision_of(r["fm"], r["body"]) if r else None


def _cite_map(body, rx, self_id):
    """{(section label, cited card): set of cited section numbers}: where a body names another card, read in keys."""
    if not rx:
        return {}
    body, out = rekey_text(body), {}
    for h, a, b in sections_of(body):
        text = body[a:b]
        for m in rx.finditer(text):
            if m.group(1) == self_id:
                continue
            ms = re.match(r"\s*§+\s*([0-9][0-9.,\s§&]*(?:and\s+\d[\d.]*)?)", text[m.end(): m.end() + 40])
            secs = set(re.findall(r"\d+(?:\.\d+)*", ms.group(1))) if ms else set()
            out.setdefault((_seclabel(h), m.group(1)), set()).update(secs)
    return out


def _dep_set(fm):
    out = {}
    for item in fm.get("relations") or []:
        k = _rel_key(item)
        if k and k[0] == "depends_on":
            out[(current_id(k[1]), k[2].get("part") or "")] = k[2].get("note") or ""
    return out


def _use_candidates(commits, recs_now):
    """Evidence of use from commits: depends_on relations and citations that a commit introduced into a card, by the
    commission and participant the writer was bound to. Merged to one candidate per (commission, consumer, target)."""
    rx = _ref_rx(set(recs_now))
    specs = []
    for sha, parent, _at, tr, _s, files in commits:
        if tr.get("op") in ("rekey", "delete") or not files:
            continue
        for st, path in files:
            if st in "AM":
                specs.append(f"{sha}:{path}")
                if parent and st == "M":
                    specs.append(f"{parent}:{path}")
    blobs = _blobs(specs)
    cands = {}
    for sha, parent, at, tr, _s, files in commits:
        if tr.get("op") in ("rekey", "delete"):
            continue
        for st, path in files:
            after = _parse_or_none(blobs.get(f"{sha}:{path}"), path)
            if st not in "AM" or not after:
                continue
            before = _parse_or_none(blobs.get(f"{parent}:{path}"), path) if parent and st == "M" else None
            y = current_id(Path(path).stem)
            new_deps = {k: n for k, n in _dep_set(after[0]).items() if not before or k not in _dep_set(before[0])}
            a_cites = _cite_map(after[1], rx, y)
            b_cites = _cite_map(before[1], rx, y) if before else {}
            hits = []                                   # (target, consumer section, target sections, kind, detail)
            for (x, part), note in new_deps.items():
                ms = re.match(r"\s*§+\s*(\S+?)[\s,.;]", note + " ")
                hits.append((x, ms.group(1) if ms else None, [part] if part else [], "dependency",
                             {"target_part": part or None, "consumer_note": note or None}))
            for (label, x), secs in a_cites.items():
                if (label, x) not in b_cites:
                    hits.append((x, label, sorted(secs), "citation", {}))
            for x, csec, tsecs, kind, detail in hits:
                if x == y or x not in recs_now:
                    continue
                key = (tr.get("commission"), y, x)
                c = cands.setdefault(key, {"commission": tr.get("commission"), "consumer": y, "target": x,
                                           "consumer_sections": set(), "target_sections": set(), "evidence": [],
                                           "commit": sha, "at": at, "participant": tr.get("participant"),
                                           "principal": tr.get("principal"), "op": tr.get("op")})
                if csec:
                    c["consumer_sections"].add(csec)
                c["target_sections"].update(s for s in tsecs if s)
                if not any(e["kind"] == kind and e["commit"] == sha for e in c["evidence"]):
                    c["evidence"].append({"kind": kind, "commit": sha, "at": at, **detail})
    return cands


def _changed_under(x, cid):
    """Commits by `cid` that changed what card x claims (its revision), rekeys excepted."""
    if not cid:
        return []
    paths = record_paths(x)
    shas = git("log", "--format=%H", "--first-parent", "-m", "-E",
               f"--grep=^Cascade-Research-Commission: {re.escape(cid)}$", "--", *paths, check=False).stdout.split()
    out = []
    for c in shas:
        if re.search(r"^Cascade-Research-Op: rekey$", git("log", "-1", "--format=%B", c).stdout, re.M):
            continue
        blobs = _blobs([f"{c}:{p}" for p in paths] + [f"{c}^:{p}" for p in paths])
        new = next((b for p in paths if (b := blobs.get(f"{c}:{p}"))), None)
        old = next((b for p in paths if (b := blobs.get(f"{c}^:{p}"))), None)
        pn, po = _parse_or_none(new, "x"), _parse_or_none(old, "x")
        if pn and (not po or revision_of(*pn) != revision_of(*po)):
            out.append(c)
    return out


def _pin(commit, ref, recs_cache):
    """A card (and the sections named) as it stood at a memory commit."""
    recs = recs_cache.setdefault(commit, load_at_current(commit)[0])
    r = recs.get(ref["card"])
    if not r:
        return {"card": ref["card"], "existed": False}
    secs = []
    for s in _ref_sections(r["body"], ref):
        f = _find_section(r["body"], s)
        secs.append({"ref": s, "heading": f[0] if f else None, "found": bool(f)})
    return {"card": ref["card"], "existed": True, "title": title_of(r["body"]), "revision": revision_of(r["fm"], r["body"]),
            "sections": secs, "commit": commit}


def _bare_commit(spec):
    r = git("rev-parse", "--verify", "-q", f"{spec}^{{commit}}", check=False)
    return r.stdout.strip() if r.returncode == 0 and git("merge-base", "--is-ancestor", r.stdout.strip(), "HEAD", check=False).returncode == 0 else None


def _return_commit(cid, rid):
    """The card-repository commit a return's reuse lines are pinned to: the commit that filed it, as the card
    repository knew it. A separate store keeps that as the card HEAD at filing (or the imported commit)."""
    if CROOT:
        m = _legacy_meta().get(cid, {}).get("returns", {}).get(rid)
        if m and m.get("commit"):
            return m["commit"]
        f = _cdir(cid) / "returns" / f"{rid}.md"
        return (parse(f.read_text(), f.name)[0].get("card_head") or None) if f.exists() else None
    return git("log", "-1", "--format=%H", "--", f"{COMS}/{cid}/returns/{rid}.md", check=False).stdout.strip() or None


def _brief_commit(cid):
    """The card-repository commit at which a commission's brief was filed."""
    if CROOT:
        return _legacy_meta().get(cid, {}).get("brief_commit") or (_cload(cid) or {}).get("card_head")
    return (git("log", "--diff-filter=A", "--format=%H", "--", f"{COMS}/{cid}/COMMISSION.md", check=False).stdout.split()
            or [None])[-1]


def _brief_title(cid):
    try:
        return _cload(cid).get("title")
    except Bad:
        return None


def _line_events(cids, recs_now, problems, unestablished):
    """Judgments filed as lines in returns, verified and pinned. {key: event} for the three line kinds."""
    out, pins = {}, {}
    scanned = with_lines = 0
    for cid in cids:
        for f in _returns(cid):
            fm, body = parse(f.read_text(), f.name)
            scanned += 1
            items, probs = parse_reuse_lines(body)
            for p in probs:
                problems.append({"commission": cid, "return": f.stem, **p})
            if not items:
                continue
            with_lines += 1
            rc = _return_commit(cid, f.stem)
            who = fm.get("participant_id") or re.match(r"^\d{3}-((?:lead|[a-z][a-z-]{1,30}-\d{1,3}))-", f.stem).group(1)
            base = {"commission": cid, "return": f.stem, "participant": who, "filed_at": fm.get("filed_at"),
                    "return_commit": rc}
            for it in items:
                errs = _check_reuse_item(it) + [x for p in it["parts"] for x in p["errors"]]
                if errs:
                    problems.append({**{k: base[k] for k in ("commission", "return")}, "line": it["line"],
                                     "kind": it["kind"], "problem": "; ".join(errs)})
                    continue
                at = it["fields"].get("at")
                pin_at = (_bare_commit(at) if at else rc)
                if not pin_at:
                    problems.append({**{k: base[k] for k in ("commission", "return")}, "line": it["line"],
                                     "kind": it["kind"], "problem": f"at {at}: not a commit of this memory"})
                    continue
                if it["kind"] == "DUPLICATE-AVOIDED":
                    _dup_event(out, base, it, pin_at, pins, unestablished, recs_now)
                elif it["kind"] == "USED-AS-STATED":
                    _used_event(out, base, it, pin_at, pins)
                else:
                    _deck_event(out, base, it, pins, unestablished, problems, recs_now)
    return out, {"returns_scanned": scanned, "returns_with_reuse_lines": with_lines}


def _dup_event(out, base, it, pin_at, pins, unestablished, recs_now):
    ref = _rref(it["fields"]["covered by"])
    scope = _scope_word(it["fields"]["scope"])
    pin = _pin(pin_at, ref, pins)
    why = (None if scope in REUSE_COVER and pin["existed"] and all(s["found"] for s in pin["sections"]) else
           f"scope {scope!r}: a card that states less than was proposed does not cover it" if scope not in REUSE_COVER else
           f"{ref['card']} did not exist at {pin_at[:12]}" if not pin["existed"] else
           "a named section was not found in the card as it stood then")
    if why:
        unestablished.append({"outcome": "duplicate_avoided", "return": base["return"], "commission": base["commission"],
                              "proposed": it["text"], "reason": why})
        return
    recs = pins[pin_at]
    r = recs[ref["card"]]
    covered = (" ".join(_find_section(r["body"], s)[1] for s in _ref_sections(r["body"], ref)) if ref["sections"] else r["body"])
    names = set(re.findall(r"`([^`\s]{3,80})`", it["text"]))
    shared = sorted(n for n in names if n in covered)
    key = ("dup", base["commission"], _qkey(it["text"]))
    ev = out.setdefault(key, {"outcome": "duplicate_avoided", "commission": base["commission"], "proposed": it["text"],
                              "question_key": _qkey(it["text"]), "covered_by": [], "judgments": [], "at": base["filed_at"]})
    if not any(c["card"] == ref["card"] and c["sections"] == ref["sections"] for c in ev["covered_by"]):
        ev["covered_by"].append({"card": ref["card"], "title": pin["title"], "sections": pin["sections"],
                                 "revision_when_judged": pin["revision"], "scope": scope, "judged_at": pin_at,
                                 "revision_now": _rev_in(recs_now, ref["card"]),
                                 "corroboration": {"declarations_named_in_proposal": sorted(names),
                                                   "found_in_covering_text": shared,
                                                   "note": ("every declaration the proposal names is in the covering text" if names and len(shared) == len(names)
                                                            else "judgment only: the proposal names no declaration" if not names
                                                            else "judgment only: some named declarations are not in the covering text")}})
    ev["judgments"].append({k: base[k] for k in ("return", "participant", "filed_at", "return_commit")} | {"from": it["fields"].get("from")})


def _used_event(out, base, it, pin_at, pins):
    ref = _rref(it["text"])
    pin = _pin(pin_at, ref, pins)
    where = it["fields"]["in"]
    wref = _rref(where) if not re.match(r"^return\s", where, re.I) else None
    key = ("use", base["commission"], wref["card"] if wref else None, ref["card"], _rnorm(where) if not wref else "")
    out.setdefault(key, {"outcome": "reused_unchanged", "commission": base["commission"], "consumer": wref["card"] if wref else None,
                         "consumer_sections": wref["sections"] if wref else [], "target": ref["card"],
                         "target_sections": ref["sections"], "evidence": [], "judgments": [], "pin": pin, "pin_commit": pin_at,
                         "used_in": where, "at": base["filed_at"], "commit": pin_at, "participant": base["participant"]})
    ev = out[key]
    ev["evidence"].append({"kind": "applied", "return": base["return"], "commit": base["return_commit"],
                           "did": it["fields"].get("did"), "in": where})
    ev["judgments"].append({k: base[k] for k in ("return", "participant", "filed_at", "return_commit")})


def _deck_event(out, base, it, pins, unestablished, problems, recs_now):
    cid, f = base["commission"], it["fields"]
    deck = _brief_commit(cid) if f["deck"].lower() == "open" else _bare_commit(f["deck"])
    if not deck:
        problems.append({"commission": cid, "return": base["return"], "line": it["line"], "kind": it["kind"],
                         "problem": f"deck {f['deck']}: not a commit of this memory"})
        return
    src = f["source"]
    if src.lower() == "brief":
        if CROOT:               # the brief is written once, at opening: the store's own file is the text as filed
            bf = _cdir(cid) / "COMMISSION.md"
            src_text = bf.read_text() if bf.exists() else ""
        else:
            src_text = git("show", f"{deck}:{COMS}/{cid}/COMMISSION.md", check=False).stdout
        src_label = f"brief of {cid}"
    elif src.lower().startswith("return "):
        p = _cdir(cid) / "returns" / (src.split(None, 1)[1] + ".md")
        src_text, src_label = (parse(p.read_text(), p.name)[1] if p.exists() else ""), src
    else:
        q = _rref(src)
        qr = load_at_current(deck)[0].get(q["card"])      # as the deck stood, read under today's keys (a rekey since is no obstacle)
        src_text, src_label = (qr["body"] if qr else ""), f"question card {q['card']}"
    qtext = re.sub(r"^\s*question\s*:\s*", "", it["text"], flags=re.I)      # the label is not part of the question
    if _rnorm(qtext) not in _rnorm(src_text):
        unestablished.append({"outcome": "answered_from_deck", "return": base["return"], "commission": cid, "question": qtext,
                              "reason": f"the question text was not found in {src_label}; quote it as it was raised"})
        return
    parts, now_recs = [], recs_now
    for p in it["parts"]:
        pf = p["fields"]
        by = re.sub(r"\s+(as stated|explained)$", "", pf.get("by", ""), flags=re.I)
        mode = "as stated" if re.search(r"\bas stated$", pf.get("by", ""), re.I) else "explained"
        need = None
        if pf.get("needs"):
            kind, _, work = pf["needs"].partition(":")
            need = {"kind": _scope_word(kind).rstrip(":"), "work_that_remained": work.strip()}
        part = {"part": p["text"], "mode": mode if by else None, "needs": need}
        if by:
            ref = _rref(by)
            pin_d = _pin(deck, ref, pins)
            rev_now = _rev_in(now_recs, ref["card"])
            part["deck_result"] = {"card": ref["card"], "title": pin_d.get("title"), "sections": pin_d.get("sections", []),
                                   "existed_in_deck_then": pin_d["existed"], "revision_in_deck": pin_d.get("revision"),
                                   "revision_now": rev_now, "unchanged_since_deck": pin_d.get("revision") == rev_now}
            sec_ok = all(s["found"] for s in pin_d.get("sections", []))
            part["status"] = ("not_in_deck_then" if not pin_d["existed"] or not sec_ok else
                              "deck_supplied_work_remained" if need else "answered_from_deck")
        else:
            part["status"] = "work_remained"
        parts.append(part)
    answered = [x for x in parts if x["status"] == "answered_from_deck"]
    status = "complete" if len(answered) == len(parts) else "partial" if any(x["status"] in ("answered_from_deck", "deck_supplied_work_remained") for x in parts) else None
    if status is None:
        unestablished.append({"outcome": "answered_from_deck", "return": base["return"], "commission": cid, "question": qtext,
                              "reason": "no part was answered by a result the deck held then"})
        return
    qk = _qkey(qtext)
    key = ("deck", cid, qk)
    ev = out.setdefault(key, {"outcome": "answered_from_deck", "commission": cid, "question": qtext, "question_key": qk,
                              "question_source": src_label, "repeat_of": f.get("repeat of"), "deck_commit": deck,
                              "parts": parts, "status": status, "judgments": [], "at": base["filed_at"]})
    ev["judgments"].append({"return": base["return"], "participant": base["participant"], "filed_at": base["filed_at"],
                            "return_commit": base["return_commit"], "status": status})
    if ev["judgments"][-1]["return"] != ev["judgments"][0]["return"]:      # a later pass restated it: latest judgment stands
        ev.update(parts=parts, status=status)
    ev["judgments_agree"] = len({j["status"] for j in ev["judgments"]}) == 1


def _canon_cid(v):
    try:
        return _cid({"commission": v})[0]
    except Bad:
        return None


def _consult_index(consults, recs_now):
    """Opens of a card by a commission (the call recorder), blocked reads kept apart: they establish nothing."""
    ok, blocked = {}, []
    for c in consults or []:
        if not isinstance(c, dict) or not isinstance(c.get("id"), str):
            continue
        x = current_id(c["id"])
        if c.get("outcome") == "ok":
            ok.setdefault((_canon_cid(c.get("commission")), x), []).append(c)
        else:
            blocked.append({k: c.get(k) for k in ("at", "tool", "id", "commission", "participant", "outcome")})
    return ok, blocked


def reuse(b):
    """The reuse ledger: which outcomes the memory's own evidence establishes, with the evidence to inspect."""
    f = {k: b.get(k) for k in ("in_commission", "card", "question", "topic", "since", "until", "outcome")}
    limit = b.get("limit") if isinstance(b.get("limit"), int) and 1 <= b["limit"] <= 200 else 10
    internal = b.get("include_internal") is True
    if f["outcome"] not in (None, "all") + REUSE_OUTCOMES:
        raise Bad(f"outcome: one of {', '.join(REUSE_OUTCOMES)}, or all")
    for k in ("since", "until"):
        if f[k] is not None and (not isinstance(f[k], str) or not re.match(r"^\d{4}-\d{2}-\d{2}([T ][\d:.+Z-]*)?$", f[k])):
            raise Bad(f"{k}: an ISO date or time")
    cid = _cid(b, "in_commission")[0] if f["in_commission"] else None
    recs, _ = load_all()
    cards = None
    if f["card"]:
        cards = {current_id(f["card"])}
        if not cards <= set(recs):
            raise Missing(f"card: no card {f['card']}")
    if f["topic"]:
        cards = (cards or set()) | {rid for _s, rid in rank(f["topic"], recs)[:30]}
    since = f["since"] or (None if (cid or cards) else (dt.datetime.now(dt.timezone.utc) - dt.timedelta(days=REUSE_DEFAULT_DAYS)).strftime("%Y-%m-%d"))
    extra = []
    if cid:
        extra += ["-E", f"--grep=^Cascade-Research-Commission: {re.escape(cid)}$"]
    if cards:
        names = sorted({n for c in cards for n in [c] + former_ids(c)})
        extra += ["-G", "|".join(re.escape(n) for n in names)]
    commits = [c for c in _log_commits("HEAD", since, extra) if not f["until"] or c[2][:len(f["until"])] <= f["until"]]
    cands = _use_candidates(commits, recs)
    pins, events, unestablished, problems = {}, [], [], []
    cache = {}
    for (c, y, x), cand in cands.items():
        origin = creator_commission(x)
        internal_use = bool(c) and origin in chain(c)
        if internal_use and not internal:
            continue
        sup = _pin(cand["commit"], {"card": x, "sections": []}, pins)
        if not sup["existed"]:
            continue
        changed = cache.setdefault((x, c), _changed_under(x, c))
        cand.update(outcome="reused_unchanged", consumer_sections=sorted(cand["consumer_sections"]),
                    target_sections=sorted(cand["target_sections"]), judgments=[],
                    pin={"revision_supplied": sup["revision"], "at_commit": cand["commit"]})
        cand["target_origin_commission"] = origin
        cand["from_prior_work"] = not internal_use
        cand["_changed"] = changed
        events.append(cand)
    # explicit applications and the judgment lines
    scope_cids = [cid] if cid else sorted(x.parent.name for x in (CREPO / COMS).glob("*/commission.yaml"))
    lines, scan = _line_events(scope_cids, recs, problems, unestablished)
    for key, ev in lines.items():
        if key[0] == "use":
            twin = next((e for e in events if e["outcome"] == "reused_unchanged" and e["commission"] == ev["commission"]
                         and e["target"] == ev["target"] and (ev["consumer"] is None or e["consumer"] == ev["consumer"])), None)
            if twin:
                twin["evidence"].append(ev["evidence"][0]); twin["judgments"] += ev["judgments"]
                continue
            sup = ev["pin"]
            ev.update(pin={"revision_supplied": sup.get("revision"), "at_commit": ev["pin_commit"]})
            ev["_changed"] = cache.setdefault((ev["target"], ev["commission"]), _changed_under(ev["target"], ev["commission"]))
            ev["from_prior_work"] = creator_commission(ev["target"]) not in chain(ev["commission"]) if ev["commission"] else True
            if not sup.get("existed"):
                unestablished.append({"outcome": "reused_unchanged", "commission": ev["commission"], "target": ev["target"],
                                      "reason": "the card did not exist at the commit pinned"}); continue
        events.append(ev)
    ledger = []
    for e in events:
        if e["outcome"] == "reused_unchanged":
            if not e.get("from_prior_work", True) and not internal:
                continue
            ch = e.pop("_changed", [])
            e["unchanged_by_commission"] = not ch
            e["changed_by_commission_at"] = ch
            e["revision_now"] = _rev_in(recs, e["target"])
            e["supplied_revision_is_current"] = e["pin"]["revision_supplied"] == e["revision_now"]
            e["target_title"] = title_of(recs[e["target"]]["body"]) if e["target"] in recs else None
            e["how_established"] = ("derived: " + " + ".join(sorted({x["kind"] for x in e["evidence"]})) +
                                    (", with a judgment line" if e["judgments"] else ""))
        ledger.append(e)
    ledger.sort(key=lambda e: (str(e.get("at") or ""), e["outcome"]))
    consults, blocked = _consult_index(b.get("consults"), recs)
    for e in ledger:
        if e["outcome"] == "reused_unchanged":
            opens = consults.get((e["commission"], e["target"]), [])
            e["consulted"] = {"opens": len(opens), "first_open": min((o["at"] for o in opens), default=None),
                              "note": "an open establishes that the card was consulted, not that it was used"}
    # filters
    def involves(e, ids):
        s = {e.get("target"), e.get("consumer")}
        s |= {c["card"] for c in e.get("covered_by", [])}
        s |= {p["deck_result"]["card"] for p in e.get("parts", []) if p.get("deck_result")}
        return bool(s & ids)
    sel = ledger
    if f["in_commission"]:
        sel = [e for e in sel if e["commission"] == cid]
    if cards:
        sel = [e for e in sel if involves(e, cards)]
    if f["question"]:
        qn = _rnorm(f["question"])
        sel = [e for e in sel if e.get("question_key") == f["question"] or qn in _rnorm(e.get("question") or e.get("proposed") or "")]
    if f["outcome"] not in (None, "all"):
        sel = [e for e in sel if e["outcome"] == f["outcome"]]
    if f["since"]:
        sel = [e for e in sel if str(e.get("at") or "")[:len(f["since"])] >= f["since"]]
    if f["until"]:
        sel = [e for e in sel if str(e.get("at") or "")[:len(f["until"])] <= f["until"]]
    counts = {"duplicate_avoided": sum(e["outcome"] == "duplicate_avoided" for e in sel),
              "reused_unchanged": sum(e["outcome"] == "reused_unchanged" and e["unchanged_by_commission"] for e in sel),
              "reused_but_changed_by_the_commission": sum(e["outcome"] == "reused_unchanged" and not e["unchanged_by_commission"] for e in sel),
              "answered_from_deck": {"complete": sum(e.get("status") == "complete" for e in sel),
                                     "partial": sum(e.get("status") == "partial" for e in sel)}}
    by_card = _reuse_by_card(sel, recs)
    comms = {}
    for e in sel:
        c = e["commission"]
        if c and c not in comms:
            try:
                lg = commission_log({"commission": c})
                comms[c] = {"title": _brief_title(c), "line_of_work": chain(c)[-1],
                            "produced": {"records_created": lg["records_created"],
                                         "records_revised": sorted({x["record"] for x in lg["events"] if x["op"] == "revise" and x["record"]}),
                                         "writes": len(lg["events"])}}
            except Bad:
                comms[c] = {"title": None}
    for e in sel:
        e["new_work_alongside"] = bool(e["commission"] in comms and (comms[e["commission"]].get("produced") or {}).get("records_created"))
    touched = {(e["commission"], e.get("target")) for e in ledger if e["outcome"] == "reused_unchanged"}
    consulted_only = sorted({(c, x) for (c, x) in consults if c and (not cid or c == cid) and (c, x) not in touched
                             and x not in set((comms.get(c, {}).get("produced") or {}).get("records_created", []))})
    return {"schema": REUSE_SCHEMA, "head": head(), "query": {**{k: v for k, v in f.items() if v}, "include_internal": internal},
            "counts": counts, "examples_shown": min(limit, len(sel)), "events": sel[:limit], "by_card": by_card[:limit],
            "commissions": comms,
            "unknown": {"consulted_without_evidence_of_use": [{"commission": c, "card": x, "opens": len(consults[(c, x)])}
                                                            for c, x in consulted_only][:25],
                        "blocked_reads": {"count": len(blocked), "examples": blocked[:5]},
                        "judgment_lines_with_problems": problems[:25],
                        "judgments_not_established": unestablished[:25],
                        "scan": {"commits_scanned": len(commits), **scan}},
            "reading": ("reused_unchanged is derived: a depends_on relation or a citation in work a commission wrote, "
                        "with the card's revision at that commit, and `unchanged_by_commission` true when the commission "
                        "wrote no revision of the card (the commission may still have produced new mathematics: see "
                        "`commissions[*].produced` and `new_work_alongside`). duplicate_avoided and answered_from_deck "
                        "exist only where a return carries the judgment lines (research_reuse is read-only; see the "
                        "archivist's PRESERVE); each is pinned to the commit it was judged at and counted once. An open "
                        "of a card establishes consultation only; a blocked read, an abandoned search or silence is "
                        "unknown and is not counted either way. Events from before the judgment lines existed show "
                        "only what git and the relations establish.")}


def _reuse_by_card(events, recs):
    """For each card: the different questions it has answered or served as stated, and the revisions that did it.
    A question raised again (the same text) is one question; a commission that continues another is one line of work."""
    cards = {}
    for e in events:
        if e["outcome"] == "reused_unchanged":
            c = cards.setdefault(e["target"], {})
            line = chain(e["commission"])[-1] if e["commission"] else None
            q = c.setdefault(("commission-line", line), {"question": {"kind": "commission", "line_of_work": line,
                             "title": _brief_title(line) if line else None}, "revisions": set(), "occasions": []})
            q["revisions"].add(e["pin"]["revision_supplied"])
            q["occasions"].append({"commission": e["commission"], "consumer": e["consumer"], "unchanged": e["unchanged_by_commission"]})
        elif e["outcome"] == "answered_from_deck":
            for p in e["parts"]:
                if p["status"] == "answered_from_deck" and p["mode"] == "as stated":
                    c = cards.setdefault(p["deck_result"]["card"], {})
                    q = c.setdefault(("question", e["question_key"]), {"question": {"kind": "question", "key": e["question_key"],
                                     "text": e["question"]}, "revisions": set(), "occasions": []})
                    q["revisions"].add(p["deck_result"]["revision_in_deck"])
                    q["occasions"].append({"commission": e["commission"], "part": p["part"], "unchanged_since_deck": p["deck_result"]["unchanged_since_deck"]})
    out = []
    for x, qs in cards.items():
        out.append({"card": x, "title": title_of(recs[x]["body"]) if x in recs else None,
                    "distinct_questions_answered_as_stated": len(qs),
                    "questions": [{**q["question"], "revisions": sorted(q["revisions"]), "times": len(q["occasions"]),
                                   "occasions": q["occasions"]} for q in qs.values()]})
    return sorted(out, key=lambda r: (-r["distinct_questions_answered_as_stated"], r["card"]))


NOTICE_SKIP = ("/commission/status", "/commission/open", "/commission/list", "/commission/transcript", "/status",
               "/schema", "/sync")


def predecessor_notice(cid):
    """Returns of the commission `cid` continues that `cid` has neither read nor taken up (Owner, CE-23 #423.3): a
    successor learns of late returns from any ordinary call that names it, not from a conflict or a poll. In Phase A,
    B and C the predecessor's lead returns (its report, its openings) are for the archivist only and are not listed.
    None when nothing is outstanding. Cheap: one commission file, one returns directory, one reads file."""
    if not CID_RE.fullmatch(cid or ""):
        return None
    try:
        p = (_cload(cid) or {}).get("continues")
        if not p:
            return None
        pc, reads = _cload(p), _reads(p)
    except Exception:  # noqa: BLE001 — a notice never fails the call it rides on
        return None
    narrative_free = cards_only(pc)
    out = []
    for f in _returns(p):
        mm = re.match(r"^\d{3}-((?:lead|[a-z][a-z-]{1,30}-\d{1,3}))-", f.stem)
        if narrative_free and mm and mm.group(1) == "lead":
            continue
        e = reads.get(f.stem) or {}
        if cid in (e.get("read_by") or []) or e.get("taken_up_by"):
            continue
        out.append(f.stem)
    if not out:
        return None
    return {"commission": p, "count": len(out), "returns": out[:10],
            "note": (f"{len(out)} return(s) of {p}, which {cid} continues, are not yet read or taken up by {cid}. "
                     f"Read them with commission_status(\"{p}\", include_text=true); mark them with "
                     f"return_mark(commission=\"{p}\", by_commission=\"{cid}\", taken_up=true) once used.")}


def _with_predecessor_notice(res, cid):
    n = predecessor_notice(cid)
    return dict(res, predecessor_returns=n) if n and isinstance(res, dict) else res


class Handler(BaseHTTPRequestHandler):
    server_version = "cascade-research/1"

    def log_message(self, fmt, *a):
        sys.stderr.write("research %s\n" % (fmt % a))

    def reply(self, code, obj):
        raw = json.dumps(obj, ensure_ascii=False, default=str).encode()
        self.send_response(code); self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(raw))); self.end_headers(); self.wfile.write(raw)

    def handle_one(self, fn):
        try:
            with LOCK:
                self.reply(200, {"ok": True, **fn()})
        except Bad as e:
            self.reply(e.code, {"ok": False, "error": str(e)})
        except Exception as e:  # noqa: BLE001
            traceback.print_exc()
            self.reply(500, {"ok": False, "error": f"internal error: {type(e).__name__}"})

    def atlas_edition(self, b):
        """The edition JSON for a memory commit, built on first request and kept. Its bytes, not a wrapper: a
        permalink returns exactly the file. The layout runs outside the service lock."""
        try:
            with LOCK:
                commit = _atlas_commit(b)
                path = ATLAS_DIR / f"{commit}.json"
                prep = None if path.exists() else _atlas_prepare(commit)
            if prep is not None:
                with _ATLAS_BUILDING:
                    if not path.exists():
                        _atlas_build(prep)
            raw = path.read_bytes()
        except Bad as e:
            return self.reply(e.code, {"ok": False, "error": str(e)})
        except Exception as e:  # noqa: BLE001
            traceback.print_exc()
            return self.reply(500, {"ok": False, "error": f"internal error: {type(e).__name__}"})
        self.send_response(200); self.send_header("Content-Type", "application/json")
        self.send_header("X-Atlas-Commit", commit)
        self.send_header("Content-Length", str(len(raw))); self.end_headers(); self.wfile.write(raw)

    def body(self):
        n = int(self.headers.get("Content-Length") or 0)
        limit = {"/commission/transcript": 60_000_000, "/batch": 2_000_000}.get(self.path, 200_000)
        if n < 0 or n > limit:
            raise Bad("request too large")
        b = json.loads(self.rfile.read(n) or b"{}")
        if not isinstance(b, dict):
            raise Bad("body must be a JSON object")
        return b

    def do_GET(self):
        r = {"/status": status, "/schema": schema}.get(self.path)
        return self.handle_one(r) if r else self.reply(404, {"ok": False, "error": "not found"})

    def do_POST(self):
        try:
            b = self.body()
        except (ValueError, Bad) as e:
            return self.reply(400, {"ok": False, "error": str(e)})
        if self.path == "/atlas/edition":
            return self.atlas_edition(b)
        if self.path == "/atlas/citations":
            try:
                with LOCK:
                    raw = atlas_citations(b)
            except Bad as e:
                return self.reply(e.code, {"ok": False, "error": str(e)})
            except Exception as e:
                traceback.print_exc()
                return self.reply(500, {"ok": False, "error": f"internal error: {type(e).__name__}"})
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(raw)))
            self.end_headers()
            return self.wfile.write(raw)
        former = None
        if self.path in ("/get", "/history", "/grounds") and isinstance(b.get("id"), str) and b["id"] in key_map():
            former, b["id"] = b["id"], key_map()[b["id"]]       # a former name reads its card, and says so
        routes = {
            "/search": lambda: search(b), "/get": lambda: get(b),
            "/on": lambda: on(b.get("concept"), limit=b.get("limit"), depth=b.get("depth") or "orient",
                              offset=b.get("offset") or 0, budget=b.get("budget")),
            "/history": lambda: history(b.get("id", ""), depth=b.get("depth", 2)),
            "/view": lambda: (_discover_view(b) if b.get("name") in ("unlinked", "outrun") else
                              {"name": b.get("name"), "markdown": view(b.get("name"), concept=b.get("concept"),
                                                                       record=b.get("id"))}),
            "/validate": lambda: validate(b), "/create": lambda: create(b), "/batch": lambda: create_batch(b), "/relate": lambda: relate(b),
            "/maintain": lambda: maintain(b), "/rekey": lambda: rekey(b), "/settle": lambda: settle(b), "/review": lambda: review(b),
            "/sync": lambda: remote_sync(push=b.get("push", True)), "/status": status, "/schema": schema,
            "/commission/open": lambda: commission_open(b), "/commission/status": lambda: commission_status(b),
            "/commission/participant": lambda: participant_issue(b), "/commission/handoff": lambda: handoff_post(b),
            "/commission/return": lambda: return_file(b), "/commission/mark": lambda: return_mark(b),
            "/commission/state": lambda: commission_state(b), "/commission/pause": lambda: commission_pause(b),
            "/commission/check": lambda: commission_check(b),
            "/commission/preservation": lambda: commission_preservation(b),
            "/commission/covers": lambda: preservation_covers(b),
            "/commission/transcript": lambda: commission_transcript(b),
            "/by_decl": lambda: by_decl(b), "/exp_units": lambda: exp_units(b),
            "/open_questions": lambda: open_questions(b), "/commission/log": lambda: commission_log(b),
            "/revise": lambda: revise(b), "/grounds": lambda: grounds_report(b),
            "/between": lambda: between(b), "/partners": lambda: partners(b), "/changes": lambda: changes(b),
            "/atlas/card": lambda: atlas_card(b), "/atlas/editions": lambda: {"editions": _atlas_editions(),
                                                                              "head": head()},
            "/reuse": lambda: reuse(b),
            "/commission/list": lambda: {"ids": sorted(x.parent.name for x in (CREPO / COMS).glob("*/commission.yaml"))}}
        if self.path in routes:
            fn = routes[self.path]
            if former:
                fn = (lambda f: lambda: dict(f(), resolved_from={
                    "former_id": former, "id": b["id"],
                    "note": "a former (dated) name of this card; cite it by its key"}))(fn)
            succ = b.get("by_commission") if self.path == "/commission/mark" else b.get("commission")
            if isinstance(succ, str) and self.path not in NOTICE_SKIP:
                fn = (lambda f, s: lambda: _with_predecessor_notice(f(), s))(fn, succ)
            return self.handle_one(fn)
        self.reply(404, {"ok": False, "error": "not found"})


class Server(socketserver.ThreadingMixIn, socketserver.UnixStreamServer):
    daemon_threads = True
    request_queue_size = 128               # a burst of clients after a restart waits instead of getting EAGAIN


def main():
    cmd = sys.argv[1] if len(sys.argv) > 1 else "serve"
    if cmd == "init":
        init_repo(); print(json.dumps(status(), indent=1, default=str)); return
    if cmd == "merge":                                   # Owner-approved merge of a reviewed branch (deploy step 69)
        br = sys.argv[2] if len(sys.argv) > 2 else ""
        if not re.fullmatch(r"pilot/[a-z0-9-]{1,40}", br):
            print("usage: merge pilot/<name>"); sys.exit(2)
        print(json.dumps(remote_sync(push=True)))
        if git("fetch", "-q", "origin", f"+refs/heads/{br}:refs/remotes/origin/{br}", check=False).returncode:
            print(f"no branch {br} on the remote"); sys.exit(1)
        if git("merge-base", "--is-ancestor", f"origin/{br}", "HEAD", check=False).returncode == 0:
            print(f"{br} is already merged"); sys.exit(0)
        before = git("rev-parse", "HEAD").stdout.strip()
        msg = f"Merge {br} (Owner decision, adopted)\n\nCascade-Research-Op: merge\nCascade-Research-Principal: owner"
        r = git("merge", "--no-ff", "--no-commit", f"origin/{br}", check=False)
        clash = [x for x in git("diff", "--name-only", "--diff-filter=U", check=False).stdout.split() if x]
        if r.returncode and (not clash or any(not x.startswith(VIEWS + "/") for x in clash)):
            git("merge", "--abort", check=False)
            print("merge conflict; nothing changed:\n" + (r.stdout + r.stderr)[-2000:]); sys.exit(1)
        recs, perr = load_all()
        errs = validate_all(recs, perr)
        if errs:
            git("merge", "--abort", check=False)
            print("merged set is invalid; nothing changed:\n" + "\n".join(errs[:30])); sys.exit(1)
        for x in clash:                                  # generated views: take ours, then regenerate from the merge
            git("checkout", "--ours", "--", x)
        regenerate_views(recs)
        git("add", "-A", "research")
        git("commit", "-q", "-m", msg)
        if git("rev-parse", "HEAD").stdout.strip() == before:
            print("nothing merged"); sys.exit(1)
        print(json.dumps(remote_sync(push=True)))
        print(f"merged {br}: {len(recs)} records, valid"); sys.exit(0)
    if cmd == "validate":
        errs = validate_all(); print("\n".join(errs) or "valid"); sys.exit(1 if errs else 0)
    if cmd == "sync":
        print(json.dumps(remote_sync(), indent=1)); return
    if not (REPO / ".git").exists():
        sys.exit(f"no record repository at {REPO} (run `init` first)")
    init_commissions()
    ensure_skeleton()                      # FORMAT.md follows the deployed code
    # Read the status before binding: it loads every record, and a bound socket that isn't accepting yet fills its
    # queue, so clients (the deploy's own probe included) got EAGAIN (deploy-20261209T172602Z-5e79aa).
    st = status()
    if os.path.exists(SOCK):
        os.unlink(SOCK)
    srv = Server(SOCK, Handler)
    os.chmod(SOCK, 0o660)                  # group = cascade-researchclient via the unit's Group=
    print(f"cascade-research listening on {SOCK}; {st['records']} records at {st['head']}; "
          f"remote {REMOTE or 'none'} ({BRANCH})", flush=True)
    srv.serve_forever()


if __name__ == "__main__":
    main()

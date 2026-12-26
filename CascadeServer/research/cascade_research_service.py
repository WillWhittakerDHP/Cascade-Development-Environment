#!/usr/bin/env python3
"""Cascade's commission registry: identities, permissions, and the evidence reviews leave.

Runs as cascade-research, sole owner of the registry (a Git repository at $CASCADE_COMMISSIONS_ROOT/repo, on this server
and in its sealed backups alone). Listens on a Unix socket that only the gateway's group can open; it has no TCP
listener. The gateway passes the authenticated principal's name with each request.

A commission is its number, title, brief, state, the commission it continues, its participants and the mathematical
revision it opened on: commissions/<ID>/commission.yaml and COMMISSION.md. The brief is what was asked. It is served
while the commission is open, and not afterwards. Beside them are the reviews of declarations and the first readings.
Every write names an open commission and a participant issued in it (bind()).

Writes are idempotent by request id (journal in requests/, which keeps a fingerprint of what was sent, never the text).
A deleted commission (commission_delete) is in no file here; its request ids are void, so repeating one brings nothing back.
Requests are serialized: one writer.

    cascade_research_service.py            serve
    cascade_research_service.py init       start an empty registry if there is none (deploy step)
"""
from __future__ import annotations

import hashlib, json, os, re, shutil, socketserver, subprocess, sys, threading, time, traceback
from datetime import datetime, timedelta, timezone
from http.server import BaseHTTPRequestHandler
from pathlib import Path

import yaml

ROOT = Path(os.environ.get("CASCADE_RESEARCH_ROOT", "/srv/cascade-research"))
REQ = ROOT / "requests"
SOCK = os.environ.get("CASCADE_RESEARCH_SOCKET", "/run/cascade-research/research.sock")
CROOT = Path(os.environ.get("CASCADE_COMMISSIONS_ROOT") or "/srv/cascade-commissions")
CREPO = CROOT / "repo"
VERSIONS_JSON = Path(os.environ.get("CASCADE_VERSIONS_JSON", "/opt/cascade/src/VERSIONS.json"))
REQ_RE = re.compile(r"^[A-Za-z][A-Za-z0-9._-]{5,63}$")
LOCK = threading.Lock()
SERVICE_SHA256 = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()


class Bad(Exception):
    code = 400


class Conflict(Bad):
    code = 409


class Missing(Bad):
    code = 404


class Unfinished(Bad):
    code = 503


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
    """The convention for a mathematical source tree, the same function the release receipts use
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
    never a CascadeDev commit alone. Taken from the registry's adopted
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


def title_of(body: str) -> str:
    first = body.strip().splitlines()[0] if body.strip() else ""
    return first[2:].strip() if first.startswith("# ") else ""


# ----------------------------------------------------------------------------------------------- identity
# The bank recognizes an earlier use of a case whatever its claim was called then. FORMER is a bare map for that:
# {keys: {former id: id}, cards: [ids], declarations: {id: ["Name@statement digest"]}}. It holds no text, and only the
# bank's checks read it.
FORMER = "legacy/former-ids.json"
CLAIM_ID_RE = re.compile(r"^(?:[a-z0-9]{8}|\d{4}-\d{2}-\d{2}-[a-z0-9-]{1,79})$")


def key_former(b):
    """Every name one claim has had, for any of them: its id, its former ids, and the declarations it became."""
    rid = b.get("id")
    f = CREPO / FORMER
    m = json.loads(f.read_text()) if f.exists() else {}
    keys = m.get("keys") or {}
    cur = keys.get(rid, rid) if isinstance(rid, str) else None
    if not cur or cur not in (m.get("cards") or ()) or not CLAIM_ID_RE.match(cur):
        raise Missing(f"no claim was ever recorded as {str(rid)[:90]!r}")
    return {"id": cur, "former_ids": sorted(o for o, k in keys.items() if k == cur),
            "declarations": list((m.get("declarations") or {}).get(cur) or ())}


def cgit(*args, check=True, input=None):
    env = {"PATH": "/usr/bin:/bin", "HOME": str(ROOT), "GIT_TERMINAL_PROMPT": "0", "LC_ALL": "C.UTF-8"}
    p = subprocess.run(["git", "-C", str(CREPO), "-c", "core.hooksPath=/dev/null", "-c", "core.fsmonitor=false",
                        "-c", "commit.gpgsign=false", *args], env=env, input=input, capture_output=True, text=True,
                       timeout=300)
    if check and p.returncode:
        raise Bad(f"git {args[0]} failed: {(p.stderr or p.stdout).strip()[-500:]}")
    return p


def init_commissions():
    """An empty registry, where there is none."""
    CROOT.mkdir(exist_ok=True); REQ.mkdir(exist_ok=True)
    if (CREPO / ".git").exists():
        return
    (CREPO / COMS).mkdir(parents=True, exist_ok=True)
    cgit("init", "-q", "-b", "main")
    cgit("config", "user.name", "Cascade commission registry"); cgit("config", "user.email", "cascade-research@localhost")
    (CREPO / COMS / ".gitkeep").write_text("")
    (CREPO / REGISTRY).write_text(json.dumps({"schema": "cascade.commission-registry/2", "started_at": now()}, indent=1) + "\n")
    cgit("add", "-A"); cgit("commit", "-q", "-m", "Commission registry: empty")


def _reserved_role_participants():
    """Participants issued before reserved roles were refused: any `owner` or `informal` role carries authority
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
    active, _ = versions()
    states, errors = {}, []
    for f in sorted((CREPO / COMS).glob("*/commission.yaml")):
        try:
            c = yaml.safe_load(f.read_text())
            states[c["state"]] = states.get(c["state"], 0) + 1
            if c["id"] != f.parent.name or c["state"] not in COM_STATES or not c["participants"]:
                raise ValueError("its id, state or participants are wrong")
        except (OSError, ValueError, KeyError, TypeError, yaml.YAMLError) as e:
            errors.append(f"{f.parent.name}: {type(e).__name__}: {e}"[:200])
    return {"service": "cascade-research", "service_sha256": SERVICE_SHA256, "revision": revision_identity(),
            "commissions": {"count": sum(states.values()), "by_state": states, "paused": PAUSE.exists(),
                            "head": cgit("rev-parse", "HEAD", check=False).stdout.strip() or None,
                            "reserved_role_participants": _reserved_role_participants()},
            "evidence": {"reviews": len(_store(DECL_REVIEWS)), "first_readings": len(_store(READINGS))},
            "active_release": active, "valid": not errors, "errors": errors[:30]}


# ----------------------------------------------------------------------------------------------- writes
def idempotent(op, b, fn, passing=()):
    """`passing`: keys of the result that are answered once and not kept."""
    rid = b.get("request_id", "")
    if not REQ_RE.match(rid or ""):
        raise Bad("request_id must be 6-64 characters of [A-Za-z0-9._-], starting with a letter "
                  f"(got {str(rid)[:80]!r})")
    params = {k: v for k, v in b.items() if k not in ("request_id", "principal")}
    fp = hashlib.sha256(canon({"op": op, **params}).encode()).hexdigest()
    REQ.mkdir(exist_ok=True)
    rf = REQ / f"{rid}.json"
    rec = json.loads(rf.read_text()) if rf.exists() else None
    if rec and rec.get("stage") == "void":
        raise Conflict("this request_id is void: what it was for was deleted or never written, and repeating it does nothing. "
                       "A new request takes a new id")
    if rec and rec.get("stage") == "refused":
        rec = None                      # a refused write committed nothing: the id may be retried, corrected
    if rec and rec["fingerprint"] != fp:
        raise Conflict("request_id already used with different parameters; use a new id")
    if rec and rec.get("stage") == "complete":
        return dict(rec["result"], replayed=True)
    if not rec:
        rec = {"request_id": rid, "op": op, "commission": _cid(b)[0], "principal": b.get("principal"), "fingerprint": fp,
               "accepted_at": now(), "stage": "accepted"}
        atomic(rf, json.dumps(rec, indent=1, default=str))
    try:
        result = fn()
    except Bad as e:                    # refusals happen before any commit (writes roll back on refusal)
        rec.update(stage="refused", refused_at=now())
        atomic(rf, json.dumps(rec, indent=1, default=str))
        raise
    rec.update(stage="complete", completed_at=now(), result={k: v for k, v in result.items() if k not in passing})
    atomic(rf, json.dumps(rec, indent=1, default=str))
    return dict(result, replayed=False)


def principal(b):
    p = b.get("principal")
    if not isinstance(p, str) or not p.strip() or len(p) > 120:
        raise Bad("principal missing (the gateway supplies it)")
    return p.strip()


def _text(b, k, n, required=True):
    v = b.get(k)
    if v is None and not required:
        return None
    if isinstance(v, str) and len(v) > n:
        raise Bad(f"{k} is too long ({len(v)} characters; at most {n})")
    if not isinstance(v, str) or not v.strip():
        raise Bad(f"{k} is required (text up to {n} characters)" if required else f"{k} must be text ≤{n}")
    return v.strip()


VERDICTS = ("stands", "narrowed", "fails")


def chain(cid):
    """The commission and every commission it continues: one line of work, never independent of itself."""
    seen, cur = [], cid
    while cur and cur not in seen and (_cdir(cur) / "commission.yaml").exists():
        seen.append(cur)
        cur = (_cload(cur) or {}).get("continues")
    return seen or [cid]


# ---------------------------------------------------------------- reviews of declarations
# Evidence about the mathematics, kept beside the commissions that produced it: one file per
# review, never edited. A review names each declaration it judged with the digests it was read at: its statement, the
# closure of definitions the statement unfolds through, and the glosses of its primitives. The service stores and
# returns them; whether a review still speaks of today's mathematics is for the reader of the current facts to say
# (gateway reviews.py), at the time of reading.
#
# A first reading is a reader's own account of what a statement says, given before any comment, gloss, claim or earlier
# judgment is shown. It is opened, recorded once, and only then is the rest disclosed.
DECL_REVIEWS = "declaration-reviews"
APPLICATION_RE = re.compile(r"^app-[0-9a-f]{16}$")
READINGS = "first-readings"
DECL_RE = re.compile(r"^\S{1,400}$")
DIGEST_RE = re.compile(r"^[0-9a-f]{16,64}$")
_DECL_CACHE = {}


def _digests(d):
    if not isinstance(d, dict) or not isinstance(d.get("name"), str) or not DECL_RE.match(d["name"]):
        raise Bad("declarations: each {name, statement, closure, gloss}")
    for k in ("statement", "closure", "gloss"):
        v = d.get(k)
        if not (v is None and k == "gloss") and not (isinstance(v, str) and DIGEST_RE.match(v)):
            raise Bad(f"declarations: {d['name']}: {k} is a digest from the facts")
    return {k: d.get(k) for k in ("name", "statement", "closure", "gloss")}


def _store(folder):
    """The files of one store, parsed once per directory state."""
    d = CREPO / folder
    files = sorted(d.glob("*.md")) if d.exists() else []
    ident = tuple((f.name, f.stat().st_mtime_ns) for f in files)
    hit = _DECL_CACHE.get(folder)
    if hit and hit[0] == ident:
        return hit[1]
    rows = []
    for f in files:
        fm, body = parse(f.read_text(), f.name)
        rows.append(dict(fm, id=f.stem, text=body.strip()))
    _DECL_CACHE[folder] = (ident, rows)
    return rows


def _write_evidence(folder, name, meta, text, op, title, cid, who):
    d = CREPO / folder
    d.mkdir(parents=True, exist_ok=True)
    f = d / f"{name}.md"
    atomic(f, f"---\n{yaml.safe_dump(meta, sort_keys=False, allow_unicode=True)}---\n\n{text.strip()}\n")
    cgit("add", "-A", folder)
    return _ccommit(cid, op, title, who)


HELD = CROOT / "held-claims"         # what an open first reading's statement is meant to say, until it is recorded: never committed


def open_reading(cid, part):
    """The first reading this participant has open, or None. One at a time."""
    return next((r for r in _store(READINGS) if r["commission"] == cid and r["participant_id"] == part
                 and not r.get("recorded_at")), None)


def reading_state(b):
    """Whether a participant has an unrecorded first reading (the gateway asks before it answers anything else)."""
    cid, _ = _cid(b)
    r = open_reading(cid, b.get("participant_id"))
    return {"open": {k: r[k] for k in ("id", "declaration", "opened_at")} if r else None}


def reading_open(b):
    """Open a first reading. `claim` (what the statement is meant to say) and the digests are held until it is
    recorded. The lead opens it for the reader (`reader`), so the reader is never shown the rest first."""
    who, bound = principal(b), bind(b, "review")
    decl = _digests(b.get("declaration"))
    reader = b.get("reader") or bound["participant_id"]
    claim = _text(b, "claim", 8000, required=False)
    source = _text(b, "claim_source", 300, required=False)

    def do():
        _paused()
        c = _cload(bound["commission"])
        part = _participant(c, {"participant_id": reader, **{k: b[k] for k in ("principal",)}})
        if part != bound["participant_id"] and bound["participant_id"] not in ("lead", "owner"):
            raise Bad("reader: only the lead opens a first reading for someone else")
        if (r := open_reading(c["id"], part)) is not None:
            raise Bad(f"{part} already has an unrecorded first reading ({r['id']}); it is recorded before another opens")
        n = 1 + sum(1 for r in _store(READINGS) if r["commission"] == c["id"] and r["participant_id"] == part)
        name = f"{c['id']}-{part}-{n:02d}"
        meta = {"declaration": decl["name"], "digests": decl, "commission": c["id"], "participant_id": part,
                "opened_by": bound["participant_id"], "opened_at": now(), "claim_source": source,
                "revision": b.get("revision"), "foundation_build": b.get("foundation_build")}
        if claim:
            HELD.mkdir(exist_ok=True, mode=0o700)
            atomic(HELD / name, claim)
            meta["claim_sha256"] = hashlib.sha256(claim.encode()).hexdigest()
        return {"reading": name, "declaration": decl["name"], "participant_id": part,
                **_write_evidence(READINGS, name, meta, "", "reading_open", f"{part}: {decl['name']}"[:120], c["id"], who)}
    return idempotent("reading_open", b, do)


def reading_record(b):
    """Record that the reader gave an account, by its digest; from here on the rest is disclosed. It is written once."""
    who, bound = principal(b), bind(b, "review")
    digest = b.get("account_sha256")
    if not isinstance(digest, str) or not re.fullmatch(r"[0-9a-f]{64}", digest):
        raise Bad("account_sha256: the digest of the reader's account")

    def do():
        _paused()
        r = open_reading(bound["commission"], bound["participant_id"])
        if r is None:
            raise Bad("no first reading is open for this participant")
        held = HELD / r["id"]
        claim = held.read_text() if held.exists() else r.get("claim")
        meta = {k: v for k, v in r.items() if k not in ("id", "text", "claim")}
        meta.update(recorded_at=now(), recorded_by=who, account_sha256=digest)
        if claim:
            meta["claim_sha256"] = hashlib.sha256(claim.encode()).hexdigest()
        out = {"reading": r["id"], "declaration": r["declaration"], "digests": r["digests"], "claim": claim,
               "claim_source": r.get("claim_source"),
               **_write_evidence(READINGS, r["id"], meta, "", "reading_record",
                                 f"{bound['participant_id']}: {r['declaration']}"[:120], bound["commission"], who)}
        held.unlink(missing_ok=True)
        return out
    return idempotent("reading_record", b, do, passing=("claim",))


def _isolated(cid):
    """Is this a Phase C commission's own evidence, to be kept from production? A trial's always; a live one's until
    it is stopped, when its judgments are ordinary evidence about the statements they name."""
    if not isinstance(cid, str) or not re.fullmatch(r"C\d{3}|CT-\d{2,3}", cid):
        return False
    return cid.startswith("CT-") or _cload(cid).get("state") == "open"


def _evidence_for(viewer, rows, when):
    """The reviews or readings one reader may see. A Phase C commission works on a revision: it sees what production
    held when it opened, and its own line's. Everyone else sees production's, never an isolated one's."""
    cid = viewer if isinstance(viewer, str) and re.fullmatch(r"C\d{3}|CT-\d{2,3}", viewer) else None
    if cid is None or not (_cdir(cid) / "commission.yaml").exists():
        return [r for r in rows if not _isolated(r["commission"])]
    line, since = chain(cid), str(_cload(cid)["opened_at"])
    return [r for r in rows if r["commission"] in line
            or not _isolated(r["commission"]) and str(r.get(when) or "") <= since]


def decl_review(b):
    """File a judgment of one or more declarations at the digests given. The gateway has just compared those digests
    with the current facts; they are what the review speaks of for good."""
    who, bound = principal(b), bind(b, "review")
    verdict = b.get("verdict")
    if verdict not in VERDICTS:
        raise Bad(f"verdict: one of {VERDICTS} (narrowed: it stands at a narrower scope, given in `scope`)")
    # what the gateway has checked against the corpus; a judgment is a verdict, its grounds and its scope, no commentary
    scope, grounds = b.get("scope"), b.get("grounds")
    if verdict == "narrowed" and not scope:
        raise Bad("scope: what a narrowed statement stands at, as hypotheses or declaration names")
    if scope is not None and not (isinstance(scope, list) and len(scope) <= 20 and all(isinstance(x, str) and 0 < len(x) <= 300 for x in scope)):
        raise Bad("scope: a list of hypotheses or declaration names")
    if grounds is not None and not (isinstance(grounds, list) and len(grounds) <= 10 and all(
            isinstance(g, dict) and set(g) == {"kind", "name"} and all(isinstance(x, str) and 0 < len(x) <= 300 for x in g.values()) for g in grounds)):
        raise Bad("grounds: up to 10 of {kind, name}")
    if verdict != "stands" and not grounds:
        raise Bad(f"grounds: a {verdict} verdict names what it rests on")
    checked = b.get("checked")                              # the gateway's mark that it looked grounds and scope up
    if checked is not None and not (isinstance(checked, str) and re.fullmatch(r"[0-9a-f]{64}", checked)):
        raise Bad("checked: a digest")
    text = b.get("source_text")                             # the digest of the publication's text it was compared with, if the Library holds it
    if text is not None and not (isinstance(text, str) and re.fullmatch(r"[0-9a-f]{64}", text)):
        raise Bad("source_text: a digest")
    record = b.get("source_record")                         # the digest of what the Library's record said the publication is
    if record is not None and not (isinstance(record, str) and re.fullmatch(r"[0-9a-f]{64}", record)):
        raise Bad("source_record: a digest")
    app = b.get("application")
    if app is not None and not (isinstance(app, str) and APPLICATION_RE.match(app)):
        raise Bad("application: the id of an application in the case bank (app-…)")
    rows = b.get("declarations")
    if not isinstance(rows, list) or not 1 <= len(rows) <= 40:
        raise Bad("declarations: 1 to 40")
    decls = [_digests(d) for d in rows]
    if len({d["name"] for d in decls}) != len(decls):
        raise Bad("declarations: each named once")
    answers = b.get("answers") or []
    if not isinstance(answers, list) or not all(isinstance(x, str) for x in answers):
        raise Bad("answers: ids of earlier reviews this one answers")

    def do():
        _paused()
        have = {r["id"]: r for r in _store(DECL_REVIEWS)}
        seen = {r["id"] for r in _evidence_for(bound["commission"], have.values(), "filed_at")}
        for x in answers:
            if x in have and x not in seen:
                raise Bad(f"answers: review {x} is not one this commission can see")
            if x not in have:
                raise Bad(f"answers: there is no review {x}")
            if have[x].get("application") != app:
                raise Bad(f"answers: review {x} is not about " + (f"application {app}" if app else "a declaration alone"))
            if have[x]["commission"] == bound["commission"] and have[x]["participant_id"] == bound["participant_id"]:
                continue
            if not {d["name"] for d in have[x]["declarations"]} & {d["name"] for d in decls} and \
                    not {d["closure"] for d in have[x]["declarations"]} & {d["closure"] for d in decls}:
                raise Bad(f"answers: review {x} is about other declarations")
        n = 1 + max([int(r["id"].split("-")[0]) for r in have.values()] or [0])
        name = f"{n:05d}-{bound['commission']}-{bound['participant_id']}"
        readings = [r["id"] for r in _store(READINGS) if r["commission"] == bound["commission"] and r.get("recorded_at")
                    and r["participant_id"] == bound["participant_id"] and r["declaration"] in {d["name"] for d in decls}]
        meta = {"declarations": decls, "application": app, "verdict": verdict, "scope": scope, "grounds": grounds, "checked": checked, "commission": bound["commission"],
                "participant_id": bound["participant_id"], "line": bound.get("line"), "filed_at": now(), "filed_by": who,
                "claim_source": _text(b, "claim_source", 300, required=False), "source_text": text, "source_record": record, "answers": answers,
                "first_readings": readings, "revision": b.get("revision"), "foundation_build": b.get("foundation_build"),
                **({"older_scope": True} if b.get("older_scope") else {})}
        return {"review_id": name, "verdict": verdict, "declarations": decls, **({"application": app} if app else {}),
                **_write_evidence(DECL_REVIEWS, name, {k: v for k, v in meta.items() if v not in (None, [])}, "",
                                  "decl_review", f"{verdict}: {app or decls[0]['name']}"[:120], bound["commission"], who)}
    return idempotent("decl_review", b, do)


def wordless(r):
    return {k: v for k, v in r.items() if k not in ("text", "claim")}


def decl_reviews(b):
    """Every review that names one of `names`, or judged one of the statements with a closure in `closures` under
    another name; with who answered it. Recorded first readings of them too. A review of an application judges what
    was concluded from a case, not the declaration, and the bank decides who may see that: it is not listed here."""
    names, closures = set(b.get("names") or ()), set(b.get("closures") or ())
    rows = [r for r in _evidence_for(b.get("viewer"), _store(DECL_REVIEWS), "filed_at") if not r.get("application")]
    answered = {}
    for r in rows:
        for x in r.get("answers") or ():
            answered.setdefault(x, []).append(r["id"])
    hit = lambda d: d["name"] in names or d["closure"] in closures
    out = [dict(r, answered_by=answered.get(r["id"], [])) for r in rows
           if b.get("all") or any(hit(d) for d in r["declarations"])]
    seen = [r for r in _evidence_for(b.get("viewer"), _store(READINGS), "recorded_at") if r.get("recorded_at") and (b.get("all") or hit(r["digests"]))]
    return {"reviews": [wordless(r) for r in out], "first_readings": [wordless(r) for r in seen]}


def application_reviews(b):
    """For each application {id, commission} the bank has just shown the caller: its commission's line of work, and
    the reviews naming it, each marked independent or not. Independence runs both ways along a line: a commission
    that continues the applying one is no more outside it than one it continues."""
    apps = b.get("applications")
    if not isinstance(apps, list) or len(apps) > 100 or not all(
            isinstance(a, dict) and isinstance(a.get("id"), str) and isinstance(a.get("commission"), str) for a in apps):
        raise Bad("applications: up to 100 of {id, commission}")
    rows = [r for r in _evidence_for(b.get("viewer"), _store(DECL_REVIEWS), "filed_at") if r.get("application")]
    out = {}
    for a in apps:
        cid = _cid(a)[0]
        line, mine = chain(cid), [r for r in rows if r["application"] == a["id"]]
        own = set(line) | {r["commission"] for r in mine if cid in chain(r["commission"])}
        ids = {r["id"] for r in independent_of(mine, own)}
        out[a["id"]] = {"line": line, "reviews": [dict(wordless(r), independent=r["id"] in ids) for r in mine]}
    return {"applications": out}


def decl_cites():
    """What reviews and recorded first readings stand on, {"name", "closure"} and nothing else: for the integration check."""
    out = {(d["name"], d["closure"]) for r in _store(DECL_REVIEWS) for d in r["declarations"]}
    out |= {(r["digests"]["name"], r["digests"]["closure"]) for r in _store(READINGS) if r.get("recorded_at")}
    return {"citations": [{"name": n, "closure": c} for n, c in sorted(out)]}


def independent_of(reviews, own):
    """The reviews that come from outside one line of work: the only ones that count as independent examination."""
    return [r for r in reviews if r.get("commission") not in own]


# ----------------------------------------------------------------------------------------------- commissions
COMS, REGISTRY = "commissions", "REGISTRY.json"
# A001, B001: a phase and a three-digit index. Historical identifiers keep working: B3-A14 (also written B3-A-14), CE-01
# (engineering; no phase skill), RR-13 (recovery). C001 is a Phase C consolidation, and CT-01 a trial of that route,
# numbered apart so that a trial never takes a live C number.
CID_RE = re.compile(r"^(?:B(\d{1,2})-([AB])-?(\d{2,3})|(CE|CT|RR)-?(\d{2,3})|([ABC])(\d{3}))$")
ROLE_RE = re.compile(r"^[a-z][a-z-]{1,30}$")
RESERVED_ROLES = {"lead", "owner", "informal"}      # roles with authority of their own: never issued as a specialist
PART_RE = re.compile(r"^(?:lead|[a-z][a-z-]{1,30}-\d{1,3})$")

PHASE_SKILL = {"A": "phase-a-investigator", "B": "phase-b-synthesizer", "C": "phase-c-consolidator", "E": None}
COM_STATES = ("open", "stopped", "closed")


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


PAUSE = CROOT / "commissions-paused"      # maintenance: mutations wait, reads and bindings go on


def _paused():
    """Maintenance holds the registry still: a mutation is refused, commits nothing, and is retried with its request id."""
    if PAUSE.exists():
        raise Bad("commission writes are paused for a moment for maintenance "
                  f"({PAUSE.read_text().strip()[:200] or 'no reason given'}); retry the same request id shortly")
    if DELETING.exists():
        raise Bad("a deletion has begun and cannot finish (the service's log says why); nothing else is written before it "
                  "does. Each call tries it again")


def _cload(cid):
    f = _cdir(cid) / "commission.yaml"
    if not f.exists():
        raise Missing(f"commission {cid} is not open in the commission registry (commission_open first)")
    return yaml.safe_load(f.read_text())


FREE = {"A": 3, "B": 3, "C": 3, "CE-": 2, "CT-": 2, "RR-": 2}      # a series, and the digits its numbers have


def commission_list(b):
    """The open commissions, and the next free number of each series."""
    ids = sorted(f.parent.name for f in (CREPO / COMS).glob("*/commission.yaml"))
    used = {k: [int(m[1]) for i in ids if (m := re.fullmatch(re.escape(k) + r"(\d+)", i))] for k in FREE}
    return {"open": [{"id": c["id"], "title": c.get("title")} for c in map(_cload, ids) if c["state"] == "open"],
            "next": {k.rstrip("-"): f"{k}{max(used[k], default=0) + 1:0{n}d}" for k, n in FREE.items()}}


def _csave(c):
    d = _cdir(c["id"]); d.mkdir(parents=True, exist_ok=True)
    atomic(d / "commission.yaml", yaml.safe_dump(c, sort_keys=False, allow_unicode=True))


def _ccommit(cid, op, title, who):
    cgit("add", "-A", COMS)
    if cgit("diff", "--cached", "--quiet", check=False).returncode == 0:
        return {"committed": False}
    cgit("-c", f"user.name={who} via the commission registry", "-c", "user.email=cascade-research@users.noreply.github.com",
         "commit", "-q", "-m", f"commission {op}: {cid} — {title}"[:200] +
         f"\n\nCascade-Research-Op: commission_{op}\nCascade-Research-Commission: {cid}\nCascade-Research-Principal: {who}")
    return {"committed": True, "commit": cgit("rev-parse", "HEAD").stdout.strip()}


def _writable(c):
    if c["state"] != "open":
        raise Bad(f"commission {c['id']} is {c['state']}: nothing new starts under it; open a commission that continues "
                  "it")


def _participant(c, b, k="participant_id"):
    v = b.get(k)
    if not isinstance(v, str) or not PART_RE.match(v):
        raise Bad(f"{k}: an issued participant id such as lead or critic-2 (got {v!r:.60}); a lead issues one with "
                  "participant_issue")
    if v not in {p["id"] for p in c["participants"]}:
        raise Bad(f"{k}: {v} was not issued in commission {c['id']}")
    if c["id"].startswith("RR-"):
        assigned = next(p["principal"] for p in c["participants"] if p["id"] == v)
        if assigned != principal(b):
            raise Bad("recovery participant belongs to a different authenticated principal")
    return v


# Writes that need no commission: they are stamped with the authenticated connection, the time and an optional one-line
# context. Writes whose integrity depends on independence (bank evidence, reviews, conclusions, publishing) need one.
INFORMAL_OPS = {"workspace_create", "file_write", "file_edit", "workspace_sync", "workspace_retire",
                "bank_open", "bank_find", "bank_applications", "bank_note", "bank_add", "bank_flag", "bank_casebook", "bank_survey",
                "library_register:source"}


def bind(b, op):
    """Commissioned writes name an open commission and a participant issued in it. A stopped commission refuses its
    lead's calls; specialists already running finish their work. A closed commission refuses everything. The Owner's
    own connection may write as participant `owner` under any open commission. "Already running" ends FINISH after the
    stop: a specialist's id is the caller's own statement, so it does not go on opening the commission's work.
    Without a commission, an op in INFORMAL_OPS is an informal write: binding role `informal`, provenance from the
    connection. Returns the binding: commission (None if informal), participant, role and the commission's state.
    Participants are issued only while a commission is open, so one named here under a stopped one was issued before."""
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
                  "or the lead): bank evidence, reviews, conclusions and publishing belong to a commission. "
                  "Exploratory work doesn't need one")
    cid, _ = _cid(b)
    c = _cload(cid)
    if b.get("participant_id") in (None, ""):
        raise Bad("participant_id: required on every call that writes: lead, or the id the lead issued you with "
                  "participant_issue (e.g. critic-2)")
    if b.get("participant_id") == "owner":
        if b.get("owner") is not True:          # the gateway asserts it from the connection
            raise Bad("participant_id owner: only the Owner's own connection (issued with --owner) writes as owner")
        part, role = "owner", "owner"
    else:
        part = _participant(c, b)
        participant = next(p for p in c["participants"] if p["id"] == part)
        role = participant["role"]
    if c["state"] == "closed" or c["state"] == "stopped" and _since(c.get("stopped_at")) > FINISH:
        raise Bad(f"commission {cid} is {c['state']}; nothing more can be written under it")
    if c["state"] == "stopped" and part == "lead":
        raise Bad(f"commission {cid} is stopped: its lead writes nothing more under it. Specialists already running "
                  "finish; anything new belongs to a commission that continues it")
    # `line`: this commission and every commission it continues (the bank scopes draw exclusions to it)
    issued = next((p["issued_at"] for p in c["participants"] if p["id"] == part), None)
    return {"commission": cid, "participant_id": part, "role": role, "state": c["state"], "line": chain(cid),
            "stopped_at": c.get("stopped_at") if c["state"] == "stopped" else None, "issued_at": issued}


def commission_check(b):
    """The gateway's check before a bank, library or workspace write, or before a call that reads a commission's own work
    (`read_own`): then also the revisions it was given to read, which a running specialist of a stopped one still needs."""
    op = b.get("op")
    if not isinstance(op, str) or not re.match(r"^[a-z_]{2,40}(?::[a-z_]{2,20})?$", op):
        raise Bad("op: the operation being checked")
    res = bind(b, op)
    if op == "read_own" and res["commission"]:
        res["revisions"] = _cload(res["commission"]).get("revisions", [])
    return res


FINISH = timedelta(days=1)                   # how long the running specialists of a stopped commission have to finish


def _since(at):
    return datetime.now(timezone.utc) - datetime.strptime(at, "%Y-%m-%dT%H:%M:%S%z") if at else FINISH * 2


def _revisions(b):
    v = b.get("revisions")
    if v is not None and not (isinstance(v, list) and len(v) <= 20 and all(isinstance(x, str) and re.fullmatch(r"[0-9a-f]{40}", x) for x in v)):
        raise Bad("revisions: a list of up to 20 full commits of main that the commission may read beside the corpus")
    return v


def _commissioner(b, cid, what):
    """Who gives a commission its brief: the gateway says so, from the participant the call declares or from the
    connection. The lead of an engineering commission restates its own."""
    if not (b.get("commissioner") is True or cid.startswith("CE-") and b.get("participant_id") in (None, "lead")):
        raise Bad(f"{what} the commissioner: participant_id \"owner\", or a commissioning connection. The lead and the "
                  "specialists of a commission do not; what else needs asking is a new commission")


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
    revision = b.get("corpus_revision")            # Phase C on one revision of the Lean corpus: only its record is here
    if revision is not None and not (phase_c and re.fullmatch(r"[0-9a-f]{40}", str(revision))):
        raise Bad("corpus_revision: a full commit, for a Phase C commission")
    if phase_c and not revision:
        raise Bad(f"commission {cid} is Phase C: it opens on a corpus revision (store=\"corpus:<commit>\")")
    revisions = _revisions(b)

    def run():
        _paused()
        if (_cdir(cid) / "commission.yaml").exists():
            raise Conflict(f"commission {cid} is already open in the commission registry")
        book, phase = ((None, m.group(6)) if m.group(6) else
                       (None, {"CE": "E", "CT": "C", "RR": None}[m.group(4)]) if m.group(4) else (int(m.group(1)), m.group(2)))
        c = {"id": cid, "book": book, "phase": phase, "phase_skill": PHASE_SKILL.get(phase), "title": title,
             "state": "open", "continues": cont, "opened_by": who, "opened_at": now(),
             "participants": [{"id": "lead", "role": "lead", "issued_at": now(), "issued_by": who}]}
        c["revision"] = _revision_stamp()
        if cid.startswith("CT-"):
            c["kind"] = "trial"
        if revision:
            c["corpus_revision"] = revision
        if revisions:
            c["revisions"] = revisions
        if cid.startswith("RR-"):
            c["kind"] = "retrospective-recovery"
            c["participants"][0]["principal"] = who
        _csave(c)
        atomic(_cdir(cid) / "COMMISSION.md", text.rstrip() + "\n")
        return {"commission": cid, "phase": phase, "phase_skill": PHASE_SKILL.get(phase), "continues": cont,
                **_ccommit(cid, "open", title, who)}
    return idempotent("commission_open", b, run)


def commission_amend(b):
    """Replace the brief of an open commission, and the revisions it may read where they are given."""
    who = principal(b)
    cid, _ = _cid(b)
    text, revisions = _text(b, "text", 60000), _revisions(b)
    _commissioner(b, cid, "a brief is amended by")

    def run():
        _paused()
        c = _cload(cid)
        if c["state"] != "open":
            raise Bad(f"commission {cid} is {c['state']}: only an open commission's brief is amended")
        if revisions is not None:
            _csave(dict(c, revisions=revisions))
        atomic(_cdir(cid) / "COMMISSION.md", text.rstrip() + "\n")
        return {"commission": cid, "state": "open", **_ccommit(cid, "amend", c.get("title") or cid, who)}
    return idempotent("commission_amend", b, run)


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
        c = _cload(cid); _writable(c)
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
                                  **({"principal": assigned} if recovery else {})})
        _csave(c)
        return {"commission": cid, "participant_id": pid, **_ccommit(cid, "participant", pid, who)}
    return idempotent("participant_issue", b, run)


SHOWN = ("id", "title", "phase", "phase_skill", "kind", "state", "continues", "opened_at", "corpus_revision", "revisions", "revision")


def commission_status(b):
    """An open commission: its record, its brief, and its participants with any first reading each has not recorded
    yet. Any other is its number and its state: its brief stays here, for its lead if it is reopened."""
    cid, _ = _cid(b)
    c = _cload(cid)
    if c["state"] != "open":
        return {"commission": {"id": cid, "state": c["state"]}}
    f = _cdir(cid) / "COMMISSION.md"
    return {"commission": {k: c[k] for k in SHOWN if c.get(k) is not None},
            "brief": f.read_text(encoding="utf-8") if f.exists() else None,
            "participants": [{"id": p["id"], "role": p["role"], "issued_at": p.get("issued_at"),
                              **({"first_reading_open": True} if open_reading(cid, p["id"]) else {})} for p in c["participants"]]}


def commission_pause(b):
    """Hold commission mutations still for maintenance. Only a deploy step calls it, on the server's own socket: the
    gateway forwards no such path. The service lock means every mutation already running has finished when this returns."""
    who = principal(b)
    if not who.startswith("cutover:"):
        raise Bad("only a deploy step pauses commission writes")
    if b.get("on") is True:
        atomic(PAUSE, f"{who} {now()} {str(b.get('reason') or 'maintenance')[:120]}\n")
    elif b.get("on") is False:
        PAUSE.unlink(missing_ok=True)
    else:
        raise Bad("on: true or false")
    return {"paused": PAUSE.exists(), "commissions_head": cgit("rev-parse", "HEAD", check=False).stdout.strip() or None}


def commission_state(b):
    """stop: the ordinary end of a commission; specialists already running finish. close: nothing more is written under
    it, for exceptional cases. Leads and successors administer both. open: the commissioner alone, and one that the
    Owner's own connection closed only the Owner; the answer carries the brief kept here; where none is (a
    commission stopped before the registry was renewed), `text` gives one, and without it nothing changes. One that is
    already so stays as it is, with the time it has: only the Owner's close still marks a closed one as the Owner's."""
    who = principal(b)
    cid, _ = _cid(b)
    to = b.get("state")
    if to not in COM_STATES:
        raise Bad("state: open, stopped or closed")
    text, f = _text(b, "text", 60000, required=False), _cdir(cid) / "COMMISSION.md"
    if text and to != "open":
        raise Bad("text: a brief is given only to reopen a commission")
    if to == "open":
        _commissioner(b, cid, "a commission is reopened by")

    def run():
        _paused()
        c = _cload(cid)
        if cid.startswith("RR-") and to != "stopped" and who != c["opened_by"] and not b.get("owner"):
            # Stopping is the ordinary end and anyone administering the line of work may do it (Owner, 19 Dec 2026);
            # reopening or closing a recovery investigation stays with its lead or the Owner.
            raise Bad("only the recovery lead or owner reopens or closes the investigation")
        if c["state"] == "closed" and to != "closed" and c.get("closed_owner") and not b.get("owner"):
            raise Bad("this commission was closed by the Owner's own connection; only the Owner reopens it")
        if c["state"] == "closed" and to == "stopped":
            raise Bad(f"commission {cid} is closed: it leaves that only by being reopened")
        if to == "open" and not f.exists():
            if not text:
                raise Bad(f"the brief of commission {cid} is not held: it was {c['state']} before the registry was renewed. "
                          "Reopen it with a brief, commission_close(commission, reopen=true, text=…), or open a new "
                          "commission. Nothing was changed")
            atomic(f, text.rstrip() + "\n")
        elif text:
            raise Bad(f"text: the brief of commission {cid} is held and comes back with it; leave text out "
                      "(commission_amend changes the brief of an open one)")
        if c["state"] == to and not (to == "closed" and b.get("owner")):
            return {"commission": cid, "state": to}
        c.update(state=to, **{f"{to}_at": now(), f"{to}_by": who})
        if to == "closed":
            c["closed_owner"] = bool(b.get("owner"))
        _csave(c)
        return {"commission": cid, "state": to, **_ccommit(cid, to, c.get("title") or cid, who)}
    res = idempotent("commission_state", b, run)
    if to == "open" and f.exists() and _cload(cid)["state"] == "open":       # the brief is not kept in the request log
        res = {**res, "brief": f.read_text(encoding="utf-8")}
    return res


# ----------------------------------------------------------------------------------------------- deletion
# A deletion removes a commission's directory, its held claims and the use of its request ids. What was committed stays in
# this repository's Git history, and in the sealed backups. Nothing that depends on a commission goes with it: a deletion is
# refused while anything does. It is written down in DELETING before anything is removed, and every step can be repeated:
# whatever interrupts it, the next call or start of the service carries it to its end, once any maintenance is over.
#
# The number is as free as one never used: nothing refers to it any more, and a list of numbers that may not be used
# would be a record of what was deleted. `commission_list` offers the number after the highest in use, so it proposes a
# deleted one again only when that was the highest.
DELETING = CROOT / "deleting.json"


def _record_digest(cid):
    """What a preview showed, so that what is deleted is that: the digest of the commission's own files."""
    return hashlib.sha256(canon({f.name: hashlib.sha256(f.read_bytes()).hexdigest() for f in sorted(_cdir(cid).glob("*"))
                                 if f.suffix != ".tmp"}).encode()).hexdigest()


def _dependents(cid):
    """What in this registry stands on the commission: each {kind, id}."""
    cont = [f.parent.name for f in sorted((CREPO / COMS).glob("*/commission.yaml")) if _cload(f.parent.name).get("continues") == cid]
    own = lambda r: r["commission"] == cid or cid in (r.get("line") or ())  # noqa: E731
    return [*({"kind": "commission that continues it", "id": x} for x in cont),
            *({"kind": "review", "id": r["id"]} for r in _store(DECL_REVIEWS) if own(r)),
            *({"kind": "first reading", "id": r["id"]} for r in _store(READINGS) if own(r))]


def _requests(cid):
    """The journal's entries that a deletion voids: those of the commission, and those that never finished and do not say
    whose they were. Such an entry holds no more of its request than a digest, so whose it was cannot be told, and repeated
    once the number is used again it would write into the new commission. Voiding another commission's costs it nothing
    but a new request id: what an unfinished write had already done is in the registry, not here."""
    own, unnamed = [], []
    for f in sorted(REQ.glob("*.json")):
        try:
            rec = json.loads(f.read_text())
        except ValueError:                  # nothing is answered or repeated from one that cannot be read
            continue
        com = rec.get("commission") or (rec.get("result") or {}).get("commission")
        if com == cid:
            own.append(f)
        elif com is None and rec.get("stage") not in ("complete", "void") and str(rec.get("op")).startswith(("commission_", "participant_issue")):
            unnamed.append(f)
    return own, unnamed


def _void(cid):
    for fs in _requests(cid):
        for f in fs:
            atomic(f, json.dumps({"request_id": f.stem, "stage": "void", "voided_at": now()}, indent=1))


def _finish_deletion():
    """Carry the deletion written in DELETING to its end; the commit it made, if this call made it."""
    d = json.loads(DELETING.read_text())
    cid = d["commission"]
    if _cdir(cid).exists():
        shutil.rmtree(_cdir(cid))
    _void(cid)
    for f in HELD.glob(f"{cid}-*"):
        f.unlink()
    res = _ccommit(cid, "delete", "removed from the registry", d["principal"])
    DELETING.unlink()
    return res


def resume_deletion():
    """Finish an interrupted deletion, if there is one. One that still cannot finish holds writes (_paused), not reads.
    Maintenance holds this too: the registry's head does not move while it is paused."""
    if DELETING.exists() and not PAUSE.exists():
        try:
            for f in ("index.lock", "HEAD.lock", "refs/heads/main.lock"):      # of a commit that died: nothing else commits here
                (CREPO / ".git" / f).unlink(missing_ok=True)
            _finish_deletion()
        except Exception:  # noqa: BLE001
            traceback.print_exc()


def commission_delete(b):
    """Without `digest`, what would be deleted: the commission's record, its digest, and everything that depends on it.
    With it, delete exactly that. `unnamed_requests_voided` counts the unfinished requests of no stated commission that go
    void with it (_requests). `owner` is asserted by the gateway once it has checked that the connection may delete
    commissions; `elsewhere` is what it found that depends on this one outside the registry (gateway deletion.py), and a
    call that does not say has not looked."""
    who = principal(b)
    cid, _ = _cid(b)
    digest, elsewhere = b.get("digest"), b.get("elsewhere")
    if b.get("owner") is not True:
        raise Bad("a commission is deleted on the Owner's authority, which the gateway checks and asserts")
    if not isinstance(elsewhere, list) or not all(isinstance(x, dict) and {"kind", "id"} <= set(x) for x in elsewhere):
        raise Bad("elsewhere: what the bank, the Library and the gateway hold of it, as a list of {kind, id}")
    c = _cload(cid)
    needs = [*_dependents(cid), *elsewhere]
    working = c["state"] == "open" or c["state"] == "stopped" and _since(c.get("stopped_at")) <= FINISH and len(c["participants"]) > 1
    why = [*(["it is open: stop it first"] if c["state"] == "open" else
             ["it stopped less than a day ago, and its specialists may still be writing under it: wait out the day, or close it "
              "(commission_close)"] if working else []),
           *([f"{len(needs)} record(s) depend on it"] if needs else [])]
    seen = {"commission": {**{k: c.get(k) for k in ("id", "title", "state", "opened_at", "opened_by", "continues", "stopped_at", "closed_at") if c.get(k)},
                           "participants": [p["id"] for p in c["participants"]]},
            "digest": _record_digest(cid), "dependents": needs, "unnamed_requests_voided": len(_requests(cid)[1])}
    if digest is None:
        return {**seen, "deletable": not why, **({"refused_because": why} if why else {})}
    _paused()
    if why:
        raise Conflict(f"commission {cid} is not deleted: {'; '.join(why)}"
                       + (": " + ", ".join(f"{x['kind']} {x['id']}" for x in needs[:20]) + (" …" if len(needs) > 20 else "") if needs else "")
                       + ". Nothing was changed")
    if digest != seen["digest"]:
        raise Conflict(f"digest: the record of {cid} is not the one that digest was given for. Preview it again. Nothing was changed")
    atomic(DELETING, json.dumps({"commission": cid, "principal": who, "at": now()}))
    try:
        return {"commission": cid, "deleted": True, "was": seen["commission"], **_finish_deletion()}
    except Exception:  # noqa: BLE001
        traceback.print_exc()
        raise Unfinished(f"the deletion of {cid} has begun and stopped part way; the next call to this service carries it on. "
                         "Repeat this one until it answers that there is no such commission")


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
                resume_deletion()
                self.reply(200, {"ok": True, **fn()})
        except Bad as e:
            self.reply(e.code, {"ok": False, "error": str(e)})
        except Exception as e:  # noqa: BLE001
            traceback.print_exc()
            self.reply(500, {"ok": False, "error": f"internal error: {type(e).__name__}"})

    def body(self):
        n = int(self.headers.get("Content-Length") or 0)
        if n < 0 or n > 200_000:
            raise Bad("request too large")
        b = json.loads(self.rfile.read(n) or b"{}")
        if not isinstance(b, dict):
            raise Bad("body must be a JSON object")
        return b

    def do_GET(self):
        return self.handle_one(status) if self.path == "/status" else self.reply(404, {"ok": False, "error": "not found"})

    def do_POST(self):
        try:
            b = self.body()
        except (ValueError, Bad) as e:
            return self.reply(400, {"ok": False, "error": str(e)})
        fn = ROUTES.get(self.path)
        return self.handle_one(lambda: fn(b)) if fn else self.reply(404, {"ok": False, "error": "not found"})


ROUTES = {
    "/commission/open": commission_open, "/commission/amend": commission_amend, "/commission/status": commission_status,
    "/commission/list": commission_list, "/commission/participant": participant_issue, "/commission/state": commission_state,
    "/commission/check": commission_check, "/commission/pause": commission_pause, "/commission/delete": commission_delete,
    "/keys/former": key_former,
    "/decl/review": decl_review, "/decl/reviews": decl_reviews, "/decl/cites": lambda b: decl_cites(),
    "/decl/application-reviews": application_reviews, "/decl/reading/open": reading_open,
    "/decl/reading/record": reading_record, "/decl/reading/state": reading_state}


class Server(socketserver.ThreadingMixIn, socketserver.UnixStreamServer):
    daemon_threads = True
    request_queue_size = 128               # a burst of clients after a restart waits instead of getting EAGAIN


def main():
    init_commissions()
    if sys.argv[1:] != ["init"]:           # `init` runs beside the service that may be deleting
        resume_deletion()
    st = status()                          # read before binding: a bound socket that isn't accepting yet fills its queue
    if sys.argv[1:] == ["init"]:
        print(json.dumps(st, indent=1, default=str)); return
    if os.path.exists(SOCK):
        os.unlink(SOCK)
    srv = Server(SOCK, Handler)
    os.chmod(SOCK, 0o660)                  # group = cascade-researchclient via the unit's Group=
    print(f"cascade-research listening on {SOCK}; {st['commissions']['count']} commissions at {st['commissions']['head']}", flush=True)
    srv.serve_forever()


if __name__ == "__main__":
    main()

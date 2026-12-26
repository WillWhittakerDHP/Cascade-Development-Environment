#!/usr/bin/env python3
"""CascadeLibrary: the publications Cascade reads.

Runs as cascade-library, the only identity that can read the library's data: the source records and the restricted
store of full texts. Listens on a Unix socket that only the gateway's group (cascade-libraryclient) can open; no TCP
listener, no network namespace.

Principles enforced here, not just documented:
  * Holding a text and delivering it are separate permissions. Every path that returns source text (read, search
    snippets) checks the source's `delivery` against the caller (R2, R6). Only the owner sets delivery.
  * Provenance (where our copy came from) and license (actual terms) are separate fields (R4).
  * A source is outside literature: it carries an identifier somebody else gave it (DOI, arXiv, ISBN, a catalogue's
    number, a publisher's or archive's address), or its text is held here. One with neither is not served. Whether the
    identifier is that of the work described no rule here can tell: a reader compares them.
  * What a publication says is in the publication, and what Cascade makes of it is Lean. A record says which work it is.

The gateway passes the authenticated caller as `_caller` = {principal, scopes, owner}; the socket's group
permission is what makes that trustworthy. Endpoints (JSON over HTTP/1.1): GET /status; POST /register, /search,
/read, /query, /texts, /ingest, /withdraw.
"""
import hashlib, json, math, os, re, shutil, socketserver, subprocess, sys, threading, time, traceback
from http.server import BaseHTTPRequestHandler
from pathlib import Path

ROOT = Path(os.environ.get("CASCADE_LIBRARY_ROOT", "/srv/cascade-library"))
SOCK = os.environ.get("CASCADE_LIBRARY_SOCKET", "/run/cascade-library/library.sock")
REC, RESTRICTED, INBOX, REQ = ROOT / "records", ROOT / "restricted", ROOT / "inbox", ROOT / "requests"
JOURNAL = ROOT / "journal.jsonl"
IDS = ROOT / "ids.json"            # the highest number issued: a source's number is never reused
LOCK = threading.Lock()
ID_RE = re.compile(r"^SRC-\d{4,6}$")
RID_RE = re.compile(r"^[A-Za-z][A-Za-z0-9._-]{5,63}$")
PART_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9 ._:/-]{0,79}$")
DELIVERY = ("none", "owner", "commissioned-investigators", "any-authenticated")
SNIPPETS = ("none", "same-as-passages")
DEFAULT_DELIVERY = {"passages": "owner", "snippets": "none", "basis": "default until the owner decides",
                    "decided_by": "default"}
MAX_READ_PAGES = 15


def now():
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())


def canon(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def atomic(path: Path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.tmp")
    with open(tmp, "w") as f:
        json.dump(obj, f, indent=1, ensure_ascii=False)
        f.flush(); os.fsync(f.fileno())
    os.replace(tmp, path)


def journal(entry):
    with open(JOURNAL, "a") as f:
        f.write(canon(dict(entry, at=now())) + "\n"); f.flush(); os.fsync(f.fileno())


class Bad(Exception):
    code = 400


class Forbidden(Bad):
    code = 403


class Missing(Bad):
    code = 404


class Conflict(Bad):
    code = 409


# ------------------------------------------------------------------------------------------- storage

def rpath(sid):
    return REC / "source" / f"{sid}.json"


def load(sid):
    if not isinstance(sid, str) or not ID_RE.match(sid):
        raise Bad(f"not a source's id: {sid!r}")
    p = rpath(sid)
    if not p.exists():
        raise Missing(f"no source {sid}")
    return json.loads(p.read_text())


def all_sources():
    for p in sorted((REC / "source").glob("*.json")):
        yield json.loads(p.read_text())


# What a work is known by outside this repository: each key has its own form, and any other key takes a catalogue's.
DOI = r"(?:https?://(?:dx\.)?doi\.org/|doi:\s*)?10\.\d{4,9}/\S{1,200}"
ARCHIVE = ("acc-phys|adap-org|alg-geom|ao-sci|astro-ph|atom-ph|bayes-an|chao-dyn|chem-ph|cmp-lg|comp-gas|cond-mat|cs|dg-ga|econ|eess|funct-an|gr-qc|"
           "hep-ex|hep-lat|hep-ph|hep-th|math|math-ph|mtrl-th|nlin|nucl-ex|nucl-th|patt-sol|physics|plasm-ph|q-alg|q-bio|q-fin|quant-ph|solv-int|stat|supr-con")
ARXIV = (rf"(?:arXiv:\s*|https?://arxiv\.org/(?:abs|pdf)/)?(?:\d{{4}}\.\d{{4,5}}|(?:{ARCHIVE})(?:\.[A-Z]{{2}})?/\d{{7}})(?:v\d+)?"
         rf"(?: \[(?:{ARCHIVE})(?:\.(?:[A-Z]{{2}}|[a-z]{{2,5}}-[a-z]{{2,4}}))?\])?")
ADDRESS = r"https?://[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+(?::\d+)?(?:/\S{0,400})?"
HANDLE = r"hdl:\s*\d{1,9}(?:\.\d+)*/\S{1,200}"
NUMBER = r"(?:[A-Za-z]{1,12}(?:[-/]|:? ?))?\d[\dXx ./:-]{3,40}(?:v\d+)?|[0-9a-f]{40}"
FORMS = {"doi": re.compile(DOI, re.I), "arxiv": re.compile(ARXIV), "url": re.compile(ADDRESS)}
CATALOGUE = re.compile("|".join((DOI, ARXIV, ADDRESS, HANDLE, NUMBER)))
OWN = re.compile(r"willwhittakerdhp|cascade-development-environment|cascadelab\.dev|claude\.ai(?:/|$)", re.I)


def is_isbn(v):
    d = re.sub(r"^ISBN(?:-1[03])?:?\s*|[ -]", "", v, flags=re.I).upper()
    if re.fullmatch(r"\d{9}[\dX]", d):
        return sum((10 - i) * (10 if x == "X" else int(x)) for i, x in enumerate(d)) % 11 == 0
    return bool(re.fullmatch(r"97[89]\d{10}", d)) and sum((3 if i % 2 else 1) * int(x) for i, x in enumerate(d)) % 10 == 0


def is_external(k, v):
    if not isinstance(v, str) or not KEY.fullmatch(k) or OWN.search(v):
        return False
    return is_isbn(v) if k.lower() == "isbn" else bool(FORMS.get(k.lower(), CATALOGUE).fullmatch(v))


def established(src):
    return (src.get("access") or {}).get("holding") == "stored" or any(is_external(k, v) for k, v in (src.get("identifiers") or {}).items())


def served():
    return [r for r in all_sources() if established(r)]


def _num(sid):
    return int(sid.split("-")[1]) if isinstance(sid, str) and ID_RE.match(sid) else 0


def _high_water():
    """The highest number ever issued. Seeded (once) from the journal and the records on disk, so a number stays spent
    after its record file is removed; afterwards ids.json is authoritative and only grows."""
    try:
        return json.loads(IDS.read_text()).get("source", 0)
    except (FileNotFoundError, ValueError):
        n = 0
        for line in JOURNAL.read_text().splitlines() if JOURNAL.exists() else ():
            try:
                n = max(n, _num(json.loads(line).get("id")))
            except ValueError:
                continue
        return n


def next_id():
    """Never reuses a number: max(high-water mark, highest record on disk) + 1, persisted before it is used.
    Callers hold LOCK (all writes do)."""
    n = max([_high_water()] + [_num(p.stem) for p in (REC / "source").glob("*.json")]) + 1
    atomic(IDS, {"source": n})
    return f"SRC-{n:04d}"


# ------------------------------------------------------------------------------------------- callers

def caller(b):
    c = b.get("_caller") or {}
    if not isinstance(c, dict) or not c.get("principal"):
        raise Forbidden("no caller (requests come through the gateway)")
    return {"principal": str(c["principal"]), "scopes": list(c.get("scopes") or []), "owner": bool(c.get("owner"))}


def may(level, c):
    if level == "owner":
        return c["owner"]
    if level == "commissioned-investigators":
        return c["owner"] or "library" in c["scopes"]
    if level == "any-authenticated":
        return True
    return False


def delivery_of(src):
    return dict(DEFAULT_DELIVERY, **(src.get("access", {}).get("delivery") or {}))


def may_passages(src, c):
    return src.get("access", {}).get("holding") == "stored" and may(delivery_of(src)["passages"], c)


def may_snippets(src, c):
    return delivery_of(src)["snippets"] == "same-as-passages" and may_passages(src, c)


# ------------------------------------------------------------------------------------------- validation

def s(b, k, n=4000, required=True):
    v = b.get(k)
    if v is None and not required:
        return None
    if not isinstance(v, str) or not v.strip() or len(v) > n:
        raise Bad(f"{k} is required (text up to {n} characters)")
    return v.strip()


def strs(b, k, n=50, m=300, required=False):
    v = b.get(k)
    if v is None and not required:
        return []
    if not (isinstance(v, list) and len(v) <= n and all(isinstance(x, str) and 0 < len(x) <= m for x in v)):
        raise Bad(f"{k} must be a list of up to {n} strings")
    if required and not v:
        raise Bad(f"{k} must not be empty")
    return v


def enum(b, k, opts, default=None):
    v = b.get(k, default)
    if v not in opts:
        raise Bad(f"{k} must be one of {list(opts)}")
    return v


def participant(b, k="participant_id"):
    v = b.get(k)
    if not isinstance(v, str) or not PART_RE.match(v):
        raise Bad(f"{k} is required (1-80 plain characters): who is writing this, e.g. a commission role")
    return v


def fields(r, *known):
    """Refuse a field a record does not have, so that nothing is written where nobody will read it."""
    if extra := sorted(set(r) - set(known)):
        raise Bad(f"no field {', '.join(extra)}; the record has {', '.join(known)}")


KEY = re.compile(r"[A-Za-z]{2,16}")


def v_source(r, c, old):
    fields(r, "kind", "title", "authors", "year", "venue", "identifiers", "traditions", "access")
    out = {"kind": enum(r, "kind", ("paper", "book", "chapter", "thesis", "report", "notes", "encyclopedia-entry")),
           "title": s(r, "title", 500), "authors": strs(r, "authors", 40, 200, True),
           "year": r.get("year"), "venue": s(r, "venue", 500, False), "identifiers": r.get("identifiers") or {},
           "traditions": strs(r, "traditions", 20, 80)}
    if out["year"] is not None and not (isinstance(out["year"], int) and 1000 <= out["year"] <= 2100):
        raise Bad("year must be an integer or null")
    if not isinstance(out["identifiers"], dict) or not all(is_external(k, v) for k, v in out["identifiers"].items()):
        raise Bad("identifiers: {doi, arxiv, isbn, url or a catalogue's name: the number, handle or address there}, each one that the work has outside "
                  "this repository")
    a = r.get("access") or {}
    if not isinstance(a, dict):
        raise Bad("access must be an object")
    if "delivery" in a or "holding" in a or "file_ref" in a:
        raise Bad("access.holding/file_ref are set by ingestion and access.delivery by the owner (register a "
                  "'delivery' record); leave them out")
    prev = (old or {}).get("access", {})
    out["access"] = {"provenance": s(a, "provenance", 500), "license": s(a, "license", 300),
                     "license_source": s(a, "license_source", 1000, False),
                     "verified_on": s(a, "verified_on", 40, False),
                     "holding": prev.get("holding", "record-only"), "file_ref": prev.get("file_ref"),
                     "delivery": prev.get("delivery") or dict(DEFAULT_DELIVERY, set_at=now()),
                     **{k: prev[k] for k in ("sha256", "page_count", "ingested_at") if k in prev}}
    if not established(out) and not c["owner"]:
        raise Bad("identifiers: a source is outside literature, so it names what it is known by there: a DOI, an arXiv or "
                  "ISBN number, a catalogue's number, or its address at a publisher, library or archive")
    return out


def words(t):
    return re.findall(r"[a-z0-9]+", t.lower())


# ------------------------------------------------------------------------------------------- writes

def idempotent(rid, params, fn):
    if rid is None:
        return fn()
    if not RID_RE.match(rid):
        raise Bad("request_id must be 6-64 characters of [A-Za-z0-9._-], starting with a letter")
    fp = hashlib.sha256(canon(params).encode()).hexdigest()
    REQ.mkdir(exist_ok=True)
    rf = REQ / f"{rid}.json"
    if rf.exists():
        rec = json.loads(rf.read_text())
        if rec["fingerprint"] != fp:
            raise Conflict("request_id already used with different parameters")
        if rec.get("result") is not None:
            return dict(rec["result"], replayed=True)
    atomic(rf, {"fingerprint": fp, "accepted_at": now()})
    res = fn()
    atomic(rf, {"fingerprint": fp, "accepted_at": now(), "result": res})
    return res


def binding(b, part):
    """The commission binding the gateway checked: {commission, participant_id, role}. Without a
    commission the role is `informal`: a conversation's registration of a source, or the server's own CLI."""
    x = b.get("_binding")
    if isinstance(x, dict) and x.get("role") == "informal" and not x.get("commission"):
        return {"commission": None}
    if not isinstance(x, dict) or not x.get("commission") or x.get("participant_id") != part or not x.get("role"):
        raise Forbidden("no commission binding (writes come through the gateway, under an open commission)")
    return {"commission": str(x["commission"])}


def register(b):
    c = caller(b)
    typ = enum(b, "record_type", tuple(WRITES))
    part = participant(b)
    bnd = binding(b, part)
    rec = b.get("record")
    if not isinstance(rec, dict):
        raise Bad("record must be a JSON object")
    params = {"record_type": typ, "record": rec, "participant_id": part, "commission": bnd["commission"],
              "id": b.get("id")}
    return idempotent(b.get("request_id"), params, lambda: WRITES[typ](rec, part, c, bnd, b.get("id")))


def set_source(rec, part, c, bnd, sid):
    old = load(sid) if sid else None
    clean = v_source(rec, c, old)
    sid, was = sid or next_id(), old or {}
    entry = {"at": now(), "by": part, "principal": c["principal"], "commission": bnd["commission"],
             "action": "update" if old else "create"}
    out = dict(clean, id=sid, type="source", added_by=was.get("added_by", part),
               added_by_commission=was.get("added_by_commission", None if old else bnd["commission"]),
               added_principal=was.get("added_principal", c["principal"]),
               created_at=was.get("created_at", now()), updated_at=now(), history=(was.get("history", []) + [entry])[-50:])
    atomic(rpath(sid), out)
    journal({"op": "register", "type": "source", "id": sid, "by": part, "principal": c["principal"], "action": entry["action"]})
    return {"id": sid, "type": "source", "action": "updated" if old else "created", "record": view(out)}


def set_delivery(r, part, c, bnd=None, _=None):
    if not c["owner"]:
        raise Forbidden("only the owner decides who may receive passages from a source")
    sid = s(r, "source", 20)
    src = load(sid)
    d = {"passages": enum(r, "passages", DELIVERY), "snippets": enum(r, "snippets", SNIPPETS),
         "basis": s(r, "basis", 1000), "decided_by": part, "set_at": now()}
    src["access"]["delivery"] = d
    src["updated_at"] = now()
    atomic(rpath(sid), src)
    journal({"op": "delivery", "id": sid, "by": part, "principal": c["principal"], **{k: d[k] for k in ("passages", "snippets")}})
    return {"source": sid, "delivery": d}


WRITES = {"source": set_source, "delivery": set_delivery}


# ------------------------------------------------------------------------------------------- reads

KEPT = ("id", "type", "kind", "title", "authors", "year", "venue", "identifiers", "traditions", "access", "added_by",
        "added_by_commission", "created_at", "updated_at")           # what a reader is shown, whatever else an older record holds


def view(r):
    out = {k: r[k] for k in KEPT if k in r}
    out["identifiers"] = {k: v for k, v in (r.get("identifiers") or {}).items() if is_external(k, v)}
    if isinstance(out.get("access"), dict) and isinstance(d := out["access"].get("delivery"), dict):
        out["access"] = dict(out["access"], delivery={k: v for k, v in d.items() if k != "basis"})
    return out


def text_of(sid):
    pf = RESTRICTED / sid / "pages.json"
    return json.loads(pf.read_text()) if pf.exists() else {}


def pages_of(sid):
    return text_of(sid).get("pages")


def said(x):
    """The words of a record: its values, without the names of its fields."""
    return " ".join(said(v) for v in (x.values() if isinstance(x, dict) else x)) if isinstance(x, (dict, list)) else str(x or "")


def ranked(texts, terms):
    """[(score, position)] of the texts that have any of the words, best first, and what each word counts. A word counts by
    how few of the texts have it, and a little more where it is repeated."""
    texts = [t.lower() for t in texts]
    weight = {t: math.log(1 + len(texts) / n) for t in terms if (n := sum(t in x for x in texts))}
    scores = [(sum(w * (1 + math.log(x.count(t)) / 4) for t, w in weight.items() if t in x), i) for i, x in enumerate(texts)]
    return sorted(((round(a, 3), i) for a, i in scores if a), key=lambda h: (-h[0], h[1])), weight


def search(b):
    c = caller(b)
    q = s(b, "query", 300)
    terms = sorted({t for t in words(q) if len(t) > 1})
    if not terms:
        raise Bad("query needs at least one word")
    limit = min(max(int(b.get("limit", 20)), 1), 100)
    rows = [view(r) for r in served()]
    hits = [{"id": rows[i]["id"], "title": rows[i]["title"], "score": a} for a, i in ranked(map(said, rows), terms)[0]]
    texts = []
    if b.get("include_texts", True):
        held = [(src, n, p) for src in all_sources() for n, p in enumerate(pages_of(src["id"]) or (), 1)]
        found = {}
        order, weight = ranked((p for _, _, p in held), terms)
        for a, i in order:
            src, n, p = held[i]
            e = found.setdefault(src["id"], {"source": src["id"], "title": src["title"], "score": a, "pages": [],
                                             "license": src["access"]["license"], "snippets": [] if may_snippets(src, c) else None})
            if len(e["pages"]) < 50:
                e["pages"].append(n)
            if e["snippets"] is None:
                e["note"] = "text matches exist; this source's delivery setting does not allow snippets to you"
            elif len(e["snippets"]) < 5:
                e["snippets"].append({"page": n, "text": snippet(p, weight)})
        texts = list(found.values())
    return {"query": q, "records": hits[:limit], "texts": texts[:limit]}


def snippet(page, weight, width=240):
    """The page around the rarest of the words it has: where that one stands with the most of the others."""
    low = page.lower()
    rarest = max((t for t in weight if t in low), key=lambda t: (weight[t], len(t)))
    starts = [max(0, m.start() - width // 2) for m in re.finditer(re.escape(rarest), low)]
    a = max(starts, key=lambda a: sum(w for t, w in weight.items() if t in low[a:a + width]))
    return re.sub(r"\s+", " ", page[a:a + width]).strip()


def read(b):
    c = caller(b)
    sid = s(b, "source", 20)
    src = load(sid)
    if src["access"].get("holding") != "stored":
        raise Missing(f"{sid} is record-only: the library does not hold its text")
    if not may_passages(src, c):
        d = delivery_of(src)
        raise Forbidden(f"{sid}'s delivery setting ({d['passages']}) does not allow passages to you. Its record "
                        f"remains available through library_query.")
    pages = pages_of(sid) or []
    a, z = int(b.get("first_page", 1)), int(b.get("last_page", b.get("first_page", 1)))
    if not (1 <= a <= z <= len(pages)):
        raise Bad(f"pages must be within 1..{len(pages)}")
    if z - a + 1 > MAX_READ_PAGES:
        raise Bad(f"read at most {MAX_READ_PAGES} pages at a time")
    journal({"op": "read", "id": sid, "pages": [a, z], "principal": c["principal"]})
    return {"source": sid, "title": src["title"], "license": src["access"]["license"],
            "provenance": src["access"]["provenance"], "delivery": delivery_of(src)["passages"],
            "page_count": len(pages), "pages": [{"page": i, "text": pages[i - 1]} for i in range(a, z + 1)],
            "notice": "For consultation: restate in your own words; quotation is the justified exception (R3)."}


def of_commission(b):
    """The sources added or changed under one commission: their ids. A commission is deleted only when there are none."""
    caller(b)
    cid = s(b, "commission", 20)
    return {"sources": [r["id"] for r in all_sources()
                        if cid in (r.get("added_by_commission"), *(h.get("commission") for h in r.get("history") or ()))]}


FILTERS = ("ids", "tradition", "kind", "limit", "view")


def query(b):
    caller(b)
    fields({k: v for k, v in b.items() if k != "_caller"}, *FILTERS)
    ids, out = b.get("ids"), []
    for r in served():
        if ids and r["id"] not in ids or b.get("tradition") and b["tradition"] not in r.get("traditions", []) \
                or b.get("kind") and r.get("kind") != b["kind"]:
            continue
        out.append(r)
    limit = min(max(int(b.get("limit", 50)), 1), 500)
    shape = b.get("view") or ("full" if ids else "brief")
    if shape not in ("brief", "full"):
        raise Bad("view: brief (one compact entry per record) or full")
    return {"count": len(out), "view": shape, "records": [(brief if shape == "brief" else view)(r) for r in out[:limit]],
            **({"detail": "library_query(ids=[…]) returns the full records (or view='full')"} if shape == "brief" else {})}


def short(x, n=140):
    x = " ".join(str(x or "").split())
    return x if len(x) <= n else x[:n].rsplit(" ", 1)[0] + "…"


def brief(r):
    return {"id": r["id"], "title": short(r["title"]), "kind": r.get("kind"), "authors": (r.get("authors") or [])[:3],
            "year": r.get("year"), "held": (r.get("access") or {}).get("holding") == "stored", "passages": delivery_of(r)["passages"]}


IDENTITY = ("kind", "title", "authors", "year", "venue", "identifiers")


def texts(b):
    """For each of these sources that is served, whether its text is held, the digest of the text last held, and that of
    which work and edition the record says it is. Never the text: this is what a review that compares a declaration with
    a publication is checked against."""
    ids = strs(b, "ids", 200, 20, True)
    return {"sources": {r["id"]: {"held": r["access"].get("holding") == "stored", "sha256": text_of(r["id"]).get("sha256") or r["access"].get("sha256"),
                                 "record": hashlib.sha256(canon([r.get(k) for k in IDENTITY]).encode()).hexdigest()}
                        for r in served() if r["id"] in ids}}


# ------------------------------------------------------------------------------------------- restricted store

def ingest(b):
    """Owner/admin only (the root CLI): move a file from the inbox into the restricted store and extract pages."""
    c = caller(b)
    if not c["owner"]:
        raise Forbidden("only the owner adds texts to the restricted store")
    sid = s(b, "source", 20)
    src = load(sid)
    name = s(b, "filename", 200)
    if "/" in name or name.startswith("."):
        raise Bad("filename is a plain name in the inbox")
    f = INBOX / name
    st = os.lstat(f) if os.path.lexists(f) else None
    if not st or not os.path.isfile(f) or os.path.islink(f):
        raise Missing(f"no regular file {name} in the inbox")
    if st.st_size > 300_000_000:
        raise Bad("file larger than 300 MB")
    raw = f.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    dest = RESTRICTED / sid
    if dest.exists():
        shutil.move(str(dest), str(RESTRICTED / f".replaced-{sid}-{int(time.time())}"))
    dest.mkdir(parents=True)
    if raw[:5] == b"%PDF-":
        orig = dest / "original.pdf"
        orig.write_bytes(raw)
        try:
            p = subprocess.run(["pdftotext", "-enc", "UTF-8", "-layout", str(orig), "-"], capture_output=True,
                               timeout=600)
        except (OSError, subprocess.TimeoutExpired) as e:
            raise Bad(f"text extraction failed: {type(e).__name__}")
        if p.returncode:
            raise Bad(f"text extraction failed: {p.stderr.decode(errors='replace')[-300:]}")
        pages = p.stdout.decode("utf-8", errors="replace").split("\f")
        if pages and not pages[-1].strip():
            pages = pages[:-1]
        kind = "pdf"
    else:
        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError:
            raise Bad("only PDF or UTF-8 text files are accepted")
        (dest / "original.txt").write_text(text)
        pages, kind = text.split("\f"), "text"
    atomic(dest / "pages.json", {"source": sid, "sha256": digest, "kind": kind, "pages": pages})
    f.unlink()
    empty = sum(1 for p in pages if not p.strip())
    src["access"].update(holding="stored", file_ref=f"R:{sid}/original.{ 'pdf' if kind == 'pdf' else 'txt'}",
                         sha256=digest, page_count=len(pages), ingested_at=now())
    src["updated_at"] = now()
    atomic(rpath(sid), src)
    journal({"op": "ingest", "id": sid, "sha256": digest, "pages": len(pages), "principal": c["principal"]})
    return {"source": sid, "sha256": digest, "pages": len(pages), "pages_without_text": empty,
            "note": "pages without text usually mean a scanned PDF (no OCR is done)" if empty else None}


def withdraw(b):
    c = caller(b)
    if not c["owner"]:
        raise Forbidden("only the owner withdraws texts")
    sid = s(b, "source", 20)
    src = load(sid)
    dest = RESTRICTED / sid
    if dest.exists():
        shutil.move(str(dest), str(RESTRICTED / f".withdrawn-{sid}-{int(time.time())}"))
    src["access"].update(holding="record-only", file_ref=None)
    src["updated_at"] = now()
    atomic(rpath(sid), src)
    journal({"op": "withdraw", "id": sid, "principal": c["principal"]})
    return {"source": sid, "holding": "record-only"}


def status():
    return {"service": "cascade-library", "sources": len(served()),
            "texts_held": sum(r["access"].get("holding") == "stored" for r in all_sources())}


# ------------------------------------------------------------------------------------------- HTTP over the socket

class Handler(BaseHTTPRequestHandler):
    server_version = "cascade-library/1"

    def log_message(self, fmt, *a):
        sys.stderr.write("library %s\n" % (fmt % a))

    def reply(self, code, obj):
        raw = json.dumps(obj, ensure_ascii=False, default=str).encode()
        self.send_response(code); self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(raw))); self.end_headers(); self.wfile.write(raw)

    def handle_one(self, fn, write=False):
        try:
            if write:
                with LOCK:
                    res = fn()
            else:
                res = fn()
            self.reply(200, {"ok": True, **res})
        except Bad as e:
            self.reply(e.code, {"ok": False, "error": str(e)})
        except (ValueError, TypeError) as e:
            self.reply(400, {"ok": False, "error": f"bad request: {e}"})
        except Exception as e:  # noqa: BLE001
            traceback.print_exc()
            self.reply(500, {"ok": False, "error": f"internal error: {type(e).__name__}"})

    def do_GET(self):
        if self.path == "/status":
            return self.handle_one(status)
        self.reply(404, {"ok": False, "error": "not found"})

    def do_POST(self):
        try:
            n = int(self.headers.get("Content-Length") or 0)
            if n > 256_000:
                return self.reply(413, {"ok": False, "error": "request too large"})
            b = json.loads(self.rfile.read(n) or b"{}")
            if not isinstance(b, dict):
                raise ValueError("body must be an object")
        except ValueError as e:
            return self.reply(400, {"ok": False, "error": str(e)})
        writes = {"/register": register, "/ingest": ingest, "/withdraw": withdraw}
        reads = {"/search": search, "/read": read, "/query": query, "/texts": texts, "/of-commission": of_commission}
        if self.path in writes:
            return self.handle_one(lambda: writes[self.path](b), write=True)
        if self.path in reads:
            return self.handle_one(lambda: reads[self.path](b))
        self.reply(404, {"ok": False, "error": "not found"})


class Server(socketserver.ThreadingMixIn, socketserver.UnixStreamServer):
    daemon_threads = True


def main():
    for d in (REC, RESTRICTED, INBOX, REQ):
        d.mkdir(parents=True, exist_ok=True)
    if os.path.exists(SOCK):
        os.unlink(SOCK)
    srv = Server(SOCK, Handler)
    os.chmod(SOCK, 0o660)   # group = cascade-libraryclient (the unit's Group=)
    print(f"cascade-library listening on {SOCK}; {status()['sources']} sources", flush=True)
    srv.serve_forever()


if __name__ == "__main__":
    main()

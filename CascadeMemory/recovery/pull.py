#!/usr/bin/env python3
"""Recovery map, read-only acquisition of recovery inputs and pinned repository history.

    python3 CascadeMemory/recovery/pull.py --commission ID --participant-id ID --data PRIVATE_DIR --repo DIR

Writes $CASCADE_RECOVERY_DATA/snapshot/<snapshot-id>/ (CONTRACT.md): records.jsonl (every record of the research
memory, current and retired), revisions.jsonl (the earlier texts of revised records), the other server inputs as
pulled, a copy of the repository inputs, pins.json (every pin and digest; the only file with wall-clock times) and,
last, an empty READY once records.jsonl is complete and reconciles with the server's own count.

Reads only. The calls used are research_status, research_view(register), research_get (the record, its sources, its
revisions), research_search(open), research_schema, status, ws_list, sweep_candidates(state="all": listing "all"
marks nothing; the default "new" would mark what it returns as presented and is never used), commission_status and
the atlas' list of built editions. Direct REST requests use the session's Cascade Lab bearer token.
An explicitly selected proxy handles its own authentication.

How the population is enumerated. No route lists every record: research_search caps at 200 and folds retired
records into their heads, and the register view lists current records only. A retired record is, by the service's
definition, one that another record supersedes or carries completely, so it is a relation target of a record that
exists. The pull therefore starts from the register and follows every relation (outbound targets, inbound sources,
the heads of a retired record) until nothing new appears, reads every id it meets, and then requires the result to
equal research_status's `records` and `by_kind`. If it does not, the pull fails and writes no READY.

How the commit is pinned. research_get reads the memory's head, and the head also moves for commission bookkeeping.
The head is read before and after each pass over the records; a pass bracketed by one head is the snapshot at that
commit. If the head moved, every record is read again and compared, and only the changed ones have their sources and
revisions re-read. A later run reuses the cache: at the same head nothing is re-read, at a new head only what changed.
"""
import argparse
import concurrent.futures
import datetime
import fcntl
import hashlib
import json
import os
import pathlib
import re
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.request
import urllib.parse
import uuid

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import common  # noqa: E402
import replay_inputs as inputs_store  # noqa: E402
from names_release import Files, registry  # noqa: E402
from names_scan import GitTree  # noqa: E402

API = "https://api.cascadelab.dev/api/v1"
ATLAS = os.environ.get("CASCADE_ATLAS_URL", "https://cascadelab.dev/atlas")
REL_META = ("note", "part", "into", "preserves", "bridge", "bridge_check", "complete", "because")   # as the service
MAX_PASSES = 5
SAFE_ID = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]{0,80}")


def api_endpoint(explicit=None):
    """Resolve the REST base without allowing credentials or redirect-like URL parts."""
    raw = explicit or os.environ.get("CASCADE_LAB_API")
    if not raw:
        host = os.environ.get("CASCADE_LAB_URL")
        raw = host.rstrip("/") + "/api/v1" if host else API
    if any(c.isspace() or ord(c) < 32 for c in raw):
        raise ValueError("invalid Cascade Lab REST URL")
    try:
        url = urllib.parse.urlsplit(raw.rstrip("/"))
        port = url.port
    except ValueError:
        raise ValueError("invalid Cascade Lab REST URL") from None
    if (url.scheme not in ("http", "https") or not url.hostname or url.username is not None
            or "?" in raw or "#" in raw or "\\" in raw):
        raise ValueError("Cascade Lab REST URL must be HTTP(S), without user info, query or fragment")
    direct = url.scheme == "https" and url.hostname == "api.cascadelab.dev" and port in (None, 443)
    if direct and url.path == "/api/v1":
        return API
    return url.geturl()


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


class LabError(Exception):
    def __init__(self, message, status=None):
        super().__init__(message)
        self.status = status


class Lab:
    """The Lab's REST interface: gentle (a bounded pool, retries with backoff), counted, and read-only by the list
    of tools it accepts. `transport(tool, body) -> (status, payload)` is replaced by tests."""

    READS = {"research_status", "research_view", "research_get", "research_search", "research_schema", "status",
             "ws_list", "sweep_candidates", "commission_status"}

    def __init__(self, api=None, transport=None, tries=5, pause=time.sleep, timeout=180, *, commission, participant_id):
        if not all(SAFE_ID.fullmatch(v or "") for v in (commission, participant_id)):
            raise ValueError("give a commission and participant ID for this acquisition")
        self.attribution = {"commission": commission, "participant_id": participant_id}
        self.api, self.tries, self.pause, self.timeout = api_endpoint(api), tries, pause, timeout
        self._token = None
        if transport is None and self.api == API:
            self._token = os.environ.get("CASCADE_LAB_TOKEN")
            if not self._token:
                raise ValueError("set CASCADE_LAB_TOKEN for direct Cascade Lab acquisition")
            if not re.fullmatch(r"[A-Za-z0-9._~+/\-]+=*", self._token):
                raise ValueError("CASCADE_LAB_TOKEN is not a valid bearer token")
        if transport is None:
            self._opener = urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect())
        self.transport = transport or self._http
        self.calls = {}
        self._lock = threading.Lock()

    def _http(self, tool, body):
        req = urllib.request.Request(f"{self.api}/{tool}", json.dumps(body).encode("utf-8"),
                                     {"content-type": "application/json"}, method="POST")
        if self._token:
            req.add_unredirected_header("Authorization", f"Bearer {self._token}")
        try:
            with self._opener.open(req, timeout=self.timeout) as r:
                return r.status, json.loads(r.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            with e:
                if 300 <= e.code < 400:
                    return e.code, {"ok": False, "error": "REST redirect refused"}
                if e.code == 401:
                    return e.code, {"ok": False, "error": "Cascade Lab authentication refused"}
                try:
                    return e.code, json.loads(e.read().decode("utf-8", "replace"))
                except ValueError:
                    return e.code, {"ok": False, "error": f"REST HTTP {e.code}"}

    def error_text(self, message):
        message = str(message)
        return (message.replace(self._token, "[redacted]") if self._token else message)[:300]

    def call(self, tool, body=None, attributed=True):
        if tool not in self.READS:
            raise LabError(f"{tool} is not a read this stage may make")
        body = dict(body or {})
        if tool == "sweep_candidates" and body.get("state") != "all":
            raise LabError("sweep_candidates is only read with state='all' (any other listing may mark the ledger)")
        if attributed:
            body.update(self.attribution)
        with self._lock:
            self.calls[tool] = self.calls.get(tool, 0) + 1
        err = None
        for attempt in range(self.tries):
            try:
                status, payload = self.transport(tool, body)
            except (OSError, ValueError) as e:              # network, proxy, truncated or non-JSON reply
                err = LabError(self.error_text(f"{type(e).__name__}: {e}"))
            else:
                if isinstance(payload, dict) and payload.get("ok"):
                    return payload.get("result")
                message = payload.get("error") if isinstance(payload, dict) else payload
                err = LabError(self.error_text(message), status)
                if status and 300 <= status < 500 and status not in (408, 429):
                    raise err                               # a refusal is an answer: do not repeat it
            if attempt + 1 < self.tries:
                self.pause(min(30, 2 ** attempt))
        raise err


# ----------------------------------------------------------------------------------------------- small helpers

def now_utc():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def cache_path(cache, rid):
    name = rid if SAFE_ID.fullmatch(rid) else "x-" + common.text_digest(rid, 24)
    return cache / "records" / f"{name}.json"


def load_entry(cache, rid):
    try:
        e = json.loads(cache_path(cache, rid).read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    return e if isinstance(e, dict) and e.get("id") == rid else None


def save_entry(cache, entry):
    common.write_json(cache_path(cache, entry["id"]), entry)


def register_ids(markdown):
    """The record ids a generated view lists, in order (its links are ../records/<id>.md)."""
    return re.findall(r"\]\(\.\./records/([^)\s]+)\.md\)", markdown or "")


def relations_out(fm):
    """A record's outbound relations from its frontmatter, as the service reads them (one verb key beside the
    qualifiers); an item it cannot read is kept raw with relation null."""
    out = []
    for item in (fm or {}).get("relations") or []:
        if isinstance(item, dict):
            verbs = [k for k in item if k not in REL_META]
            if len(verbs) == 1 and isinstance(item[verbs[0]], str):
                out.append({"relation": verbs[0], "target": item[verbs[0]],
                            **{k: item[k] for k in REL_META if k in item}})
                continue
        out.append({"relation": None, "raw": item})
    return out


def linked_ids(get):
    """Every record id a full read names: relation targets, inbound sources and, for a retired record, its heads."""
    rec = (get or {}).get("record") or {}
    ids = [(r["target"], "relation-target") for r in relations_out(rec.get("frontmatter")) if r.get("target")]
    ids += [(x["from"], "inbound") for x in rec.get("inbound") or [] if isinstance(x, dict) and x.get("from")]
    for h in (get or {}).get("now") or []:
        ids.append((h.get("id"), "retired-head"))
        for s in h.get("steps") or []:
            ids += [(s.get("from"), "retired-step"), (s.get("to"), "retired-step")]
    return [(i, how) for i, how in ids if isinstance(i, str) and i]


# ----------------------------------------------------------------------------------------------- records

def read_record(lab, rid, part):
    """One read of one record: the record itself, its sources or its revisions. Returns (result, error)."""
    body = {"id": rid} if part == "get" else {"id": rid, "section": part}
    try:
        return lab.call("research_get", body), None
    except LabError as e:
        return None, {"status": e.status, "error": str(e)}


def pass_over(lab, cache, seeds, head, workers, log):
    """Read every record reachable from the seeds at the memory's present head, reusing cache entries already read
    at `head`. Returns {id: route found by}, the ids that are not records (with why), and how many were re-read."""
    route, queue, missing, aliases, reread = {}, [], {}, {}, 0
    for rid, how in seeds:
        if rid not in route:
            route[rid] = how
            queue.append(rid)

    def one(rid):
        e = load_entry(cache, rid)
        if e and e.get("head") == head and e.get("get"):
            return rid, e, False
        got, err = read_record(lab, rid, "get")
        if err:
            return rid, {"id": rid, "error": err}, True
        key = common.digest(got, 32)
        if e and e.get("get_digest") == key:
            e["head"] = head                                # unchanged since it was read: sources and revisions stand
        else:
            e = {"id": rid, "get": got, "get_digest": key, "head": head}
        save_entry(cache, e)
        return rid, e, True

    with concurrent.futures.ThreadPoolExecutor(workers) as pool:
        while queue:
            batch, queue = queue, []
            for rid, e, fetched in pool.map(one, batch):
                reread += fetched
                if e.get("error"):
                    missing[rid] = e["error"]
                    continue
                actual = ((e["get"].get("record") or {}).get("id")) or rid
                if actual != rid:                           # a former id the service resolved to the card it became
                    aliases[rid] = actual
                    if actual not in route:
                        route[actual] = "resolved-former-id"
                        queue.append(actual)
                    continue
                for nid, how in linked_ids(e["get"]):
                    if nid not in route:
                        route[nid] = how
                        queue.append(nid)
            log(f"  read {len(route) - len(queue)} records, {len(queue)} more found")
    for rid in list(missing) + list(aliases):
        route.pop(rid, None)
    return route, missing, aliases, reread


def fill_sections(lab, cache, ids, head, workers, log):
    """Sources and revisions for every record that lacks them. A retired record's reviews are given only with its
    revisions, so those are read again when the head has moved since they were read. Returns the reads made."""
    todo = []
    for rid in ids:
        e = load_entry(cache, rid)
        for part in ("sources", "revisions"):
            stale = (part == "revisions" and "reviews" not in (e["get"].get("record") or {})
                     and e.get("revisions_head") != head)
            if part not in e or "error" in (e[part] or {}) or stale:
                todo.append((rid, part))

    def one(job):
        rid, part = job
        return rid, part, read_record(lab, rid, part)

    done = 0
    by_id = {}
    with concurrent.futures.ThreadPoolExecutor(workers) as pool:
        for rid, part, (got, err) in pool.map(one, todo):
            by_id.setdefault(rid, {})[part] = {"error": err} if err else got
            done += 1
            if done % 400 == 0:
                log(f"  {done}/{len(todo)} section reads")
    for rid, parts in by_id.items():
        e = load_entry(cache, rid)
        e.update(parts)
        if "revisions" in parts:
            e["revisions_head"] = head
        save_entry(cache, e)
    return len(todo)


def assemble(entry, current_ids, carried):
    """One line of records.jsonl from what the server gave. Returns (record, earlier texts for revisions.jsonl)."""
    rid, get = entry["id"], entry["get"]
    rec = dict(get.get("record") or {})
    fm = rec.get("frontmatter") or {}
    out = {k: v for k, v in rec.items() if k != "reviews"}
    out["relations_out"] = relations_out(fm)
    out["current"] = rid in current_ids
    if get.get("now") is not None:
        out["retired"] = True
        out["now"] = [{k: v for k, v in h.items() if k != "text"} for h in get["now"]]
    superseded = sorted({x["from"] for x in rec.get("inbound") or [] if x.get("relation") == "supersedes"})
    if superseded:
        out["superseded_by"] = superseded
    if carried.get(rid):
        out["carried_by"] = sorted(carried[rid], key=lambda c: common.canon(c))
    if get.get("maintained") is not None:
        out["maintained"] = get["maintained"]
    problems = []
    src = entry.get("sources")
    if isinstance(src, dict) and "error" not in src:
        out["citations"] = src.get("lean") or []
        out["origin_commissions"] = src.get("origin_commissions") or []
        out["source_commissions"] = src.get("source_commissions") or []
        for k in ("source_links", "pinned_source_reads"):
            if src.get(k):
                out[k] = src[k]
    else:
        problems.append("sources:" + str(((src or {}).get("error") or {}).get("error", "not read"))[:120])
    texts, reviews_by_revision = [], []
    rev = entry.get("revisions")
    if isinstance(rev, dict) and "error" not in rev:
        rows = []
        for r in rev.get("revisions") or []:
            t = r.get("text") if isinstance(r.get("text"), dict) else None
            row = {"id": r.get("revision"), **{k: v for k, v in (r.get("then") or {}).items() if v is not None}}
            if r.get("current"):
                row["current"] = True
            if r.get("reviews"):
                row["reviews"] = r["reviews"]
                reviews_by_revision += [dict(x, revision=r.get("revision")) for x in r["reviews"]]
            if t is None:
                row["text"] = "not found in the memory's history"
            elif not r.get("current"):
                body = t.get("body") or ""
                row["text"] = {"commit": t.get("commit"), "sha256": hashlib.sha256(body.encode("utf-8")).hexdigest(),
                               "chars": len(body), "title": t.get("title"), "grade": t.get("grade"),
                               "lean": len(t.get("lean") or [])}
                texts.append({"revision": r.get("revision"), **t})
            rows.append(row)
        out["revisions"] = rows
    else:
        problems.append("revisions:" + str(((rev or {}).get("error") or {}).get("error", "not read"))[:120])
    if "reviews" in rec:
        out["reviews"] = rec["reviews"]
    elif isinstance(rev, dict) and "error" not in rev:
        out["reviews"] = reviews_by_revision                # a retired record's reviews are given only by revision
    if rid in current_ids and "former_ids" not in out:
        out["former_ids"] = []                              # the service lists a current card's former ids, or none
    out["read"] = "ok" if not problems else "partial:" + ";".join(problems)
    return out, ({"id": rid, "texts": texts} if texts else None)


def carried_index(entries):
    """{old id: [{by, part, into, complete, preserves, because, note}]} from the successors' frontmatter."""
    out = {}
    for e in entries:
        fm = ((e.get("get") or {}).get("record") or {}).get("frontmatter") or {}
        for r in relations_out(fm):
            if r.get("relation") == "carries":
                out.setdefault(r["target"], []).append({"by": e["id"], **{k: v for k, v in r.items()
                                                                           if k not in ("relation", "target")}})
    return out


def pull_records(lab, cache, workers, log):
    """The whole population at one head. Returns a dict with the pinned head, the records and the accounting."""
    passes = []
    head = None
    for n in range(1, MAX_PASSES + 1):
        status = lab.call("research_status", attributed=False)
        head = status["head"]
        register = lab.call("research_view", {"name": "register"})
        current = register_ids(register.get("markdown"))
        log(f"pass {n}: head {head[:12]}, {status.get('records')} records, register lists {len(current)}")
        route, missing, aliases, reread = pass_over(lab, cache, [(i, "register") for i in current], head, workers, log)
        after = lab.call("research_status", attributed=False)
        passes.append({"head_before": head, "head_after": after["head"], "records_read_again": reread,
                       "found": len(route)})
        if after["head"] == head:
            break
        log(f"  the head moved to {after['head'][:12]} during the pass: reading again to compare")
    else:
        raise LabError(f"the memory's head moved during each of {MAX_PASSES} passes; no pass is pinned to one commit")
    section_reads = fill_sections(lab, cache, sorted(route), head, workers, log)
    final = lab.call("research_status", attributed=False)
    entries = [load_entry(cache, rid) for rid in sorted(route)]
    return {"head": head, "status": status, "status_after": final, "register": register, "current": current,
            "route": route, "missing": missing, "aliases": aliases, "passes": passes, "entries": entries,
            "section_reads": section_reads}


def reconcile(got, status):
    """The pulled population against the server's own count. Returns a list of differences (empty: reconciled)."""
    diffs = []
    kinds = {}
    for r in got:
        kinds[r.get("kind") or "?"] = kinds.get(r.get("kind") or "?", 0) + 1
    if len(got) != status.get("records"):
        diffs.append(f"records: pulled {len(got)}, the server counts {status.get('records')}")
    want = status.get("by_kind") or {}
    for k in sorted(set(kinds) | set(want)):
        if kinds.get(k, 0) != want.get(k, 0):
            diffs.append(f"kind {k}: pulled {kinds.get(k, 0)}, the server counts {want.get(k, 0)}")
    return diffs


# ----------------------------------------------------------------------------------------------- other inputs

def pull_sweep(lab, log):
    """Every candidate of the latest sweep with its ledger state. state="all" lists and marks nothing."""
    rows, offset, meta = [], 0, None
    while True:
        res = lab.call("sweep_candidates", {"state": "all", "limit": 100, "offset": offset})
        if meta is None:
            meta = {k: v for k, v in res.items() if k not in ("results", "offset")}
        page = res.get("results") or []
        rows += page
        offset += len(page)
        if not page or offset >= (res.get("total") or 0):
            break
    log(f"sweep: {len(rows)} candidates of {meta.get('total')}")
    return rows, meta


def pull_commissions(lab, workers, log):
    listing = lab.call("commission_status", {"commission": "list"}, attributed=False)

    def one(cid):
        try:
            res = lab.call("commission_status", {"commission": cid}, attributed=False)
        except LabError as e:
            return {"id": cid, "read": f"unread:{e}"}
        res.pop("predecessor", None)                        # the predecessor is listed under its own id
        return {"id": cid, "read": "ok", **res}

    with concurrent.futures.ThreadPoolExecutor(workers) as pool:
        rows = list(pool.map(one, listing.get("ids") or []))
    log(f"commissions: {len(rows)} listed, {sum(r['read'] != 'ok' for r in rows)} unread")
    return listing, rows


def atlas_editions():
    """The atlas' built editions (a list only; asking for an edition that is not built would start a build)."""
    try:
        with urllib.request.urlopen(f"{ATLAS}/api/editions", timeout=60) as r:
            return json.loads(r.read().decode("utf-8")), None
    except (OSError, ValueError) as e:
        return None, f"{type(e).__name__}: {e}"


# ----------------------------------------------------------------------------------------------- the pull

def field_counts(rows):
    counts = {}
    for r in rows:
        for k in r:
            counts[k] = counts.get(k, 0) + 1
    return dict(sorted(counts.items()))


def pull(lab, data=None, repo=None, workers=4, log=print, atlas=atlas_editions, clock=now_utc, *,
         rev="HEAD", atlas_ref="origin/atlas", design_ref=inputs_store.DEFAULT_DESIGN, foundation=None,
         foundation_id=None, foundation_identity=None, reuse_record_cache=False):
    data = common.private_root(data) if data else common.data_root()
    repo = pathlib.Path(repo or common.REPO)
    rev = inputs_store.commit(repo, rev)
    if foundation:
        inputs_store.foundation_source(foundation)
        inputs_store.foundation_id(foundation_id)
    elif foundation_id or foundation_identity:
        raise ValueError("foundation metadata requires --foundation")
    snapshots = data / "snapshot"
    snapshots.mkdir(mode=0o700, exist_ok=True)
    if snapshots.is_symlink():
        raise ValueError("snapshot directory must be inside the private data directory")
    with tempfile.TemporaryDirectory(dir=data, prefix=".pull-") as tmp:
        tmp = pathlib.Path(tmp)
        if reuse_record_cache:
            key = common.digest([lab.api, lab.attribution], 32)
            cache = common.private_root(data / ("pull-cache-" + key))
            if not cache.is_relative_to(data):
                raise ValueError("record cache must be inside the private data directory")
            with (cache / ".lock").open("a") as lock:
                fcntl.flock(lock, fcntl.LOCK_EX)
                return acquire(lab, snapshots, tmp, cache, repo, workers, log, atlas, clock, rev, atlas_ref,
                               design_ref, foundation, foundation_id, foundation_identity)
        return acquire(lab, snapshots, tmp, tmp / "cache", repo, workers, log, atlas, clock, rev, atlas_ref,
                       design_ref, foundation, foundation_id, foundation_identity)


def acquire(lab, snapshots, tmp, cache, repo, workers, log, atlas, clock, rev, atlas_ref, design_ref,
            foundation, foundation_id, foundation_identity):
    started = clock()
    got = pull_records(lab, cache, workers, log)
    head = got["head"]
    if not re.fullmatch(r"[0-9a-f]{40}", head):
        raise ValueError("research status did not return a full memory commit")
    snapshot_id = f"{head}-{uuid.uuid4().hex[:12]}"
    out = tmp / snapshot_id
    out.mkdir(mode=0o700)

    current_ids = set(got["current"])
    carried = carried_index(got["entries"])
    records, texts = [], []
    for e in got["entries"]:
        rec, old = assemble(e, current_ids, carried)
        records.append(rec)
        if old:
            texts.append(old)
    diffs = reconcile(records, got["status"])
    listed_not_read = sorted(current_ids - {r["id"] for r in records})
    unread = [{"id": rid, "listed_by": "register", "why": (got["missing"].get(rid) or {}).get("error", "not read")}
              for rid in listed_not_read]
    for u in unread:                                        # a record the register lists but no read returned
        records.append({"id": u["id"], "current": True, "read": "unread:" + str(u["why"])[:200]})
    dangling = [{"id": rid, "why": err.get("error"), "status": err.get("status")}
                for rid, err in sorted(got["missing"].items()) if rid not in current_ids]
    partial = sorted(r["id"] for r in records if str(r.get("read", "")).startswith("partial:"))

    inputs = {}

    def keep(name, obj, jsonl_key=None, note=None):
        path = out / name
        if jsonl_key:
            n = common.write_jsonl(path, obj, key=jsonl_key)
        else:
            common.write_json(path, obj)
            n = len(obj) if isinstance(obj, list) else None
        inputs[name] = {"sha256": inputs_store.sha256_file(path), **({"rows": n} if n is not None else {}),
                        **({"note": note} if note else {})}

    keep("records.jsonl", records, "id")
    keep("revisions.jsonl", texts, "id", note="earlier texts of revised records, by record id (research_get "
                                              "section=revisions); the current text is the record's body")
    keep("research_status.json", got["status"])
    keep("register.json", {"name": "register", "ids": got["current"]},
         note="the register view's ids in its order: the server's list of current records")

    not_obtained = []

    def attempt(what, fn):
        try:
            return fn()
        except (LabError, OSError, ValueError) as e:
            not_obtained.append({"what": what, "why": f"{type(e).__name__}: {e}"[:300]})
            log(f"{what}: not obtained ({e})")
            return None

    v = attempt("research_schema", lambda: lab.call("research_schema", attributed=False))
    if v is not None:
        keep("research_schema.json", v)
    v = attempt("lab_status", lambda: lab.call("status", attributed=False))
    if v is not None:
        keep("lab_status.json", v, note="deployed builds and the experimental structural index: its counts and the "
                                        "failures the server shows (the full unit list has no read route)")
        exp = (v.get("structural_index") or {}).get("experimental") if isinstance(v, dict) else None
        if exp is not None:
            keep("expindex.json", exp, note="the experimental index as lab_status reports it: counts and a capped "
                                            "list of the files it refuses, each with source, path and error")
    v = attempt("workspaces", lambda: lab.call("ws_list", attributed=False))
    if v is not None:
        keep("workspaces.json", v, note="every workspace, live and retired, as ws_list gives it; no file listing")
    v = attempt("sweep", lambda: pull_sweep(lab, log))
    if v is not None:
        keep("sweep.jsonl", v[0], "fingerprint", note="state='all': a listing that marks nothing")
        keep("sweep_run.json", v[1])
    v = attempt("commissions", lambda: pull_commissions(lab, workers, log))
    if v is not None:
        keep("commission_list.json", v[0])
        keep("commissions.jsonl", v[1], "id", note="commission_status without the returns' text")
    v = attempt("open_search", lambda: lab.call("research_search", {"query": "", "open": True, "limit": 200}))
    if v is not None:
        keep("open_search.json", v, note="what the server lists as open (cards and Open… sections), first 200; "
                                         "its count is over current records with retired ones folded into heads")
    editions, why = atlas() if atlas else (None, "not asked")
    if editions is not None:
        keep("atlas_editions.json", editions, note="built atlas editions (current cards only); none is fetched")
    else:
        not_obtained.append({"what": "atlas editions", "why": why})
    not_obtained.append({"what": "experimental index unit listing",
                         "why": "no read route: lab_status gives counts and a capped list of failures only"})
    not_obtained.append({"what": "former ids of retired records",
                         "why": "research_get lists former_ids for current cards only; the key map has no read route"})
    not_obtained.append({"what": "workspace file listings",
                         "why": "ws_list names workspaces; reading their files is a per-workspace Lean operation and "
                                "is left to the stage that resolves citations"})

    repo_pin = inputs_store.capture_repository(repo, out, records, rev, atlas_ref, design_ref)
    for name in ("atlas", "design"):
        if repo_pin[name] is None:
            not_obtained.append({"what": f"{name} Git input", "why": f"{repo_pin[name + '_ref']} was not captured"})
    tree = GitTree(out / "history.git", repo_pin["commit"])
    try:
        reg = registry(Files(tree)) or {}
    finally:
        tree.close()
    selected = inputs_store.capture_foundation(foundation, foundation_id, out, reg.get("native_manifest_sha256"),
                                               foundation_identity)
    if selected is None:
        not_obtained.append({"what": "foundation source", "why": "no explicit foundation was supplied"})
    elif "native_manifest_sha256" not in selected:
        not_obtained.append({"what": "foundation release verification",
                             "why": "selected Lean source has no native manifest; release label was supplied"})
    elif not reg.get("native_manifest_sha256"):
        not_obtained.append({"what": "foundation release verification",
                             "why": "the repository registry did not specify the adopted native manifest"})
    runtime = inputs_store.runtime(out)

    complete = not diffs and not unread
    by_route = {}
    for how in got["route"].values():
        by_route[how] = by_route.get(how, 0) + 1
    kinds = {}
    for r in records:
        kinds[r.get("kind") or "?"] = kinds.get(r.get("kind") or "?", 0) + 1
    pins = {
        "schema": inputs_store.SCHEMA, "snapshot_id": snapshot_id, "memory_commit": head,
        "pulled_at": clock(), "started_at": started, "api": lab.api, "attribution": lab.attribution,
        "instrument": inputs_store.instrument(), "runtime": runtime,
        "head": {"at_start": got["passes"][0]["head_before"], "pinned": head,
                 "at_end": got["status_after"]["head"], "passes": got["passes"],
                 "note": "the records are those of the pinned commit: the pass that read or compared every record "
                         "began and ended at it. at_end is the head after the sources and revisions were read; a "
                         "difference there is commission bookkeeping unless a later pull shows changed records."},
        "research_status": {k: got["status"].get(k) for k in ("records", "by_kind", "head", "service_sha256",
                                                              "active_release", "valid", "edition")},
        "records": {"pulled": len(records), "server_count": got["status"].get("records"), "by_kind": kinds,
                    "current": sum(bool(r.get("current")) for r in records),
                    "retired": sum(not r.get("current") for r in records),
                    "found_by": dict(sorted(by_route.items())), "reconciled": not diffs, "differences": diffs,
                    "unread": unread, "partly_read": partial, "linked_ids_not_read": dangling,
                    "former_ids_resolved": dict(sorted(got["aliases"].items())),
                    "complete": complete},
        "fields": {"available": field_counts(records),
                   "from": {"research_get": "id name title kind grade state version version_flag concepts file "
                                            "inbound frontmatter body revision reviews former_ids developments "
                                            "settlement checked_against version_source now maintained",
                            "research_get section=sources": "citations (its `lean`: lean and indexed_lean of the "
                                                            "frontmatter) origin_commissions source_commissions "
                                                            "source_links pinned_source_reads",
                            "research_get section=revisions": "revisions; reviews of a retired record",
                            "derived here from the above": "relations_out current retired superseded_by carried_by"},
                   "notes": ["former_ids: [] on a current record means the service listed none; the field is absent "
                             "on a retired record because the service does not give it there",
                             "reviews carry no text (the service omits it)",
                             "now[].text (the head's section) is dropped: it is the head's own body"]},
        "inputs": dict(sorted(inputs.items())),
        "repository": repo_pin, "foundations": [selected] if selected else [],
        "not_obtained": not_obtained, "calls": dict(sorted(lab.calls.items())),
    }
    common.write_json(out / "pins.json", pins)
    if complete:
        (out / "READY").write_text("", encoding="utf-8")
    inputs_store.seal(out)
    final = snapshots / snapshot_id
    out.rename(final)
    log(f"snapshot {head}: {len(records)} records ({pins['records']['current']} current, "
        f"{pins['records']['retired']} retired), server counts {got['status'].get('records')}")
    for d in diffs:
        log("DIFFERENCE " + d)
    for u in unread:
        log(f"UNREAD {u['id']}: {u['why']}")
    return pins, final


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--data", help="owner-private, durable directory (or $CASCADE_RECOVERY_DATA)")
    ap.add_argument("--api", help="explicit REST base for an existing authentication proxy (or $CASCADE_LAB_API)")
    ap.add_argument("--commission", required=True)
    ap.add_argument("--participant-id", required=True)
    ap.add_argument("--repo", required=True, help="repository checkout with full history")
    ap.add_argument("--rev", default="HEAD", help="repository revision to capture (default HEAD)")
    ap.add_argument("--atlas", default="origin/atlas", help="atlas ref to capture, or none")
    ap.add_argument("--design", default=inputs_store.DEFAULT_DESIGN, help="design ref to capture, or none")
    ap.add_argument("--foundation", help="explicit native bundle or Lean project directory")
    ap.add_argument("--foundation-id", help="release or bundle identifier of the selected foundation")
    ap.add_argument("--foundation-identity", help="server build identity.json to verify against the selected Lean project")
    ap.add_argument("--reuse-record-cache", action="store_true", help="reuse record reads for this API and attribution")
    ap.add_argument("--workers", type=int, default=4, help="concurrent requests, at most 4")
    a = ap.parse_args(argv)
    try:
        pins, out = pull(Lab(api=a.api, commission=a.commission, participant_id=a.participant_id), a.data, a.repo,
                         workers=max(1, min(4, a.workers)), rev=a.rev, atlas_ref=a.atlas, design_ref=a.design,
                         foundation=a.foundation, foundation_id=a.foundation_id,
                         foundation_identity=a.foundation_identity, reuse_record_cache=a.reuse_record_cache)
    except (LabError, OSError, ValueError, KeyError, TypeError) as e:
        ap.exit(1, f"pull: {e}\n")
    print(f"snapshot {out}")
    print(f"manifest sha256 {inputs_store.sha256_file(out / inputs_store.MANIFEST)}")
    print(f"records {pins['records']['pulled']}")
    print(f"current {pins['records']['current']}")
    print(f"retired {pins['records']['retired']}")
    print(f"unread {len(pins['records']['unread'])}")
    print(f"not_obtained {len(pins['not_obtained'])}")
    if not pins["records"]["complete"]:
        print("INCOMPLETE: the population does not reconcile with the server's count; no READY written",
              file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())

"""What each connected agent may do on the server, and the Owner's page that decides it.

The `ops` scope lets a connection reach the operations tools; it allows nothing by itself. Every operation asks
`require` for one capability, on one resource where the capability has them, and only the Owner grants those:

  a grant            capability[:resource] → when it ends (or no end), when and by whom it was given. It belongs to one
                     connection: an OAuth connection is its refresh-token family, so a grant follows it through every
                     renewal and ends with it, and a static token is its own id. Two Claude connections are two rows.
  who may grant      the Owner, signed in with GitHub on /ops/access or on the page that approves a connection, and root
                     on the server (cascade-admin). Nothing an agent can call adds or lengthens a grant: it may ask
                     (ops_access_request), look, and give one up (ops_access). An admin token has no exemption.
  sign-in            GitHub's web flow with state and PKCE, through the Cascade App. The only question asked is whether
                     GitHub's numeric account id is the one recorded when the App was set up. GitHub's token is used for
                     that one request and never stored. Until the App exists nobody can sign in, and the page says so.

A grant is checked when an operation starts. One that ends, or is revoked, afterwards stops the next operation and not
one already running.

State: access.json under core.store_lock("access"). Lock order is oauth, tokens, access; whoever holds `access` reads the
other two without their locks and never waits for them. Used, refused and changed grants go to usage/access/<month>.jsonl.
"""
from __future__ import annotations

import asyncio, base64, hashlib, hmac, html, json, os, re, secrets, time, urllib.parse, urllib.request
from contextlib import contextmanager

from starlette.requests import Request
from starlette.responses import HTMLResponse, RedirectResponse
from starlette.routing import Route

from . import core as C, usage as U

REPOS = ("cascade", "scheduler")
CAPABILITIES = {   # name: (what the Owner is told it allows, the resources it is granted on)
    "read": ("see status, health, logs and inventories", ()),
    "check": ("run checks, end-to-end tests, native checks and backup drills", ()),
    "land": ("put a verified commit on main", (*REPOS, "server")),
    "deploy": ("deploy a commit that is on main", REPOS),
    "recover": ("roll back to the last known-good release", REPOS),
    "branches": ("delete branches after a preview", ("cascade", "cascade-publication", "scheduler")),
    "services": ("restart a listed service; clean up disk after a preview", ()),
    "commissions": ("delete a commission", ()),
    "github": ("apply a listed repository setting that keeps or strengthens protection", ()),
}
KEYS = tuple(f"{c}:{r}" if r else c for c, (_, rs) in CAPABILITIES.items() for r in (rs or (None,)))
# What a connection approved on the server itself gets (connect-code --ops, token create NAME ops).
BASE = ("read", "check", "deploy:cascade", "deploy:scheduler")
MAX_HOURS = 8760
REQUEST_TTL, REQUEST_KEEP, MAX_PENDING = 3 * 86400, 7 * 86400, 5
SESSION_TTL, SIGNIN_TTL = 1800, 600
GITHUB = C.REPO_SNAPSHOT / "CascadeServer/config/github.json"
LOGIN = C.STATE / "secrets" / "github-app-login.json"
STORE = C.STATE / "access.json"
LOG = U.USAGE / "access"
OWNER_COOKIE, SIGNIN_COOKIE, NEXT_COOKIE = "__Host-cascade-owner", "__Host-cascade-signin", "__Host-cascade-next"


# ------------------------------------------------------------------------------------------------ the store

def _load():
    try:
        d = json.loads(STORE.read_text()) if STORE.exists() else {}
        return {"connections": dict(d.get("connections", {})), "requests": dict(d.get("requests", {})),
                "migrated_at": d.get("migrated_at")}
    except (OSError, ValueError, TypeError, AttributeError) as e:
        raise C.GatewayError(f"the permissions store cannot be read, so nothing is allowed ({type(e).__name__})")


@contextmanager
def _txn():
    """Read-modify-write under the lock; written only when the body calls `changed()` (as oauth._txn)."""
    with C.store_lock("access"):
        d, state = _load(), {"write": False}
        yield d, lambda: state.__setitem__("write", True)
        if state["write"]:
            now = time.time()
            d["requests"] = {k: r for k, r in d["requests"].items() if now - r["asked"] < REQUEST_KEEP}
            C.atomic_json(STORE, d)
            os.chmod(STORE, 0o600)


_READS: dict = {}


def _log(event, conn, name, key=None, **more):
    """One line per use, refusal or change. Never raises: a full disk must not stop the operation that frees it."""
    try:
        if event == "used" and key == "read":           # status is polled; one line in ten minutes says it is in use
            if time.time() - _READS.get(conn, 0) < 600:
                return
            _READS[conn] = time.time()
        LOG.mkdir(parents=True, exist_ok=True)
        rec = {"at": C.now(), "event": event, "connection": conn, "name": name, **({"permission": key} if key else {}), **more}
        with open(LOG / time.strftime("%Y-%m.jsonl", time.gmtime()), "a", encoding="utf-8") as f:
            f.write(json.dumps(rec, sort_keys=True) + "\n")
    except OSError as e:
        print(f"access record failed: {type(e).__name__}: {e}", flush=True)


def _history():
    out = []
    for f in sorted(LOG.glob("*.jsonl"))[-2:] if LOG.exists() else ():
        for line in f.read_text(encoding="utf-8", errors="replace").splitlines():
            try:
                out.append(json.loads(line))
            except ValueError:
                continue
    return out


# ------------------------------------------------------------------------------------------- what is granted

def short(conn) -> str:
    """The name by which a person tells two connections apart; the same on the page, in ops_access and in the deploy log."""
    return hashlib.sha256((conn or "").encode()).hexdigest()[:8]


def actor(p: C.Principal) -> str:
    """How an operation's record names its connection, in the characters cascade-ops takes. Every claude.ai connection
    has one name, so the id goes with it."""
    name = re.sub(r"[^A-Za-z0-9._:-]", "_", p.name)
    return name[:64] if p.connection in ("", p.token_id) else f"{name[:55]}:{short(p.connection)}"


def _live(g, now=None):
    end = g.get("expires_at", 0) if isinstance(g, dict) else 0           # a grant without the field has ended
    return g if end is None or end > (now or time.time()) else None


def _iso(t):
    return "no end" if t is None else time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(t))


def key_of(capability, resource=None) -> str:
    if capability not in CAPABILITIES:
        raise C.GatewayError(f"capability: one of {', '.join(CAPABILITIES)}")
    resources = CAPABILITIES[capability][1]
    if resource not in (resources or (None,)):
        raise C.GatewayError(f"{capability} is granted " + (f"on one of {', '.join(resources)}" if resources else "without a resource"))
    return f"{capability}:{resource}" if resource else capability


def require(p: C.Principal, capability: str, resource: str | None = None) -> dict:
    """The grant that lets this connection do this, or a refusal naming what is missing and the one call that asks for it."""
    key = key_of(capability, resource)
    if not C.has(p, "ops") or not p.connection:
        _log("refused", p.connection, p.name, key, why="no ops scope")
        raise C.Forbidden(f"'{key}' needs an ops connection, and this one has no ops scope: connect to Cascade Ops "
                          "(https://api.cascadelab.dev/ops/mcp)")
    g = _load()["connections"].get(p.connection, {}).get("grants", {}).get(key)
    if g is None or _live(g) is None:
        why = "is not granted" if g is None else f"ended {_iso(g.get('expires_at', 0))}"
        _log("refused", p.connection, p.name, key, why=why)
        on = f", resources=['{resource}']" if resource else ""
        raise C.Forbidden(f"the permission '{key}' {why} for this connection ({p.name}, {short(p.connection)}). Only the Owner grants "
                          f"it: ops_access_request(capabilities=['{capability}']{on}, reason='…') gives a link to approve on a phone")
    _log("used", p.connection, p.name, key)
    return {"capability": capability, "resource": resource, **g}


def describe(p: C.Principal) -> dict:
    """What this connection holds, until when, and what it does not."""
    held = {k: g for k, g in _load()["connections"].get(p.connection, {}).get("grants", {}).items() if k in KEYS and _live(g)}
    if not C.has(p, "ops"):
        held = {}
    return {"connection": p.name, "id": short(p.connection), "may": {k: _iso(held[k]["expires_at"]) for k in KEYS if k in held},
            "not_granted": [k for k in KEYS if k not in held],
            "to_ask": "ops_access_request(capabilities, resources, hours, reason) gives a link for the Owner to approve"}


def start(conn: str, name: str, grants: dict, by: str):
    """Record a new connection's grants ({key: when it ends, or None}). For the approval page's token exchange and for
    cascade-admin; no tool reaches it."""
    if not conn or set(grants) - set(KEYS):
        raise C.GatewayError("unknown connection or permission")
    with _txn() as (d, changed):
        d["connections"][conn] = {"name": name, "rev": 1, "since": C.now(), "grants": {
            k: {"expires_at": end, "granted_at": C.now(), "by": by, "note": ""} for k, end in grants.items()}}
        changed()
    for k, end in grants.items():
        _log("granted", conn, name, k, by=by, until=_iso(end))


def forget(conn: str, why="ended"):
    """The connection has ended: its grants and its open requests go with it."""
    if not conn:
        return
    with _txn() as (d, changed):
        gone = d["connections"].pop(conn, None)
        asked = [k for k, r in d["requests"].items() if r["connection"] == conn]
        for k in asked:
            del d["requests"][k]
        if gone or asked:
            changed()
    if gone:
        _log(why, conn, gone.get("name"))


def migrate():
    """Once: every connection that holds `ops` when grants arrive gets exactly what `ops` let it do (BASE).

    Both stores are marked, so a lost or restored access.json does not hand it out again to connections the Owner has
    since narrowed: without its file a connection holds nothing."""
    from . import oauth as O
    with O._txn() as (o, changed):
        if o.get("access_migrated_at"):
            return 0
        for r in o["refresh"].values():       # a connection older than families gets one now, for its grants to follow
            if "ops" in r["scopes"] and not r.get("family"):
                r["family"] = "fam_" + secrets.token_urlsafe(12)
        given = []
        with _txn() as (d, changed_access):
            if not d["migrated_at"]:
                for c in connections(o):
                    if c["ops"] and c["id"] not in d["connections"]:
                        d["connections"][c["id"]] = {"name": c["name"], "rev": 1, "since": C.now(), "grants": {
                            k: {"expires_at": None, "granted_at": C.now(), "by": "migration", "note": "held as `ops`"} for k in BASE}}
                        given.append(c)
                d["migrated_at"] = C.now(); changed_access()
        o["access_migrated_at"] = C.now(); changed()
    for c in given:
        _log("migrated", c["id"], c["name"], permissions=list(BASE))
    return len(given)


def connections(o=None) -> list[dict]:
    """Every live connection: OAuth families and static tokens, those that may operate the server first."""
    from . import oauth as O
    o, now, fams, out = o or O._load(), time.time(), {}, []
    for r in o["refresh"].values():
        if r.get("family") and r["expires_at"] > now:
            fams.setdefault(r["family"], []).append(r)
    for fam, rs in fams.items():
        r = max(rs, key=lambda x: (not x.get("superseded_at"), x.get("issued_at") or ""))
        client = o["clients"].get(r["client_id"], {})
        hosts = sorted({urllib.parse.urlparse(u).netloc for u in client.get("redirect_uris", [])})
        out.append({"id": fam, "name": r["client_name"], "kind": "oauth", "client_id": r["client_id"], "hosts": hosts,
                    "scopes": r["scopes"], "ops": "ops" in r["scopes"], "seen": r.get("issued_at")})
    for tid, t in C.load_tokens().items():
        if t.get("kind") != "oauth" and not t.get("revoked_at") and not (t.get("expires_at") and t["expires_at"] < now):
            out.append({"id": tid, "name": t["name"], "kind": "token", "client_id": None, "hosts": [], "scopes": t["scopes"],
                        "ops": bool({"ops", "admin"} & set(t["scopes"])), "seen": t.get("created_at")})
    return sorted(out, key=lambda c: (not c["ops"], c["name"].lower(), c["id"]))


# --------------------------------------------------------------------------------------- what an agent may call

def plain(text, most=300) -> str:
    """One line of printable characters: no control or direction marks in what the Owner reads."""
    return " ".join("".join(c if c.isprintable() else " " for c in str(text or "")).split())[:most]


def ask(p: C.Principal, capabilities, resources=None, hours=None, reason="") -> dict:
    from . import oauth as O
    if not C.has(p, "ops") or not p.connection:
        raise C.Forbidden("only an ops connection can ask: connect to Cascade Ops (https://api.cascadelab.dev/ops/mcp)")
    lists = lambda v: isinstance(v, list) and v and all(isinstance(x, str) for x in v)  # noqa: E731
    if not lists(capabilities) or not (resources is None or lists(resources)):
        raise C.GatewayError("capabilities and resources: lists of names; leave resources out for all a capability has")
    if hours is not None and (isinstance(hours, bool) or not isinstance(hours, (int, float)) or not 0 < hours <= MAX_HOURS):
        raise C.GatewayError(f"hours: up to {MAX_HOURS}, or leave it out for a permission without an end")
    reason = plain(reason)
    if len(reason) < 8:
        raise C.GatewayError("reason: say in a sentence what you need it for; the Owner reads it")
    keys, unused = [], set(resources or ())
    for c in capabilities:
        if c not in CAPABILITIES:
            key_of(c)
        of = CAPABILITIES[c][1]
        chosen = [r for r in of if resources is None or r in resources]
        if of and not chosen:
            key_of(c, (resources or [None])[0])
        unused -= set(chosen)
        keys += [key_of(c, r) for r in chosen] if of else [c]
    if unused:
        raise C.GatewayError(f"none of these capabilities has the resource {', '.join(sorted(unused))}")
    now = time.time()
    with _txn() as (d, changed):
        held = d["connections"].get(p.connection, {}).get("grants", {})
        until = float("inf") if hours is None else now + 3600 * hours
        need = [k for k in KEYS if k in keys and not ((g := _live(held.get(k))) and (g["expires_at"] is None or g["expires_at"] >= until))]
        if not need:
            return {"granted_already": True, **describe(p)}
        mine = {k: r for k, r in d["requests"].items() if r["connection"] == p.connection and _pending(r, now)}
        rid = next((k for k, r in mine.items() if r["keys"] == need and r["hours"] == hours), None)
        if rid is None:
            if len(mine) >= MAX_PENDING:
                raise C.GatewayError(f"{MAX_PENDING} of your requests wait for the Owner; let one be answered first (ops_access)")
            rid = secrets.token_urlsafe(9)
            d["requests"][rid] = {"connection": p.connection, "name": p.name, "keys": need, "hours": hours, "reason": reason,
                                  "asked": now, "state": "pending"}
            changed()
            _log("asked", p.connection, p.name, permissions=need, hours=hours, request=rid)
    return {"request": rid, "asks_for": need, "hours": hours, "link": f"{O.ISSUER}/ops/access?request={rid}",
            "next": "give the Owner the link: they sign in with GitHub and decide. It grants nothing by itself and is no use to "
                    "anyone else. ops_access() shows the answer; no reconnection or new session is needed",
            **({"setup_needed": SETUP} if login_config() is None else {})}


def own(p: C.Principal, give_up=None) -> dict:
    if give_up is not None:
        if not isinstance(give_up, list) or not give_up or any(k not in KEYS for k in give_up):
            raise C.GatewayError(f"give_up: a list from {', '.join(KEYS)}")
        with _txn() as (d, changed):
            c = d["connections"].get(p.connection, {"grants": {}})
            gone = [k for k in dict.fromkeys(give_up) if c["grants"].pop(k, None)]
            if gone:
                c["rev"] = c.get("rev", 0) + 1; changed()
        for k in gone:
            _log("given up", p.connection, p.name, k)
    now = time.time()
    rs = [{"request": k, "asks_for": r["keys"], "state": "pending" if _pending(r, now) else "unanswered" if r["state"] == "pending" else r["state"],
           "asked_at": _iso(r["asked"])} for k, r in _load()["requests"].items() if r["connection"] == p.connection]
    return {**describe(p), "requests": rs}


def _pending(r, now=None):
    return r["state"] == "pending" and (now or time.time()) - r["asked"] < REQUEST_TTL


# --------------------------------------------------------------------------------------- what the Owner decides

def _end(choice, now):
    """When a choice made on the page ends: a number of hours, or `always`."""
    if choice == "always":
        return None
    try:
        hours = float(choice)
    except (TypeError, ValueError):
        hours = 0
    if not 0 < hours <= MAX_HOURS:
        raise C.GatewayError("choose how long each permission lasts")
    return now + 3600 * hours


def choices(form) -> dict:
    """{key: choice} from the page's selects; `no` is left out."""
    got = {k: str(form.get(f"p:{k}") or "no") for k in KEYS}
    return {k: v for k, v in got.items() if v != "no"}


def _write(c, key, end, by, note, now):
    c["grants"][key] = {"expires_at": end, "granted_at": _iso(now), "by": by, "note": note}


def _is_live(conn):
    return any(c["id"] == conn and c["ops"] for c in connections())


def decide(rid: str, picked: dict, by: str) -> str:
    """Answer a request once, with some, all or none of what it asked for. Never shortens what the connection holds."""
    now = time.time()
    with _txn() as (d, changed):
        r = d["requests"].get(rid)
        if r is None or not _pending(r, now):
            raise C.GatewayError("this request is closed: it was answered, it lapsed, or its connection's permissions were changed")
        if set(picked) - set(r["keys"]):
            raise C.GatewayError("only what was asked for can be granted here")
        ends = {k: _end(v, now) for k, v in picked.items()}
        if picked and not _is_live(r["connection"]):
            raise C.GatewayError("this connection has ended; nothing was granted")
        c = d["connections"].setdefault(r["connection"], {"name": r["name"], "rev": 0, "since": C.now(), "grants": {}})
        for k, end in ends.items():
            old = _live(c["grants"].get(k))
            if not old or old["expires_at"] is not None and (end is None or end > old["expires_at"]):
                _write(c, k, end, by, r["reason"], now)
        c["rev"] = c.get("rev", 0) + 1
        r["state"] = "denied" if not picked else "granted" if set(picked) == set(r["keys"]) else "granted in part"
        changed()
    for k, end in ends.items():
        _log("granted", r["connection"], r["name"], k, by=by, until=_iso(end), request=rid)
    if not picked:
        _log("denied", r["connection"], r["name"], by=by, permissions=r["keys"], request=rid)
    return r["state"]


def change(conn: str, picked: dict, rev: int | None, by: str):
    """Make a connection's grants what the form says. `rev` is what the form was drawn from: if anything has changed since,
    nothing is written, so an old tab cannot bring back what was revoked (None: whatever it is now, for revoking all).
    Open requests close with a change that revokes."""
    now = time.time()
    with _txn() as (d, changed):
        c = d["connections"].get(conn, {"name": None, "rev": 0, "since": C.now(), "grants": {}})
        if rev is not None and c.get("rev", 0) != rev:
            raise C.GatewayError("this connection's permissions changed while the page was open; look again and repeat")
        live = next((x for x in connections() if x["id"] == conn and x["ops"]), None)
        if picked and live is None:
            raise C.GatewayError("this connection has ended; nothing was granted")
        c["name"] = c["name"] or live and live["name"]
        before = {k: g for k, g in c["grants"].items() if _live(g, now)}
        if any(v == "keep" and k not in before for k, v in picked.items()):
            raise C.GatewayError("a permission ended while the page was open; look again and repeat")
        ends = {k: _end(v, now) for k, v in picked.items() if v != "keep"}
        c["grants"] = {k: before[k] for k in picked if k in before}
        for k, end in ends.items():
            _write(c, k, end, by, "", now)
        gone = [k for k in before if k not in picked]
        if gone:
            for r in d["requests"].values():
                if r["connection"] == conn and _pending(r, now):
                    r["state"] = "closed"
        c["rev"] = c.get("rev", 0) + 1
        d["connections"][conn] = c
        changed()
    for k, end in ends.items():
        _log("granted", conn, c["name"], k, by=by, until=_iso(end))
    for k in gone:
        _log("revoked", conn, c["name"], k, by=by)


def disconnect(conn: str, by: str):
    from . import oauth as O
    forget(conn, "disconnected")          # first the grants, then the credentials: an interruption leaves less, not more
    O.end(conn)
    _log("disconnected by", conn, None, by=by)


# --------------------------------------------------------------------------------------------- the Owner's sign-in

SETUP = ("The Cascade GitHub App has not been set up on this server, so the Owner cannot sign in here yet and nothing can be granted "
         "from this page. Ask an agent on Cascade Ops to start the App's setup; until then connections are approved on the server "
         "with `cascade-admin connect-code --ops`.")
_SESSIONS: dict = {}       # digest of the cookie → {expires, csrf, login}; a restart signs the Owner out
_SPENT: dict = {}          # digest of a used sign-in state → when it would have lapsed


def login_config() -> dict | None:
    """The App's client and the Owner's numeric GitHub id, or None: anything missing or odd means nobody signs in."""
    try:
        d = {**json.loads(LOGIN.read_text()), "github": {k: v for k, v in json.loads(GITHUB.read_text()).items() if k in ("authorize", "token", "user")}}
        ok = all(isinstance(d.get(k), str) and d[k] for k in ("client_id", "client_secret")) and type(d.get("owner_id")) is int and d["owner_id"] > 0 \
            and len(d["github"]) == 3
        return d if ok else None
    except (OSError, ValueError, TypeError, AttributeError):
        return None


def session(request: Request) -> dict | None:
    """The Owner's session behind this request's cookie. A bearer token never counts here."""
    s, cfg = _SESSIONS.get(hashlib.sha256(request.cookies.get(OWNER_COOKIE, "").encode()).hexdigest()), login_config()
    return s if s and cfg and s["expires"] > time.time() and s["owner_id"] == cfg["owner_id"] else None


def owner_post(request: Request, form) -> dict:
    """The session of a form the Owner sent from our own page; a refusal otherwise."""
    from . import oauth as O
    s = session(request)
    if s is None:
        raise C.Forbidden("you are signed out; sign in and repeat")
    origin, site = request.headers.get("origin"), request.headers.get("sec-fetch-site")
    if not hmac.compare_digest(str(form.get("csrf") or "").encode(), s["csrf"].encode()) or origin not in (None, O.ISSUER) \
            or site not in (None, "same-origin"):
        raise C.Forbidden("this form did not come from the Owner's page; nothing was done")
    return s


NEXT_RE = re.compile(r"/ops/access(\?request=[\w-]{1,40})?|/ops/setup(/[\w-]{1,80})*(\?nonce=[\w-]{1,120})?|/oauth/authorize\?req=[\w.=-]{1,3400}")


def _next(path):
    return path if isinstance(path, str) and NEXT_RE.fullmatch(path) else "/ops/access"


def signin_link(path) -> str:
    return "/ops/access/signin?" + urllib.parse.urlencode({"next": _next(path)})


def _cookie(resp, name, value, age):
    resp.set_cookie(name, value, max_age=age, path="/", secure=True, httponly=True, samesite="lax")
    return resp


def _b64(raw):
    return base64.urlsafe_b64encode(raw).rstrip(b"=").decode()


async def signin(request: Request):
    from . import oauth as O
    cfg, path = login_config(), _next(request.query_params.get("next"))
    if cfg is None:
        return shell("Setup needed", f"<p>{html.escape(SETUP)}</p>", 503)
    if session(request):
        return RedirectResponse(path, 303)
    state, verifier = secrets.token_urlsafe(24), secrets.token_urlsafe(48)
    r = RedirectResponse(cfg["github"]["authorize"] + "?" + urllib.parse.urlencode({
        "client_id": cfg["client_id"], "redirect_uri": f"{O.ISSUER}/ops/access/callback", "state": state, "allow_signup": "false",
        "code_challenge": _b64(hashlib.sha256(verifier.encode()).digest()), "code_challenge_method": "S256"}), 303,
        headers={"Cache-Control": "no-store"})
    _cookie(r, SIGNIN_COOKIE, O._sign({"use": "signin", "state": state, "verifier": verifier, "exp": time.time() + SIGNIN_TTL}), SIGNIN_TTL)
    return _cookie(r, NEXT_COOKIE, path, SIGNIN_TTL)


def _github_id(cfg, code, verifier, redirect_uri) -> int:
    """The numeric id of the account that signed in. The token GitHub gives for it lives only in this function."""
    head = {"Accept": "application/json", "User-Agent": "cascade-ops"}
    body = urllib.parse.urlencode({"client_id": cfg["client_id"], "client_secret": cfg["client_secret"], "code": code,
                                   "redirect_uri": redirect_uri, "code_verifier": verifier}).encode()
    with urllib.request.urlopen(urllib.request.Request(cfg["github"]["token"], body, head), timeout=10) as r:
        got = json.loads(r.read(65536)).get("access_token")
    if not isinstance(got, str) or not got:
        raise ValueError("GitHub gave no token")
    with urllib.request.urlopen(urllib.request.Request(cfg["github"]["user"], headers={**head, "Authorization": f"Bearer {got}"}), timeout=10) as r:
        who = json.loads(r.read(262144)).get("id")
    if type(who) is not int:
        raise ValueError("GitHub gave no account id")
    return who


async def callback(request: Request):
    from . import oauth as O
    cfg, q, now = login_config(), request.query_params, time.time()
    held = O._unsign(request.cookies.get(SIGNIN_COOKIE, ""), "signin")
    state, path = q.get("state") or "", _next(request.cookies.get(NEXT_COOKIE))

    def no(why, text, status=400):
        if status != 400:                 # only what GitHub answered: anyone can send the rest, as often as they like
            _log("sign-in refused", None, None, why=why)
        r = shell("Not signed in", f"<p>{html.escape(text)}</p><p><a class=button href=\"{html.escape(signin_link(path))}\">Sign in again</a></p>", status)
        r.delete_cookie(SIGNIN_COOKIE, path="/", secure=True, httponly=True, samesite="lax")
        return r
    if cfg is None:
        return shell("Setup needed", f"<p>{html.escape(SETUP)}</p>", 503)
    for k in [k for k, end in _SPENT.items() if end < now]:
        del _SPENT[k]
    mark = hashlib.sha256(state.encode()).hexdigest()
    if held is None or not state or not hmac.compare_digest(held["state"].encode(), state.encode()) or mark in _SPENT:
        return no("state", "This sign-in was not started in this browser, was used already, or took longer than ten minutes.")
    _SPENT[mark] = held["exp"]
    if not q.get("code"):
        return no("cancelled", "GitHub did not complete the sign-in.")
    try:
        who = await asyncio.to_thread(_github_id, cfg, q["code"], held["verifier"], f"{O.ISSUER}/ops/access/callback")
    except Exception as e:  # noqa: BLE001 — whatever failed, nobody is signed in
        return no(f"github: {type(e).__name__}", "GitHub could not confirm who you are. Try again in a moment.", 502)
    if who != cfg["owner_id"]:
        return no(f"account {who}", "This page belongs to the server's Owner, and you are signed in to GitHub as someone else.", 403)
    for k in [k for k, s in _SESSIONS.items() if s["expires"] < now]:
        del _SESSIONS[k]
    token = secrets.token_urlsafe(32)
    _SESSIONS[hashlib.sha256(token.encode()).hexdigest()] = {"expires": now + SESSION_TTL, "csrf": secrets.token_urlsafe(24), "owner_id": who,
                                                             "login": plain(cfg.get("owner_login") or "Owner", 60)}
    _log("signed in", None, None, by=cfg.get("owner_login"))
    r = _cookie(RedirectResponse(path, 303, headers={"Cache-Control": "no-store"}), OWNER_COOKIE, token, SESSION_TTL)
    for name in (SIGNIN_COOKIE, NEXT_COOKIE):
        r.delete_cookie(name, path="/", secure=True, httponly=True, samesite="lax")
    return r


# ------------------------------------------------------------------------------------------------------- pages

STYLE = """:root{color-scheme:light dark}body{font:17px/1.5 system-ui,sans-serif;max-width:36rem;margin:0 auto;padding:1rem;
color:CanvasText;background:Canvas}h1{font-size:1.4rem}h2{font-size:1.1rem;margin:0 0 .3rem}.box{border:1px solid #8886;border-radius:10px;
padding:.9rem 1rem;margin:1rem 0}.ask{border:2px solid #c77700}label{display:block;margin:.6rem 0}small,.dim{opacity:.72}
select,button,.button,input[type=text]{font:inherit;min-height:2.75rem;border-radius:8px;border:1px solid #8888;padding:.4rem .7rem;
box-sizing:border-box}select,input[type=text]{width:100%}button,.button{display:inline-block;cursor:pointer;margin:.4rem .4rem 0 0;
text-decoration:none;color:inherit}.go{background:#0a5c36;color:#fff}.stop{background:#a40000;color:#fff}.err{color:#d33;font-weight:600}
.ok{color:#2a8f57;font-weight:600}input[type=checkbox]{width:1.3rem;height:1.3rem;vertical-align:-.25rem}blockquote{margin:.5rem 0;
padding-left:.8rem;border-left:3px solid #8888}code{overflow-wrap:anywhere}ul{padding-left:1.1rem}"""


def shell(title, body, status=200, form_action="") -> HTMLResponse:
    """Every page the Owner acts on: never stored, framed or scripted. `form_action` names the one other origin a form may lead to."""
    return HTMLResponse(f'<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">'
                        f"<title>{html.escape(title)}</title><style>{STYLE}</style></head><body><h1>{html.escape(title)}</h1>{body}</body></html>", status, {
        "Cache-Control": "no-store", "X-Frame-Options": "DENY", "X-Content-Type-Options": "nosniff", "Referrer-Policy": "same-origin",
        "Content-Security-Policy": "default-src 'none'; style-src 'unsafe-inline'; base-uri 'none'; frame-ancestors 'none'; "
                                   f"form-action 'self' {form_action}".rstrip()})


def words(key) -> str:
    c, _, r = key.partition(":")
    return f"<b>{c}{' · ' + r if r else ''}</b> <small>{CAPABILITIES[c][0]}{": code this server runs, these permissions included" if key == "land:server" else ""}</small>"


def _span(hours):
    n, unit = (hours / 24, "day") if hours >= 24 and hours % 24 == 0 else (hours, "hour")
    return f"{n:g} {unit}{'' if n == 1 else 's'}"


def rows(keys, held=None, default=None, asked=None) -> str:
    """One select a permission: no, as it stands, or for how long. `default`: {key: the choice shown first}."""
    out = []
    for k in keys:
        g, first = _live((held or {}).get(k)), (default or {}).get(k)
        opts = [("no", "No")] + ([("keep", "Yes, as now: " + ("no end" if g["expires_at"] is None else "until " + _when(g["expires_at"])))] if g else [])
        spans = sorted({1, 8, 24, 168, 720} | ({asked} if asked else set()))
        opts += [(f"{h:g}", f"For {_span(h)}" + (" (as asked)" if h == asked else "")) for h in spans] + [("always", "Until I revoke it")]
        first = first or ("keep" if g else "no")
        out.append(f'<label>{words(k)}<select name="p:{k}">' + "".join(
            f'<option value="{v}"{" selected" if v == first else ""}>{html.escape(t)}</option>' for v, t in opts) + "</select></label>")
    return "".join(out)


def _when(t):
    return time.strftime("%-d %b %Y %H:%M UTC", time.gmtime(t))


def _hidden(s, **fields):
    return "".join(f'<input type="hidden" name="{k}" value="{html.escape(str(v))}">' for k, v in {"csrf": s["csrf"], **fields}.items())


def who_is(name, client_id, hosts) -> str:
    """A connection as the server knows it. Its name is whatever it called itself, so where it sends its answers stands beside it."""
    said = f"<b>{html.escape(plain(name, 100))}</b> <small>(the name it gave itself)</small>"
    where = ", ".join(f"<code>{html.escape(plain(h, 300))}</code>" for h in hosts) or "no address"
    return f"{said}<br><small>returns to</small> {where}" + (f"<br><small>client <code>{html.escape(plain(client_id, 200))}</code></small>" if client_id else "")


def _identity(c, conn):
    if c is None:
        return f"<p>A connection that has ended <small>({short(conn)})</small></p>"
    told = who_is(c["name"], c["client_id"], c["hosts"]) if c["kind"] == "oauth" else f"<b>{html.escape(c['name'])}</b> <small>a token made on the server</small>"
    return f"<p>{told}<br><small>connection <code>{short(conn)}</code></small></p>"


def _overview(s, focus=None, note="", error="", status=200):
    d, live, log, now = _load(), connections(), _history(), time.time()
    by_id = {c["id"]: c for c in live}
    out = [f'<p class="ok">{html.escape(note)}</p>' if note else "", f'<p class="err">{html.escape(error)}</p>' if error else "",
           f'<p class="dim">Signed in as {html.escape(s["login"])}. Times are UTC.</p>']
    waiting = sorted(((k, r) for k, r in d["requests"].items() if _pending(r, now)), key=lambda x: (x[0] != focus, -x[1]["asked"]))
    if focus and focus not in dict(waiting):
        out.append('<p class="err">The request in this link is closed or unknown. Nothing is waiting under it.</p>')
    for rid, r in waiting:
        held = d["connections"].get(r["connection"], {}).get("grants", {})
        first = {k: "always" if r["hours"] is None else f"{r['hours']:g}" for k in r["keys"]}
        out.append(f'<div class="box ask"><h2>A connection asks for permission</h2>{_identity(by_id.get(r["connection"]), r["connection"])}'
                   f'<p>It says why <small>(its own words, {_when(r["asked"])})</small>:</p><blockquote>{html.escape(r["reason"])}</blockquote>'
                   f'<form method="post" action="/ops/access">{_hidden(s, request=rid)}'
                   f'{rows(r["keys"], {}, first, r["hours"])}'
                   + "".join(f'<p class="dim">It holds {k} now, until {_when(g["expires_at"])}.</p>' for k in r["keys"] if (g := _live(held.get(k))) and g["expires_at"])
                   + '<button class="go" name="do" value="approve">Approve</button><button class="stop" name="do" value="deny">Deny</button></form></div>')
    for c in live:
        if not c["ops"]:
            continue
        e = d["connections"].get(c["id"], {"grants": {}, "rev": 0})
        mine = [x for x in log if x.get("connection") == c["id"]]
        used = next((x for x in reversed(mine) if x["event"] == "used"), None)
        held = [k for k in KEYS if _live(e["grants"].get(k), now)]
        recent = "".join(f"<li>{html.escape(x['at'])} {html.escape(x['event'])} {html.escape(str(x.get('permission') or ', '.join(x.get('permissions', []))))}</li>"
                         for x in mine[-8:][::-1])
        out.append(f'<div class="box">{_identity(c, c["id"])}<p>May: {", ".join(held) or "nothing"}<br><small>last used '
                   f'{html.escape(used["at"] + " (" + used.get("permission", "") + ")") if used else "never, since records began"}; credential renewed '
                   f'{html.escape(str(c["seen"] or "unknown"))}</small></p><details><summary>Change permissions</summary>'
                   f'<form method="post" action="/ops/access">{_hidden(s, connection=c["id"], rev=e.get("rev", 0))}{rows(KEYS, e["grants"])}'
                   '<button class="go" name="do" value="save">Save</button><button class="stop" name="do" value="revoke">Revoke all</button>'
                   '<button class="stop" name="do" value="disconnect">Disconnect</button></form></details>'
                   + (f"<details><summary>Recent</summary><ul>{recent}</ul></details>" if recent else "") + "</div>")
    others = [c for c in live if not c["ops"]]
    if others:
        out.append(f'<details class="box"><summary>{len(others)} research connections without server operations</summary>' + "".join(
            f'<form method="post" action="/ops/access">{_hidden(s, connection=c["id"])}{_identity(c, c["id"])}<p><small>{html.escape(", ".join(c["scopes"]))}'
            f'; renewed {html.escape(str(c["seen"] or "unknown"))}</small></p><button class="stop" name="do" value="disconnect">Disconnect</button></form>'
            for c in others) + "</details>")
    out.append(f'<form method="post" action="/ops/access">{_hidden(s)}<button name="do" value="signout">Sign out</button></form>')
    return shell("Cascade Ops permissions", "".join(out), status)


async def page(request: Request):
    here = _next(str(request.url.path) + ("?" + request.url.query if request.url.query else ""))
    if login_config() is None:
        return shell("Setup needed", f"<p>{html.escape(SETUP)}</p>", 503)
    s = session(request)
    if s is None:                       # nothing about a request is shown before its reader is known
        return shell("Cascade Ops permissions", "<p>Only the server's Owner can see or change what agents may do.</p>"
                     f'<p><a class="button go" href="{html.escape(signin_link(here))}">Sign in with GitHub</a></p>')
    return _overview(s, request.query_params.get("request"))


async def act(request: Request):
    form = await request.form()
    try:
        s = owner_post(request, form)
    except C.Forbidden as e:
        return shell("Nothing was done", f'<p class="err">{html.escape(str(e))}</p><p><a class="button" href="/ops/access">Back</a></p>', 403)
    do, conn, by = form.get("do"), str(form.get("connection") or ""), s["login"]
    try:
        if do == "signout":
            _SESSIONS.pop(hashlib.sha256(request.cookies.get(OWNER_COOKIE, "").encode()).hexdigest(), None)
            return RedirectResponse("/ops/access", 303)
        if do in ("approve", "deny"):
            picked = choices(form) if do == "approve" else {}
            if do == "approve" and not picked:
                raise C.GatewayError("every permission is set to No; use Deny, or choose how long")
            note = f"The request was {decide(str(form.get('request') or ''), picked, by)}."
        elif do in ("save", "revoke"):
            rev = str(form.get("rev") or "")
            if conn not in {c["id"] for c in connections()} or not rev.isdigit():
                raise C.GatewayError("no such connection")
            change(conn, choices(form) if do == "save" else {}, int(rev) if do == "save" else None, by)
            note = f"Connection {short(conn)} was updated."
        elif do == "disconnect":
            if conn not in {c["id"] for c in connections()}:
                raise C.GatewayError("no such connection")
            disconnect(conn, by)
            note = f"Connection {short(conn)} was disconnected."
        else:
            raise C.GatewayError("unknown action")
    except C.GatewayError as e:
        return _overview(s, error=str(e), status=409)
    return _overview(s, note=note)


ROUTES = [Route("/ops/access", page, methods=["GET"]), Route("/ops/access", act, methods=["POST"]),
          Route("/ops/access/signin", signin, methods=["GET"]), Route("/ops/access/callback", callback, methods=["GET"])]
PUBLIC_PATHS = tuple({r.path for r in ROUTES})

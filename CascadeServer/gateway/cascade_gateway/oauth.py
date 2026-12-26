"""OAuth 2.1 authorization server for remote MCP clients (Claude, ChatGPT, others).

Implements what the MCP authorization specification and those clients use:
  RFC 9728 protected-resource metadata · RFC 8414 authorization-server metadata · RFC 7591 dynamic client
  registration · Client ID Metadata Documents (an https client_id) · authorization code + PKCE (S256 only) ·
  rotating refresh tokens with reuse detection (RFC 9700) · RFC 7009 revocation · RFC 9207 `iss` in the
  authorization response.

The Owner authorizes a connection once and is not asked again, so everything after that approval has to hold
without him. Two things make it hold, and both are load-bearing (CascadeServer/tests/oauth_test.py):

  one writer at a time    every read-modify-write of oauth.json and tokens.json runs under core.store_lock.
                          `cascade-admin` writes these files from its own process while the gateway serves, so
                          without the lock the later writer wrote back a snapshot predating the other's change and
                          a credential the server had just issued disappeared while the client still held it.
  rotation that forgives  a rotated refresh token keeps working for REFRESH_GRACE, so a renewal whose response
                          never arrived can be retried. Presenting one after that window is reuse, and revokes the
                          whole family. Deleting the old token outright, as this did before, made every
                          interrupted renewal a dead connection.

Consent is the Owner's: the Owner signs in with GitHub on the authorization page (access.py) and chooses what the connection
gets, or, when that cannot be used, enters a one-time code that only root on the server can create (`cascade-admin
connect-code`). There is no password to leak; `admin` is never grantable here. Access tokens are ordinary gateway tokens (hashed, scoped,
expiring), so REST, MCP and the CLI share one authorization model.
"""
from __future__ import annotations

import asyncio, base64, hashlib, hmac, html, json, os, re, secrets, time, urllib.parse, urllib.request
from contextlib import contextmanager
from starlette.requests import Request
from starlette.responses import HTMLResponse, JSONResponse, RedirectResponse, Response
from starlette.routing import Route

from . import access as AX, core as C

HOST = os.environ.get("CASCADE_HOSTNAME", "api.cascadelab.dev")
ISSUER = f"https://{HOST}"
RESOURCE = f"{ISSUER}/mcp"
OPS_RESOURCE = f"{ISSUER}/ops/mcp"   # the Cascade Ops connector: ops tools only, ops-only grants (ENGINEERING.md §4)
GRANTABLE = ["inspect", "source", "experiment", "lean", "bank", "memory", "library"]
ACCESS_TTL, REFRESH_TTL, CODE_TTL = 3600, 90 * 86400, 300
# A rotated refresh token keeps working for this long, so a renewal whose response never reached the client (a
# dropped connection, a timeout, a cancelled request) is recoverable by retrying it. Presenting a rotated token
# after the window is reuse, and revokes the whole family.
REFRESH_GRACE = 300
SUPERSEDED_KEEP = 7 * 86400        # how long a spent refresh record is kept, so reuse is still detectable
# A fetched Client ID Metadata Document is trusted for a day and, if a refetch fails, the last known good record
# keeps being served. Tying this to ACCESS_TTL put a live network fetch in front of every single renewal.
CIMD_TTL, CIMD_RETRY, CIMD_TIMEOUT = 86400, 300, 5
STORE = C.STATE / "oauth.json"
EMPTY = {"clients": {}, "codes": {}, "refresh": {}, "connect_codes": {}, "failures": [], "refusals": []}


def _load():
    d = json.loads(STORE.read_text()) if STORE.exists() else {}
    return {**{k: type(v)() for k, v in EMPTY.items()}, **d}


def _save(d):
    C.atomic_json(STORE, d)
    os.chmod(STORE, 0o600)


@contextmanager
def _txn():
    """Read-modify-write the credential store under its cross-process lock (core.store_lock).

    Everything that changes the store goes through one of these, and the file is written only when the body calls
    `changed()`. Both halves matter. The lock stops `cascade-admin`'s own process (token create/revoke,
    connect-code, disconnect) from writing back a snapshot that predates a grant this gateway just issued; the
    flag keeps a request that changes nothing from rewriting the file at all. Before this, a refused renewal wrote
    the whole store back from its own snapshot, so a client retrying a failed renewal could destroy the credentials
    of every other live connection.
    """
    with C.store_lock("oauth"):
        d = _load()
        state = {"write": False}
        yield d, lambda: state.__setitem__("write", True)
        if state["write"]:
            _prune(d)
            _save(d)


def _prune(d):
    """Drop what can no longer be used."""
    now = time.time()
    d["codes"] = {k: v for k, v in d["codes"].items() if v["expires_at"] > now}
    d["refresh"] = {k: v for k, v in d["refresh"].items()
                    if v["expires_at"] > now and now - (v.get("superseded_at") or now) < SUPERSEDED_KEEP}
    d["connect_codes"] = {k: v for k, v in d["connect_codes"].items() if v["expires_at"] > now - 86400}
    d["failures"] = [t for t in d["failures"] if t > now - 900]
    d["refusals"] = d["refusals"][-200:]


def _refused(d, changed, reason, client_name="-", detail=""):
    """Record why a grant was refused. Nothing recorded why before, so the recurring disconnections of ChatGPT
    and Claude connections left no trace to diagnose; `cascade-admin connections` now shows the last of these."""
    d["refusals"].append({"at": C.now(), "reason": reason, "client": str(client_name)[:60], "detail": detail[:120]})
    changed()


def _h(x):
    return hashlib.sha256(x.encode()).hexdigest()


def _err(code, desc, status=400):
    return JSONResponse({"error": code, "error_description": desc}, status,
                        headers={"Cache-Control": "no-store"})


# ------------------------------------------------------------------------------------- metadata

def protected_resource(request: Request):
    return JSONResponse({"resource": RESOURCE, "authorization_servers": [ISSUER], "scopes_supported": GRANTABLE,
                         "bearer_methods_supported": ["header"], "resource_name": "Cascade Lab"})


def protected_resource_ops(request: Request):
    return JSONResponse({"resource": OPS_RESOURCE, "authorization_servers": [ISSUER], "scopes_supported": ["ops"],
                         "bearer_methods_supported": ["header"], "resource_name": "Cascade Ops"})


def is_ops_resource(resource) -> bool:
    return isinstance(resource, str) and resource.rstrip("/") == OPS_RESOURCE


def as_metadata(request: Request):
    return JSONResponse({
        "issuer": ISSUER, "authorization_endpoint": f"{ISSUER}/oauth/authorize",
        "token_endpoint": f"{ISSUER}/oauth/token", "registration_endpoint": f"{ISSUER}/oauth/register",
        "revocation_endpoint": f"{ISSUER}/oauth/revoke", "scopes_supported": GRANTABLE,
        "response_types_supported": ["code"], "grant_types_supported": ["authorization_code", "refresh_token"],
        "code_challenge_methods_supported": ["S256"],
        "token_endpoint_auth_methods_supported": ["none", "client_secret_post", "client_secret_basic"],
        "client_id_metadata_document_supported": True, "authorization_response_iss_parameter_supported": True})


def www_authenticate(error=None, scope=None, path=""):
    meta = "ops/mcp" if path == "/ops" or path.startswith("/ops/") else "mcp"
    v = f'Bearer realm="cascade-lab", resource_metadata="{ISSUER}/.well-known/oauth-protected-resource/{meta}"'
    if error:
        v += f', error="{error}"'
    if scope:
        v += f', scope="{scope}"'
    return v


# ------------------------------------------------------------------------------------- clients

def _redirect_ok(u):
    p = urllib.parse.urlparse(u)
    if p.fragment or not re.fullmatch(r"[A-Za-z0-9.-]{1,253}(:\d{1,5})?|\[::1\](:\d{1,5})?", p.netloc):    # the Owner decides by this address: nothing before an @, no look-alike letters
        return False
    if p.scheme == "https" and p.hostname:
        return True
    return p.scheme == "http" and p.hostname in ("localhost", "127.0.0.1", "[::1]", "::1")   # native/CLI loopback


async def register(request: Request):
    try:
        b = await request.json()
    except ValueError:
        return _err("invalid_client_metadata", "JSON body required")
    uris = b.get("redirect_uris") or []
    if not isinstance(uris, list) or not uris or len(uris) > 10 or not all(isinstance(u, str) and _redirect_ok(u) for u in uris):
        return _err("invalid_redirect_uri", "redirect_uris: https URLs (or http loopback)")
    method = b.get("token_endpoint_auth_method", "none")
    if method not in ("none", "client_secret_post", "client_secret_basic"):
        return _err("invalid_client_metadata", "unsupported token_endpoint_auth_method")
    secret = None
    with _txn() as (d, changed):
        if len(d["clients"]) > 500:
            return _err("invalid_client_metadata", "too many registered clients; ask the administrator", 429)
        cid = "cl_" + secrets.token_urlsafe(16)
        rec = {"client_id": cid, "client_name": str(b.get("client_name", "MCP client"))[:100], "redirect_uris": uris,
               "token_endpoint_auth_method": method, "grant_types": ["authorization_code", "refresh_token"],
               "response_types": ["code"], "client_id_issued_at": int(time.time())}
        if method != "none":
            secret = secrets.token_urlsafe(32)
            rec["secret_sha256"] = _h(secret)
        d["clients"][cid] = rec
        changed()
    out = {k: v for k, v in rec.items() if k != "secret_sha256"}
    if secret:
        out["client_secret"] = secret
        out["client_secret_expires_at"] = 0
    return JSONResponse(out, 201, headers={"Cache-Control": "no-store"})


def _is_cimd_id(client_id):
    """A Client ID Metadata Document client: the client_id is itself an https URL serving the client's metadata."""
    p = urllib.parse.urlparse(client_id or "")
    return p.scheme == "https" and bool(p.hostname) and p.path not in ("", "/")


def _fetch_cimd(client_id):
    """Fetch and validate a Client ID Metadata Document. Blocking: callers run it off the event loop."""
    req = urllib.request.Request(client_id, headers={"Accept": "application/json", "User-Agent": "cascade-lab-oauth"})
    with urllib.request.urlopen(req, timeout=CIMD_TIMEOUT) as r:
        m = json.loads(r.read(65536))
    if m.get("client_id") != client_id:
        raise ValueError("metadata document client_id does not match its URL")
    uris = [u for u in m.get("redirect_uris", []) if isinstance(u, str) and _redirect_ok(u)]
    if not uris:
        raise ValueError("metadata document has no acceptable redirect_uris")
    name = str(m.get("client_name") or urllib.parse.urlparse(client_id).hostname)[:100]
    return {"client_id": client_id, "client_name": name, "redirect_uris": uris,
            "token_endpoint_auth_method": "none", "cimd": True, "fetched_at": time.time()}


async def _client(client_id):
    """The client record, refreshing a metadata document only when its copy is genuinely old.

    A failed refetch is not a reason to refuse a client we already know: the last known good record is served and
    the next attempt backs off. Failing closed here turned any momentary trouble reaching a client's metadata URL
    into `invalid_client` on a renewal, which clients answer by discarding the connection and asking the Owner to
    authorize again.
    """
    if not client_id:
        return None
    rec = _load()["clients"].get(client_id)
    if not _is_cimd_id(client_id):
        return rec
    now = time.time()
    if rec and rec.get("fetched_at", 0) > now - CIMD_TTL:
        return rec
    if rec and rec.get("fetch_failed_at", 0) > now - CIMD_RETRY:
        return rec                                   # backing off; keep serving what we have
    try:
        fresh = await asyncio.to_thread(_fetch_cimd, client_id)
    except Exception as exc:                         # noqa: BLE001
        with _txn() as (d, changed):
            held = d["clients"].get(client_id)
            if held is not None:
                held["fetch_failed_at"] = now
                held["fetch_error"] = str(exc)[:120]
                changed()
            else:
                _refused(d, changed, "client_metadata_unavailable", client_id, str(exc))
        return rec                                   # None only if we have never had a record for this client
    with _txn() as (d, changed):
        fresh["first_seen"] = (rec or {}).get("first_seen") or C.now()
        d["clients"][client_id] = fresh
        changed()
    return fresh


# ------------------------------------------------------------------------------------- authorize

def _sign(payload: dict):
    """What we hand to a browser and take back: `use` says for which purpose, so one kind never passes for another."""
    key = _load_key()
    raw = base64.urlsafe_b64encode(json.dumps(payload, sort_keys=True).encode()).decode()
    return raw + "." + hmac.new(key, raw.encode(), "sha256").hexdigest()


def _unsign(token: str, use: str):
    raw, _, sig = token.rpartition(".")
    if not raw or not hmac.compare_digest(sig, hmac.new(_load_key(), raw.encode(), "sha256").hexdigest()):
        return None
    d = json.loads(base64.urlsafe_b64decode(raw))
    return d if d.get("use") == use and d.get("exp", 0) > time.time() else None


def _load_key():
    p = C.STATE / "secrets" / "oauth-signing-key"
    if not p.exists():
        p.parent.mkdir(mode=0o700, exist_ok=True)
        p.write_bytes(secrets.token_bytes(32)); os.chmod(p, 0o600)
    return p.read_bytes()


OWNER_GRANTABLE = GRANTABLE + ["release"]          # offered only to the Owner signed in, and never ticked in advance


def _page(req_token, r, client, error=""):
    """The approval page. Signed in, the Owner chooses permissions; otherwise the page offers signing in or a code from the server."""
    ops_only, s, esc = bool(r.get("ops_only")), r.get("session"), html.escape
    what = "Cascade Ops" if ops_only else "Cascade Lab"
    top = (f"<p>{AX.who_is(client['client_name'], client['client_id'], [urllib.parse.urlparse(r['redirect_uri']).netloc])}</p>"
           f"<p>asks to use <b>{what}</b> at {esc(HOST)}. Approve only what you started yourself just now: after you approve, it goes "
           "to the address above.</p>" + (f'<p class="err">{esc(error)}</p>' if error else ""))
    scopes = "<h2>Permissions</h2>" + "".join(
        f'<label><input type="checkbox" name="scope" value="{x}" {"checked" if x in r["scopes"] else ""}> <b>{x}</b> '
        f'<small>{esc(C.SCOPE_DESCRIPTIONS[x])}</small></label>' for x in (OWNER_GRANTABLE if s else GRANTABLE))
    form = f'<form method="post" action="/oauth/authorize"><input type="hidden" name="req" value="{esc(req_token)}">'
    if s:
        picks = "<h2>What it may do</h2>" + AX.rows(AX.KEYS, default={"read": "always", "check": "always"}) if ops_only else scopes
        body = (f'{form}<input type="hidden" name="csrf" value="{esc(s["csrf"])}"><div class="box">{picks}</div>'
                f'<button class="go" type="submit">Approve</button></form><p class="dim">Signed in as {esc(s["login"])}. You can change '
                f'{"any of this" if ops_only else "or end a connection"} later at {esc(HOST)}/ops/access.</p>')
    else:
        code = (f'{form}<div class="box">' + (
                    f"A code made with <code>connect-code --ops</code> gives: {', '.join(AX.BASE)}." if ops_only else scopes)
                + '<label for="code"><b>Connection code</b></label><input type="text" id="code" name="code" autocomplete="one-time-code" required>'
                f'<p><small>Made on the server with <code>cascade-admin connect-code{" --ops" if ops_only else ""}</code>; valid for 15 minutes, '
                'once.</small></p></div><button type="submit">Approve</button></form>')
        if AX.login_config():
            link = AX.signin_link("/oauth/authorize?req=" + req_token)
            body = (f'<p><a class="button go" href="{esc(link)}">Sign in with GitHub to approve</a></p>'
                    f'<details{" open" if error else ""}><summary>Use a code from the server instead</summary>{code}</details>')
        else:
            body = f'<p class="err">{esc(AX.SETUP)}</p>{code}'
    # Browsers apply form-action to the redirect that follows the form post, so the client's registered callback origin
    # must be allowed or the approval is dropped.
    return AX.shell(f"Connect to {what}", top + body, form_action=_origin(r["redirect_uri"]))


def _origin(uri):
    u = urllib.parse.urlparse(uri)
    return f"{u.scheme}://{u.netloc}" if u.scheme in ("https", "http") and u.netloc else ""


def _redirect(uri, **params):
    sep = "&" if urllib.parse.urlparse(uri).query else "?"
    return RedirectResponse(uri + sep + urllib.parse.urlencode({k: v for k, v in params.items() if v is not None}), 302)


async def authorize_get(request: Request):
    q = request.query_params
    if "req" in q:                                  # back from signing in, with the request as it was first checked
        r = _unsign(q["req"], "authorize")
        client = await _client(r["client_id"]) if r else None
        if client is None:
            return HTMLResponse("This approval page expired; start the connection again from your client.", 400)
        return _page(q["req"], {**r, "session": AX.session(request)}, client)
    client = await _client(q.get("client_id"))
    if client is None:
        return HTMLResponse("Unknown OAuth client.", 400)
    redirect_uri = q.get("redirect_uri") or (client["redirect_uris"][0] if len(client["redirect_uris"]) == 1 else "")
    if redirect_uri not in client["redirect_uris"] or not _redirect_ok(redirect_uri):
        return HTMLResponse("redirect_uri is not registered for this client.", 400)
    if q.get("response_type") != "code":
        return _redirect(redirect_uri, error="unsupported_response_type", state=q.get("state"), iss=ISSUER)
    if q.get("code_challenge_method") != "S256" or not q.get("code_challenge"):
        return _redirect(redirect_uri, error="invalid_request", error_description="PKCE S256 required",
                         state=q.get("state"), iss=ISSUER)
    ops_only = is_ops_resource(q.get("resource"))
    asked = ["ops"] if ops_only else ([s for s in (q.get("scope") or "").split() if s in GRANTABLE] or list(GRANTABLE))
    r = {"use": "authorize", "client_id": client["client_id"], "redirect_uri": redirect_uri, "state": q.get("state"),
         "challenge": q["code_challenge"], "resource": q.get("resource"), "scopes": asked, "ops_only": ops_only,
         "exp": time.time() + 900}
    return _page(_sign(r), {**r, "session": AX.session(request)}, client)


def _spend_code(d, changed, form, ops_only):
    """The connection code in the form, spent; or why it was not accepted, which spends nothing."""
    now = time.time()
    d["failures"] = [t for t in d["failures"] if t > now - 900]
    if len(d["failures"]) >= 8:
        return None, "Too many attempts; wait 15 minutes."
    rec = d["connect_codes"].get(_h(re.sub(r"[^A-Z0-9]", "", str(form.get("code", "")).upper())))
    if not rec or rec.get("used_at") or rec["expires_at"] < now:
        d["failures"].append(now); changed()
        return None, "That connection code is not valid."
    if ops_only and not rec.get("ops"):     # the Ops connector takes only a server-made --ops code; not spent
        d["failures"].append(now); changed()
        return None, "This is the Cascade Ops connector: it needs a code made with connect-code --ops."
    return rec, None


async def authorize_post(request: Request):
    form = await request.form()
    r = _unsign(str(form.get("req", "")), "authorize")
    if r is None:
        return HTMLResponse("This approval page expired; start the connection again from your client.", 400)
    client = await _client(r["client_id"])
    if client is None:
        return HTMLResponse("Unknown OAuth client.", 400)
    ops_only, now, s, by = bool(r.get("ops_only")), time.time(), None, "cascade-admin"
    granted, grants, rec = ["ops"] if ops_only else [x for x in form.getlist("scope") if x in GRANTABLE], {}, {}
    if "code" not in form:                          # the Owner's own approval
        try:
            s = AX.owner_post(request, form)
            by = s["login"]
            if ops_only:
                grants = {k: AX._end(v, now) for k, v in AX.choices(form).items()}
            else:
                granted = [x for x in form.getlist("scope") if x in OWNER_GRANTABLE]
            if not (grants if ops_only else granted):
                raise C.GatewayError("Choose at least one permission.")
        except C.GatewayError as e:
            return _page(form["req"], {**r, "scopes": granted, "session": AX.session(request)}, client, str(e))
    with _txn() as (d, changed):
        if s is None:
            refused = None if granted else "Choose at least one permission."
            if not refused:
                rec, refused = _spend_code(d, changed, form, ops_only)
            if refused:
                return _page(form["req"], {**r, "scopes": granted}, client, refused)
            rec["used_at"] = now; rec["used_by"] = client["client_name"]
            if rec.get("ops"):                     # added by the server-made code, never by the page
                granted, grants = sorted(set(granted) | {"ops"}), dict.fromkeys(AX.BASE)
            if rec.get("release") and not ops_only:
                granted = sorted(set(granted) | {"release"})
        authz = secrets.token_urlsafe(32)
        d["codes"][_h(authz)] = {"client_id": r["client_id"], "redirect_uri": r["redirect_uri"],
                                 "challenge": r["challenge"], "scopes": granted, "resource": r.get("resource"),
                                 "expires_at": now + CODE_TTL, "client_name": client["client_name"],
                                 "owner": bool(rec.get("owner")), "grants": grants, "by": by}
        changed()
    return _redirect(r["redirect_uri"], code=authz, state=r.get("state"), iss=ISSUER)


# ------------------------------------------------------------------------------------------ token

async def _client_auth(request, form):
    cid, secret = form.get("client_id"), form.get("client_secret")
    h = request.headers.get("authorization", "")
    if h.startswith("Basic "):
        cid, _, secret = base64.b64decode(h[6:]).decode().partition(":")
        cid, secret = urllib.parse.unquote(cid), urllib.parse.unquote(secret)
    client = await _client(cid)
    if client is None:
        return None
    if client.get("token_endpoint_auth_method", "none") != "none":
        if not secret or not hmac.compare_digest(_h(secret), client.get("secret_sha256", "")):
            return None
    return client


def _issue(d, client, scopes, owner=False, family=None):
    """Mint an access token and a refresh token. The family is the chain of refresh tokens descended from one
    authorization: it is what gets revoked when a spent token is replayed, and it is carried on the access tokens
    so revoking the family reaches them too."""
    name = f"oauth:{'owner:' if owner else ''}{client['client_name'][:40]}".replace(" ", "_")[:60]
    family = family or "fam_" + secrets.token_urlsafe(12)
    _, access = C.create_token(name, scopes, ttl=ACCESS_TTL, kind="oauth", client_id=client["client_id"],
                               owner=owner, family=family)
    refresh = "crt_" + secrets.token_urlsafe(40)
    d["refresh"][_h(refresh)] = {"client_id": client["client_id"], "scopes": scopes, "owner": bool(owner),
                                 "expires_at": time.time() + REFRESH_TTL, "client_name": client["client_name"],
                                 "family": family, "issued_at": C.now(), "superseded_at": None}
    return JSONResponse({"access_token": access, "token_type": "Bearer", "expires_in": ACCESS_TTL,
                         "refresh_token": refresh, "scope": " ".join(scopes)},
                        headers={"Cache-Control": "no-store", "Pragma": "no-cache"})


def _revoke_family(d, family, this=None):
    """Revoke a whole chain. A refresh record issued before families existed has none, and `family` is then None:
    matching on that would sweep every such record and cut off every connection approved before this code shipped.
    Without a family there is nothing to walk, so only the token presented is revoked."""
    if not family:
        if this is not None:
            this["expires_at"] = 0
        return 0
    for v in d["refresh"].values():
        if v.get("family") == family:
            v["expires_at"] = 0
    n = C.revoke_family(family)
    AX.forget(family)
    return n


async def token(request: Request):
    form = await request.form()
    client = await _client_auth(request, form)
    if client is None:
        with _txn() as (d, changed):
            _refused(d, changed, "unknown_client", form.get("client_id") or "-")
        return _err("invalid_client", "unknown client or bad credentials", 401)
    gt = form.get("grant_type")
    if gt not in ("authorization_code", "refresh_token"):
        return _err("unsupported_grant_type", "authorization_code or refresh_token")
    now = time.time()
    with _txn() as (d, changed):
        if gt == "authorization_code":
            # Spent on presentation, whatever the outcome: an authorization code is single use (OAuth 2.1 §4.1.3).
            # The grace window below is for renewals, which happen unattended for months; a code exchange happens
            # once, in front of the Owner, where starting the connection again costs a click.
            rec = d["codes"].pop(_h(str(form.get("code", ""))), None)
            if rec is not None:
                changed()
            if not rec or rec["expires_at"] < now or rec["client_id"] != client["client_id"]:
                _refused(d, changed, "code_invalid", client["client_name"])
                return _err("invalid_grant", "code invalid, expired or already used")
            if form.get("redirect_uri") and form.get("redirect_uri") != rec["redirect_uri"]:
                _refused(d, changed, "redirect_uri_mismatch", client["client_name"])
                return _err("invalid_grant", "redirect_uri mismatch")
            verifier = str(form.get("code_verifier", ""))
            want = base64.urlsafe_b64encode(hashlib.sha256(verifier.encode()).digest()).rstrip(b"=").decode()
            if not verifier or not hmac.compare_digest(want, rec["challenge"]):
                _refused(d, changed, "pkce_failed", client["client_name"])
                return _err("invalid_grant", "PKCE verification failed")
            family = "fam_" + secrets.token_urlsafe(12)
            resp = _issue(d, client, rec["scopes"], rec.get("owner", False), family=family)
            if rec.get("grants"):
                AX.start(family, client["client_name"], rec["grants"], rec["by"])
            changed()
            return resp

        rec = d["refresh"].get(_h(str(form.get("refresh_token", ""))))
        if not rec or rec["expires_at"] < now or rec["client_id"] != client["client_id"]:
            _refused(d, changed, "refresh_unknown_or_expired", client["client_name"])
            return _err("invalid_grant", "refresh token invalid or expired")
        spent = rec.get("superseded_at")
        if spent and now - spent > REFRESH_GRACE:
            # Rotation is kept, and so is what rotation is for: a token presented well after its successor was
            # issued is a replay, and the whole chain goes. Nothing detected this before.
            n = _revoke_family(d, rec.get("family"), rec)
            _refused(d, changed, "refresh_reuse_detected", rec.get("client_name", "-"), f"{n} access tokens revoked")
            return _err("invalid_grant", "refresh token already used; this connection has been revoked")
        scopes = rec["scopes"]
        if form.get("scope"):
            scopes = [s for s in str(form["scope"]).split() if s in rec["scopes"]] or rec["scopes"]
        rec["superseded_at"] = rec.get("superseded_at") or now       # spent, but good for REFRESH_GRACE more
        resp = _issue(d, client, scopes, rec.get("owner", False), family=rec.get("family"))
        changed()
        return resp


async def revoke(request: Request):
    form = await request.form()
    tok = str(form.get("token", ""))
    with _txn() as (d, changed):                 # oauth lock first, then tokens: see core.store_lock
        rec = d["refresh"].get(_h(tok))
        if rec is not None:                      # revoking a refresh token ends its chain, as RFC 7009 intends
            _revoke_family(d, rec.get("family"), rec); changed()
    m = re.match(r"^cgw_(t[0-9a-f]{8})_", tok)
    if m:
        rec = C.load_tokens().get(m[1])
        if rec and rec.get("kind") == "oauth" and hmac.compare_digest(rec["sha256"], _h(tok)):
            C.revoke_token(m[1])
    return Response(status_code=200)


# ------------------------------------------------------------------------------------- admin helpers

def new_connect_code(minutes=15, note="", owner=False, ops=False, release=False):
    """owner=True: the connection approved with this code is the Owner's: its tokens carry Owner
    rights over MCP. Issue such a code only for the Owner's own client.
    ops=True: the connection also gets `ops`, with access.BASE as its grants.
    release=True: the connection also gets `release` (publishing candidate/* and port/* branches to Cascade; Owner,
    6 Dec 2026: only the connections that publish hold it)."""
    alphabet = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"
    raw = "".join(secrets.choice(alphabet) for _ in range(12))
    with _txn() as (d, changed):
        d["connect_codes"][_h(raw)] = {"created_at": time.time(), "expires_at": time.time() + 60 * minutes,
                                       "note": note, "owner": bool(owner), "ops": bool(ops), "release": bool(release)}
        changed()
    return "-".join(raw[i:i + 4] for i in range(0, 12, 4))


def connections():
    d, held = _load(), AX._load()["connections"]
    now = time.time()
    live = [{"client": v["client_name"], "client_id": v["client_id"], "scopes": v["scopes"],
             "owner": bool(v.get("owner")), "family": v.get("family"), "id": AX.short(v.get("family")),
             "grants": {k: g.get("expires_at") for k, g in held.get(v.get("family"), {}).get("grants", {}).items()},
             "refresh_expires": time.strftime("%Y-%m-%d", time.gmtime(v["expires_at"]))}
            for v in d["refresh"].values() if v["expires_at"] > now and not v.get("superseded_at")]
    stale = [{"client": v["client_name"], "error": v.get("fetch_error"),
              "since": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(v["fetch_failed_at"]))}
             for v in d["clients"].values() if v.get("fetch_failed_at")]
    return {"active_connections": live, "registered_clients": len(d["clients"]),
            "metadata_fetch_failing": stale, "recent_refusals": d.get("refusals", [])[-20:]}


def end(connection):
    """End one connection, by its refresh-token family or its static token's id."""
    if connection.startswith("fam_"):
        with _txn() as (d, changed):
            _revoke_family(d, connection); changed()
    else:
        C.revoke_token(connection)
        AX.forget(connection)


def disconnect(client):
    """End every connection of a client id, or the one connection named by its family."""
    d = _load()
    families = {v["family"] for v in d["refresh"].values() if v.get("family") and client in (v["client_id"], v["family"])}
    for f in families:
        end(f)
    with _txn() as (d, changed):
        d["refresh"] = {k: v for k, v in d["refresh"].items() if client not in (v["client_id"], v.get("family"))}
        changed()
    for tid, v in C.load_tokens().items():
        if v.get("client_id") == client and not v.get("revoked_at"):
            C.revoke_token(tid)
    return {"disconnected": client, "connections": len(families)}


ROUTES = [
    Route("/.well-known/oauth-protected-resource", protected_resource),
    Route("/.well-known/oauth-protected-resource/mcp", protected_resource),
    Route("/.well-known/oauth-protected-resource/ops/mcp", protected_resource_ops),
    Route("/.well-known/oauth-authorization-server", as_metadata),
    Route("/.well-known/openid-configuration", as_metadata),
    Route("/oauth/register", register, methods=["POST"]),
    Route("/oauth/authorize", authorize_get, methods=["GET"]),
    Route("/oauth/authorize", authorize_post, methods=["POST"]),
    Route("/oauth/token", token, methods=["POST"]),
    Route("/oauth/revoke", revoke, methods=["POST"]),
]
PUBLIC_PREFIXES = ("/.well-known/", "/oauth/", "/healthz")

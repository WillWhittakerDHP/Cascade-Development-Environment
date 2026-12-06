"""OAuth 2.1 authorization server for remote MCP clients (Claude, ChatGPT, others).

Implements what the MCP authorization specification and those clients use:
  RFC 9728 protected-resource metadata · RFC 8414 authorization-server metadata · RFC 7591 dynamic client
  registration · Client ID Metadata Documents (an https client_id) · authorization code + PKCE (S256 only) ·
  rotating refresh tokens · RFC 7009 revocation · RFC 9207 `iss` in the authorization response.

Consent is the Owner's: the authorization page asks for a one-time connection code that only an administrator can
create on the server (`cascade-admin connect-code`). There is no password to leak. The Owner chooses the scopes to
grant on that page; `admin` is never grantable here. Access tokens are ordinary gateway tokens (hashed, scoped,
expiring), so REST, MCP and the CLI share one authorization model.
"""
from __future__ import annotations

import base64, hashlib, hmac, html, json, os, re, secrets, time, urllib.parse, urllib.request
from starlette.requests import Request
from starlette.responses import HTMLResponse, JSONResponse, RedirectResponse, Response
from starlette.routing import Route

from . import core as C

HOST = os.environ.get("CASCADE_HOSTNAME", "api.cascadelab.dev")
ISSUER = f"https://{HOST}"
RESOURCE = f"{ISSUER}/mcp"
OPS_RESOURCE = f"{ISSUER}/ops/mcp"   # the Cascade Ops connector: ops tools only, ops-only grants (ENGINEERING.md §4)
GRANTABLE = ["inspect", "source", "experiment", "lean", "bank", "memory", "library"]
ACCESS_TTL, REFRESH_TTL, CODE_TTL = 3600, 90 * 86400, 300
STORE = C.STATE / "oauth.json"


def _load():
    return json.loads(STORE.read_text()) if STORE.exists() else {"clients": {}, "codes": {}, "refresh": {},
                                                                  "connect_codes": {}, "failures": []}


def _save(d):
    C.atomic_json(STORE, d)
    os.chmod(STORE, 0o600)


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
    if p.fragment:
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
    d = _load()
    if len(d["clients"]) > 500:
        return _err("invalid_client_metadata", "too many registered clients; ask the administrator", 429)
    cid = "cl_" + secrets.token_urlsafe(16)
    rec = {"client_id": cid, "client_name": str(b.get("client_name", "MCP client"))[:100], "redirect_uris": uris,
           "token_endpoint_auth_method": method, "grant_types": ["authorization_code", "refresh_token"],
           "response_types": ["code"], "client_id_issued_at": int(time.time())}
    secret = None
    if method != "none":
        secret = secrets.token_urlsafe(32)
        rec["secret_sha256"] = _h(secret)
    d["clients"][cid] = rec
    _save(d)
    out = {k: v for k, v in rec.items() if k != "secret_sha256"}
    if secret:
        out["client_secret"] = secret
        out["client_secret_expires_at"] = 0
    return JSONResponse(out, 201, headers={"Cache-Control": "no-store"})


def _cimd(client_id):
    """Client ID Metadata Document: the client_id is an https URL serving the client's metadata."""
    p = urllib.parse.urlparse(client_id)
    if p.scheme != "https" or not p.hostname or p.path in ("", "/"):
        return None
    d = _load()
    cached = d["clients"].get(client_id)
    if cached and cached.get("fetched_at", 0) > time.time() - 3600:
        return cached
    req = urllib.request.Request(client_id, headers={"Accept": "application/json", "User-Agent": "cascade-lab-oauth"})
    with urllib.request.urlopen(req, timeout=5) as r:
        raw = r.read(65536)
    m = json.loads(raw)
    if m.get("client_id") != client_id:
        raise ValueError("metadata document client_id does not match its URL")
    uris = [u for u in m.get("redirect_uris", []) if isinstance(u, str) and _redirect_ok(u)]
    if not uris:
        raise ValueError("metadata document has no acceptable redirect_uris")
    rec = {"client_id": client_id, "client_name": str(m.get("client_name", p.hostname))[:100], "redirect_uris": uris,
           "token_endpoint_auth_method": "none", "cimd": True, "fetched_at": time.time()}
    d["clients"][client_id] = rec
    _save(d)
    return rec


def _client(client_id):
    if not client_id:
        return None
    rec = _load()["clients"].get(client_id)
    if rec and not rec.get("cimd"):
        return rec
    try:
        return _cimd(client_id)
    except Exception:  # noqa: BLE001
        return None


# ------------------------------------------------------------------------------------- authorize

def _sign(payload: dict):
    key = _load_key()
    raw = base64.urlsafe_b64encode(json.dumps(payload, sort_keys=True).encode()).decode()
    return raw + "." + hmac.new(key, raw.encode(), "sha256").hexdigest()


def _unsign(token: str):
    raw, _, sig = token.rpartition(".")
    if not raw or not hmac.compare_digest(sig, hmac.new(_load_key(), raw.encode(), "sha256").hexdigest()):
        return None
    d = json.loads(base64.urlsafe_b64decode(raw))
    return d if d.get("exp", 0) > time.time() else None


def _load_key():
    p = C.STATE / "secrets" / "oauth-signing-key"
    if not p.exists():
        p.parent.mkdir(mode=0o700, exist_ok=True)
        p.write_bytes(secrets.token_bytes(32)); os.chmod(p, 0o600)
    return p.read_bytes()


PAGE = """<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width">
<title>Connect to Cascade Lab</title><style>
body{{font:16px/1.5 system-ui,sans-serif;max-width:34rem;margin:3rem auto;padding:0 1rem;color:#1c1c1c}}
h1{{font-size:1.35rem}} .box{{border:1px solid #ddd;border-radius:8px;padding:1rem 1.2rem;margin:1rem 0}}
label{{display:block;margin:.35rem 0}} input[type=text]{{font:1.1rem ui-monospace,monospace;padding:.4rem;width:14rem;
letter-spacing:.08em}} button{{font-size:1rem;padding:.5rem 1.1rem;margin-top:.8rem}} small{{color:#666}}
.err{{color:#a40000}}</style></head><body>
<h1>Connect {client} to Cascade Lab</h1>
<p>{client} is asking to use the Cascade research server at <b>{host}</b>. After you approve, it returns to
<code>{redirect_host}</code>.</p>{error}
<form method="post" action="/oauth/authorize"><input type="hidden" name="req" value="{req}">
<div class="box">{scopes}</div>
<div class="box"><label for="code"><b>Connection code</b></label>
<input type="text" id="code" name="code" autocomplete="one-time-code" autofocus required>
<br><small>On your Mac: <code>ssh cascade-lab cascade-admin connect-code</code> — valid for 15 minutes, once.</small></div>
<button type="submit">Approve</button></form></body></html>"""


OPS_BOX = ("<b>Cascade Ops connector</b><br>This connection gets <b>ops</b> (deploys, e2e, server status) and nothing "
           "else. It needs a code made with <code>connect-code --ops</code>. In claude.ai, set its deploy and check tools "
           "to <i>Needs approval</i>.")


def _page(req_token, client, redirect_uri, scopes, error="", ops_only=False):
    rows = OPS_BOX if ops_only else "<b>Permissions</b>" + "".join(
        f'<label><input type="checkbox" name="scope" value="{s}" {"checked" if s in scopes else ""}> <b>{s}</b> — '
        f'{html.escape(C.SCOPE_DESCRIPTIONS[s])}</label>' for s in GRANTABLE)
    return HTMLResponse(PAGE.format(client=html.escape(client["client_name"]), host=html.escape(HOST),
                                    redirect_host=html.escape(urllib.parse.urlparse(redirect_uri).netloc),
                                    req=html.escape(req_token), scopes=rows,
                                    error=f'<p class="err">{html.escape(error)}</p>' if error else ""),
                        headers={"Cache-Control": "no-store", "X-Frame-Options": "DENY",
                                 # Browsers apply form-action to the redirect that follows the form post, so the
                                 # client's registered callback origin must be allowed or the approval is dropped.
                                 "Content-Security-Policy": "default-src 'none'; style-src 'unsafe-inline'; "
                                                            f"form-action 'self' {_origin(redirect_uri)}"})


def _origin(uri):
    u = urllib.parse.urlparse(uri)
    return f"{u.scheme}://{u.netloc}" if u.scheme in ("https", "http") and u.netloc else ""


def _redirect(uri, **params):
    sep = "&" if urllib.parse.urlparse(uri).query else "?"
    return RedirectResponse(uri + sep + urllib.parse.urlencode({k: v for k, v in params.items() if v is not None}), 302)


async def authorize_get(request: Request):
    q = request.query_params
    client = _client(q.get("client_id"))
    if client is None:
        return HTMLResponse("Unknown OAuth client.", 400)
    redirect_uri = q.get("redirect_uri") or (client["redirect_uris"][0] if len(client["redirect_uris"]) == 1 else "")
    if redirect_uri not in client["redirect_uris"]:
        return HTMLResponse("redirect_uri is not registered for this client.", 400)
    if q.get("response_type") != "code":
        return _redirect(redirect_uri, error="unsupported_response_type", state=q.get("state"), iss=ISSUER)
    if q.get("code_challenge_method") != "S256" or not q.get("code_challenge"):
        return _redirect(redirect_uri, error="invalid_request", error_description="PKCE S256 required",
                         state=q.get("state"), iss=ISSUER)
    ops_only = is_ops_resource(q.get("resource"))
    asked = ["ops"] if ops_only else ([s for s in (q.get("scope") or "").split() if s in GRANTABLE] or list(GRANTABLE))
    req = _sign({"client_id": client["client_id"], "redirect_uri": redirect_uri, "state": q.get("state"),
                 "challenge": q["code_challenge"], "resource": q.get("resource"), "scopes": asked,
                 "ops_only": ops_only, "exp": time.time() + 900})
    return _page(req, client, redirect_uri, asked, ops_only=ops_only)


async def authorize_post(request: Request):
    form = await request.form()
    r = _unsign(str(form.get("req", "")))
    if r is None:
        return HTMLResponse("This approval page expired; start the connection again from your client.", 400)
    client = _client(r["client_id"])
    ops_only = bool(r.get("ops_only"))
    granted = ["ops"] if ops_only else [s for s in form.getlist("scope") if s in GRANTABLE]
    d = _load()
    now = time.time()
    d["failures"] = [t for t in d["failures"] if t > now - 900]
    if len(d["failures"]) >= 8:
        return _page(form["req"], client, r["redirect_uri"], granted, "Too many attempts; wait 15 minutes.", ops_only)
    code = re.sub(r"[^A-Z0-9]", "", str(form.get("code", "")).upper())
    rec = d["connect_codes"].get(_h(code))
    if not rec or rec.get("used_at") or rec["expires_at"] < now:
        d["failures"].append(now); _save(d)
        return _page(form["req"], client, r["redirect_uri"], granted, "That connection code is not valid.", ops_only)
    if ops_only and not rec.get("ops"):     # the Ops connector takes only a server-made --ops code; not spent
        d["failures"].append(now); _save(d)
        return _page(form["req"], client, r["redirect_uri"], granted,
                     "This is the Cascade Ops connector: it needs a code made with connect-code --ops.", ops_only)
    if not granted:
        return _page(form["req"], client, r["redirect_uri"], granted, "Choose at least one permission.", ops_only)
    rec["used_at"] = now; rec["used_by"] = client["client_name"]
    if rec.get("ops"):                     # added by the server-made code, never by the page (item 0a)
        granted = sorted(set(granted) | {"ops"})
    if rec.get("release") and not ops_only:   # likewise: only a code made with --release adds it
        granted = sorted(set(granted) | {"release"})
    authz = secrets.token_urlsafe(32)
    d["codes"][_h(authz)] = {"client_id": r["client_id"], "redirect_uri": r["redirect_uri"], "challenge": r["challenge"],
                             "scopes": granted, "resource": r.get("resource"), "expires_at": now + CODE_TTL,
                             "client_name": client["client_name"], "owner": bool(rec.get("owner"))}
    _save(d)
    return _redirect(r["redirect_uri"], code=authz, state=r.get("state"), iss=ISSUER)


# ------------------------------------------------------------------------------------------ token

def _client_auth(request, form):
    cid, secret = form.get("client_id"), form.get("client_secret")
    h = request.headers.get("authorization", "")
    if h.startswith("Basic "):
        cid, _, secret = base64.b64decode(h[6:]).decode().partition(":")
        cid, secret = urllib.parse.unquote(cid), urllib.parse.unquote(secret)
    client = _client(cid)
    if client is None:
        return None
    if client.get("token_endpoint_auth_method", "none") != "none":
        if not secret or not hmac.compare_digest(_h(secret), client.get("secret_sha256", "")):
            return None
    return client


def _issue(d, client, scopes, owner=False):
    name = f"oauth:{'owner:' if owner else ''}{client['client_name'][:40]}".replace(" ", "_")[:60]
    _, access = C.create_token(name, scopes, ttl=ACCESS_TTL, kind="oauth", client_id=client["client_id"], owner=owner)
    refresh = "crt_" + secrets.token_urlsafe(40)
    d["refresh"][_h(refresh)] = {"client_id": client["client_id"], "scopes": scopes, "owner": bool(owner),
                                 "expires_at": time.time() + REFRESH_TTL, "client_name": client["client_name"]}
    return JSONResponse({"access_token": access, "token_type": "Bearer", "expires_in": ACCESS_TTL,
                         "refresh_token": refresh, "scope": " ".join(scopes)},
                        headers={"Cache-Control": "no-store", "Pragma": "no-cache"})


async def token(request: Request):
    form = await request.form()
    client = _client_auth(request, form)
    if client is None:
        return _err("invalid_client", "unknown client or bad credentials", 401)
    d = _load()
    gt = form.get("grant_type")
    if gt == "authorization_code":
        rec = d["codes"].pop(_h(str(form.get("code", ""))), None)
        _save(d)
        if not rec or rec["expires_at"] < time.time() or rec["client_id"] != client["client_id"]:
            return _err("invalid_grant", "code invalid, expired or already used")
        if form.get("redirect_uri") and form.get("redirect_uri") != rec["redirect_uri"]:
            return _err("invalid_grant", "redirect_uri mismatch")
        verifier = str(form.get("code_verifier", ""))
        want = base64.urlsafe_b64encode(hashlib.sha256(verifier.encode()).digest()).rstrip(b"=").decode()
        if not verifier or not hmac.compare_digest(want, rec["challenge"]):
            return _err("invalid_grant", "PKCE verification failed")
        resp = _issue(d, client, rec["scopes"], rec.get("owner", False)); _save(d); return resp
    if gt == "refresh_token":
        rec = d["refresh"].pop(_h(str(form.get("refresh_token", ""))), None)    # rotation: old one is spent
        if not rec or rec["expires_at"] < time.time() or rec["client_id"] != client["client_id"]:
            _save(d); return _err("invalid_grant", "refresh token invalid or expired")
        scopes = rec["scopes"]
        if form.get("scope"):
            scopes = [s for s in str(form["scope"]).split() if s in rec["scopes"]] or rec["scopes"]
        resp = _issue(d, client, scopes, rec.get("owner", False)); _save(d); return resp
    return _err("unsupported_grant_type", "authorization_code or refresh_token")


async def revoke(request: Request):
    form = await request.form()
    tok = str(form.get("token", ""))
    d = _load()
    if d["refresh"].pop(_h(tok), None) is not None:
        _save(d)
    m = re.match(r"^cgw_(t[0-9a-f]{8})_", tok)
    if m:
        rec = C.load_tokens().get(m[1])
        if rec and rec.get("kind") == "oauth" and hmac.compare_digest(rec["sha256"], _h(tok)):
            C.revoke_token(m[1])
    return Response(status_code=200)


# ------------------------------------------------------------------------------------- admin helpers

def new_connect_code(minutes=15, note="", owner=False, ops=False, release=False):
    """owner=True: the connection approved with this code is the Owner's (design #79 §1): its tokens carry Owner
    rights over MCP. Issue such a code only for the Owner's own client.
    ops=True: the connection also gets the `ops` permission (server operations, item 0a), which the approval page
    never offers: only a code made on the server can add it.
    release=True: the connection also gets `release` (publishing candidate/* and port/* branches to Cascade), which
    the approval page never offers either (Owner, 6 Dec 2026: only the connections that publish hold it)."""
    alphabet = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"
    raw = "".join(secrets.choice(alphabet) for _ in range(12))
    d = _load()
    d["connect_codes"] = {k: v for k, v in d["connect_codes"].items() if v["expires_at"] > time.time() - 86400}
    d["connect_codes"][_h(raw)] = {"created_at": time.time(), "expires_at": time.time() + 60 * minutes, "note": note,
                                   "owner": bool(owner), "ops": bool(ops), "release": bool(release)}
    _save(d)
    return "-".join(raw[i:i + 4] for i in range(0, 12, 4))


def connections():
    d = _load()
    now = time.time()
    live = [{"client": v["client_name"], "client_id": v["client_id"], "scopes": v["scopes"], "owner": bool(v.get("owner")),
             "refresh_expires": time.strftime("%Y-%m-%d", time.gmtime(v["expires_at"]))}
            for v in d["refresh"].values() if v["expires_at"] > now]
    return {"active_connections": live, "registered_clients": len(d["clients"])}


def disconnect(client_id):
    d = _load()
    d["refresh"] = {k: v for k, v in d["refresh"].items() if v["client_id"] != client_id}
    _save(d)
    toks = C.load_tokens()
    for tid, v in toks.items():
        if v.get("client_id") == client_id and not v.get("revoked_at"):
            C.revoke_token(tid)
    return {"disconnected": client_id}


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

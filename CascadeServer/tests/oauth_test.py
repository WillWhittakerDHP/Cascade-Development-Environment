"""The OAuth authorization server: that a connection approved once keeps working without the Owner.

    python3 CascadeServer/tests/oauth_test.py      (needs the gateway's requirements)

Until now nothing here was tested, and remote clients (ChatGPT, Claude) kept losing access during ordinary use and
asking to be authorized again. Four faults did it, each enough on its own; each has a case below.

  lost update   tokens.json and oauth.json were read, modified and written with no lock, and `cascade-admin`
                mutates them from its own process (token create/revoke, connect-code, disconnect) while the
                gateway serves. The later writer wrote back a snapshot taken before the earlier one's change, so a
                credential the server had just issued vanished while the client still held it.
  rotation      a rotated refresh token was deleted at once, so a renewal whose response never arrived left the
                client holding the only token it knew and the server holding none: unrecoverable.
  refusals      a refused renewal wrote the whole store back from its own snapshot, so one client's retry could
                destroy every other live connection.
  metadata      a Client ID Metadata Document was refetched every hour — the same hour as the access-token
                lifetime, so a fetch sat in front of every renewal — and any failure meant `invalid_client`.
"""
import asyncio, base64, hashlib, json, os, subprocess, sys, tempfile, time, urllib.parse, urllib.request
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
GW = str(REPO / "CascadeServer/gateway")
T = tempfile.mkdtemp(prefix="oauth-test-")
os.environ.update(CASCADE_ROOT=T, CASCADE_GW_STATE=T + "/gw")
sys.path.insert(0, GW)
from starlette.requests import Request              # noqa: E402
from cascade_gateway import core as C, oauth as O   # noqa: E402

P = F = 0


def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c)
    print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:300]}]" if not c else ""))


def request(path, form=None, query="", headers=None):
    body = urllib.parse.urlencode(form or {}, doseq=True).encode()     # a list value is repeated, as a form does
    h = [(b"content-type", b"application/x-www-form-urlencoded"), (b"content-length", str(len(body)).encode())]
    h += [(k.lower().encode(), v.encode()) for k, v in (headers or {}).items()]

    async def receive():
        return {"type": "http.request", "body": body, "more_body": False}

    return Request({"type": "http", "http_version": "1.1", "method": "POST" if form is not None else "GET",
                    "scheme": "https", "path": path, "raw_path": path.encode(), "root_path": "",
                    "query_string": query.encode(), "headers": h, "client": ("127.0.0.1", 1),
                    "server": (O.HOST, 443)}, receive)


def body_of(resp):
    try:
        return json.loads(bytes(resp.body))
    except Exception:                                  # noqa: BLE001
        return {}


def post(handler, **form):
    r = asyncio.run(handler(request("/oauth/token", form)))
    return r.status_code, body_of(r)


# ---------------------------------------------------------------- the whole path a client actually walks

print("A connection approved once, then renewed")
reg = asyncio.run(O.register(request("/oauth/register", None)))          # no body
check(reg.status_code == 400, "registration without metadata is refused", reg.status_code)


class _JSONReq(Request):
    pass


def register(**meta):
    body = json.dumps(meta).encode()

    async def receive():
        return {"type": "http.request", "body": body, "more_body": False}

    r = Request({"type": "http", "http_version": "1.1", "method": "POST", "scheme": "https",
                 "path": "/oauth/register", "raw_path": b"/oauth/register", "root_path": "", "query_string": b"",
                 "headers": [(b"content-type", b"application/json"), (b"content-length", str(len(body)).encode())],
                 "client": ("127.0.0.1", 1), "server": (O.HOST, 443)}, receive)
    return body_of(asyncio.run(O.register(r)))


CB = "https://chat.example.com/connector/callback"
client = register(client_name="ChatGPT", redirect_uris=[CB])
CID = client.get("client_id", "")
check(CID.startswith("cl_"), "a client registers dynamically (RFC 7591)", client)

VERIFIER = "v" * 64
CHALLENGE = base64.urlsafe_b64encode(hashlib.sha256(VERIFIER.encode()).digest()).rstrip(b"=").decode()
q = urllib.parse.urlencode({"client_id": CID, "redirect_uri": CB, "response_type": "code",
                            "code_challenge": CHALLENGE, "code_challenge_method": "S256", "state": "xyz",
                            "scope": "inspect memory"})
page = asyncio.run(O.authorize_get(request("/oauth/authorize", None, query=q)))
check(page.status_code == 200 and b"Connection code" in bytes(page.body) and b"has not been set up" in bytes(page.body),
      "before the GitHub App exists the approval page says so and asks for a connection code")
req_token = bytes(page.body).split(b'name="req" value="', 1)[1].split(b'"', 1)[0].decode()

code = O.new_connect_code(15, note="oauth_test")
bad = asyncio.run(O.authorize_post(request("/oauth/authorize", {"req": req_token, "code": "AAAA-BBBB-CCCC",
                                                               "scope": ["inspect"]})))
check(bad.status_code == 200 and b"not valid" in bytes(bad.body), "a wrong connection code is refused, not spent")

appr = asyncio.run(O.authorize_post(request("/oauth/authorize", {"req": req_token, "code": code,
                                                                "scope": ["inspect", "memory"]})))
check(appr.status_code == 302, "approving with a valid code redirects back to the client", appr.status_code)
authz = urllib.parse.parse_qs(urllib.parse.urlparse(appr.headers["location"]).query)
check(authz.get("iss") == [O.ISSUER] and authz.get("state") == ["xyz"], "the response carries iss and state", authz)

st, tok = post(O.token, grant_type="authorization_code", client_id=CID, code=authz["code"][0],
               redirect_uri=CB, code_verifier=VERIFIER)
check(st == 200 and tok.get("refresh_token", "").startswith("crt_"), "the code exchanges for a token pair", (st, tok))
check(tok.get("expires_in") == O.ACCESS_TTL and set(tok["scope"].split()) == {"inspect", "memory"},
      "the granted scopes and the one-hour access token come back", tok)
check(C.authenticate("Bearer " + tok["access_token"]) is not None, "the access token authenticates")

st, again = post(O.token, grant_type="authorization_code", client_id=CID, code=authz["code"][0],
                 redirect_uri=CB, code_verifier=VERIFIER)
check(st == 400, "the authorization code is single use", (st, again))

# The grace window below is for renewals only. A code is spent on presentation however the exchange turns out, so
# a wrong verifier cannot be retried against it.
page2 = asyncio.run(O.authorize_get(request("/oauth/authorize", None, query=q)))
rt2 = bytes(page2.body).split(b'name="req" value="', 1)[1].split(b'"', 1)[0].decode()
appr2 = asyncio.run(O.authorize_post(request("/oauth/authorize", {"req": rt2, "code": O.new_connect_code(15),
                                                                 "scope": ["inspect"]})))
c2 = urllib.parse.parse_qs(urllib.parse.urlparse(appr2.headers["location"]).query)["code"][0]
st, _ = post(O.token, grant_type="authorization_code", client_id=CID, code=c2, redirect_uri=CB, code_verifier="wrong")
check(st == 400, "a wrong PKCE verifier is refused", st)
st, _ = post(O.token, grant_type="authorization_code", client_id=CID, code=c2, redirect_uri=CB,
             code_verifier=VERIFIER)
check(st == 400, "and the code it was presented with is spent, not left open to a second attempt", st)

st, two = post(O.token, grant_type="refresh_token", client_id=CID, refresh_token=tok["refresh_token"])
check(st == 200 and two["refresh_token"] != tok["refresh_token"], "renewal rotates the refresh token", (st, two))
check(C.authenticate("Bearer " + two["access_token"]) is not None, "the renewed access token authenticates")

# ---------------------------------------------------------------- rotation: an interrupted renewal

print("\nAn interrupted renewal is recoverable, a replayed token is not")
st, three = post(O.token, grant_type="refresh_token", client_id=CID, refresh_token=two["refresh_token"])
check(st == 200, "a renewal succeeds", st)
# The client never saw that response (dropped connection, timeout, cancelled request) and retries the only token
# it has. Within REFRESH_GRACE the server still honours it; before this fix the connection was dead here.
st, retry = post(O.token, grant_type="refresh_token", client_id=CID, refresh_token=two["refresh_token"])
check(st == 200 and retry["refresh_token"] not in (two["refresh_token"], three["refresh_token"]),
      "retrying inside the grace window renews instead of failing", (st, retry))

fam = O._load()["refresh"][O._h(retry["refresh_token"])]["family"]
check(bool(fam) and all(O._load()["refresh"][O._h(t)]["family"] == fam
                        for t in (two["refresh_token"], three["refresh_token"])),
      "every token of one authorization shares a family", fam)

s = O._load()                                          # age the spent token past the grace window
for v in s["refresh"].values():
    if v.get("superseded_at"):
        v["superseded_at"] -= O.REFRESH_GRACE + 60
O._save(s)
live_before = [t for t, v in C.load_tokens().items() if v.get("family") == fam and not v.get("revoked_at")]
st, body = post(O.token, grant_type="refresh_token", client_id=CID, refresh_token=two["refresh_token"])
check(st == 400 and body.get("error") == "invalid_grant", "a token replayed after the window is refused", (st, body))
check(live_before and not [t for t, v in C.load_tokens().items()
                           if v.get("family") == fam and not v.get("revoked_at")],
      "reuse is treated as compromise: the whole family is revoked (RFC 9700)", live_before)
st, body = post(O.token, grant_type="refresh_token", client_id=CID, refresh_token=retry["refresh_token"])
check(st == 400, "the revoked family's current token no longer renews either", (st, body))

# ---------------------------------------------------------------- connections approved before this code shipped

print("\nA connection that predates refresh-token families keeps working")
# A record written by the previous gateway has no family, no issued_at and no superseded_at. Renewal must adopt it
# rather than refuse it, and a replay must not match every other family-less record and cut off all of them.
legacy, keep_legacy = "crt_" + "L" * 40, "crt_" + "K" * 40
with O._txn() as (d, changed):
    for t in (legacy, keep_legacy):
        d["refresh"][O._h(t)] = {"client_id": CID, "scopes": ["inspect"], "owner": False,
                                 "expires_at": time.time() + O.REFRESH_TTL, "client_name": "ChatGPT"}
    changed()
st, moved = post(O.token, grant_type="refresh_token", client_id=CID, refresh_token=legacy)
check(st == 200, "a family-less refresh token still renews", (st, moved))
check(O._load()["refresh"][O._h(moved["refresh_token"])]["family"], "and its successor is given a family")
s = O._load()
s["refresh"][O._h(legacy)]["superseded_at"] -= O.REFRESH_GRACE + 60
O._save(s)
st, _ = post(O.token, grant_type="refresh_token", client_id=CID, refresh_token=legacy)
check(st == 400, "replaying it is still refused", st)
kept_rec = O._load()["refresh"].get(O._h(keep_legacy)) or {}
check(kept_rec.get("expires_at", 0) > time.time(),
      "and the other family-less connection is untouched: no sweep on a null family", kept_rec)
st, _ = post(O.token, grant_type="refresh_token", client_id=CID, refresh_token=keep_legacy)
check(st == 200, "it still renews", st)

# ---------------------------------------------------------------- refusals cost nobody else their credentials

print("\nA refused renewal leaves every other connection alone, and says why")
keep = register(client_name="Claude Code", redirect_uris=["https://claude.ai/api/mcp/auth_callback"])
with O._txn() as (d, changed):
    kept = body_of(O._issue(d, d["clients"][keep["client_id"]], ["inspect"]))
    changed()
st, _ = post(O.token, grant_type="refresh_token", client_id=keep["client_id"], refresh_token="crt_never_issued")
check(st == 400, "an unknown refresh token is refused", st)
check(O._h(kept["refresh_token"]) in O._load()["refresh"], "the live connection's refresh token survived")
st, _ = post(O.token, grant_type="refresh_token", client_id=keep["client_id"], refresh_token=kept["refresh_token"])
check(st == 200, "and it still renews after the refusal", st)
reasons = [r["reason"] for r in O.connections()["recent_refusals"]]
check({"refresh_unknown_or_expired", "refresh_reuse_detected"} <= set(reasons),
      "every refusal is recorded, so a recurrence can be diagnosed", reasons)

# ---------------------------------------------------------------- client metadata documents

print("\nA client-metadata document that will not load does not end the connection")
URL = "https://metadata.example.com/mcp/client.json"
DOC = {"client_id": URL, "client_name": "Metadata Client", "redirect_uris": ["https://metadata.example.com/cb"]}


class _Fetch:
    def __init__(self, payload):
        self.payload, self.calls = payload, 0

    def __call__(self, req, timeout=None):
        self.calls += 1
        if isinstance(self.payload, Exception):
            raise self.payload

        class R:
            def read(_, n=0): return json.dumps(DOC).encode()
            def __enter__(_): return _
            def __exit__(*_): return False
        return R()


real_urlopen = urllib.request.urlopen
urllib.request.urlopen = _Fetch(None)
first = asyncio.run(O._client(URL))
check(first is not None and first.get("cimd") and first["client_name"] == "Metadata Client",
      "an https client_id is resolved from its metadata document", first)

with O._txn() as (d, changed):
    mtok = body_of(O._issue(d, d["clients"][URL], ["inspect"]))
    changed()

cached = _Fetch(None)
urllib.request.urlopen = cached
st, _ = post(O.token, grant_type="refresh_token", client_id=URL, refresh_token=mtok["refresh_token"])
check(st == 200 and cached.calls == 0, "a fresh copy is reused: no fetch in front of a renewal", cached.calls)
check(O.CIMD_TTL > O.ACCESS_TTL, "the copy outlives the access token, so renewals do not all land on a refetch",
      (O.CIMD_TTL, O.ACCESS_TTL))

s = O._load(); s["clients"][URL]["fetched_at"] = time.time() - O.CIMD_TTL - 60; O._save(s)   # copy now stale
broken = _Fetch(urllib.error.URLError("name resolution failed"))
urllib.request.urlopen = broken
rt = [t for t, v in O._load()["refresh"].items() if v["client_id"] == URL and not v.get("superseded_at")]
st, body = post(O.token, grant_type="refresh_token", client_id=URL,
                refresh_token=mtok["refresh_token"] if not rt else mtok["refresh_token"])
check(st == 200, "a failed refetch falls back to the last known good record instead of invalid_client", (st, body))
check(broken.calls == 1, "it was actually tried once", broken.calls)
st, _ = post(O.token, grant_type="refresh_token", client_id=URL, refresh_token=body["refresh_token"])
check(broken.calls == 1, "and it backs off rather than retrying on every request", broken.calls)
failing = O.connections()["metadata_fetch_failing"]
check(any(f["client"] == "Metadata Client" for f in failing), "the stale copy is reported for diagnosis", failing)
check(asyncio.run(O._client("https://unknown.example.com/never/seen.json")) is None,
      "a client never seen before is still refused when its metadata will not load")
urllib.request.urlopen = real_urlopen

# ---------------------------------------------------------------- concurrent writers

print("\nTwo processes writing the stores lose nothing")
WORKER = ("import sys; sys.path.insert(0, %r)\n"
          "from cascade_gateway import core as C, oauth as O\n"
          "tag, n, kind = sys.argv[1], int(sys.argv[2]), sys.argv[3]\n"
          "for i in range(n):\n"
          "    C.create_token(f'{tag}-{i}', ['inspect'], ttl=3600, kind='oauth', client_id='cl_c', family='f')\\\n"
          "        if kind == 'token' else O.new_connect_code(15, note=f'{tag}-{i}')\n") % GW


def concurrently(kind, n, tags):
    env = {**os.environ}
    procs = [subprocess.Popen([sys.executable, "-c", WORKER, t, str(n), kind], env=env,
                              stdout=subprocess.DEVNULL, stderr=subprocess.PIPE) for t in tags]
    errs = [p.communicate()[1].decode()[-300:] for p in procs]
    return [e for p, e in zip(procs, errs) if p.returncode]


N, TAGS = 60, ["w1", "w2", "w3"]
before = len([1 for v in C.load_tokens().values() if (v.get("name") or "").startswith("w")])
errs = concurrently("token", N, TAGS)
made = len([1 for v in C.load_tokens().values() if (v.get("name") or "").startswith("w")]) - before
check(not errs, "the writers all finished", errs)
check(made == N * len(TAGS), f"every access token written by {len(TAGS)} processes is in tokens.json "
                             f"({made} of {N * len(TAGS)})")

before = len(O._load()["connect_codes"])
errs = concurrently("code", N, TAGS)
made = len(O._load()["connect_codes"]) - before
check(not errs, "the writers all finished", errs)
check(made == N * len(TAGS), f"every connection code written by {len(TAGS)} processes is in oauth.json "
                             f"({made} of {N * len(TAGS)})")

# ---------------------------------------------------------------- housekeeping

print("\nThe store does not grow without limit")
with O._txn() as (d, changed):
    d["codes"]["stale"] = {"client_id": CID, "redirect_uri": CB, "challenge": "x", "scopes": ["inspect"],
                           "resource": None, "expires_at": time.time() - 1, "client_name": "x", "owner": False}
    changed()
check("stale" not in O._load()["codes"], "an expired authorization code is dropped")
O.new_connect_code(1, note="prune")
check(all(v["expires_at"] > time.time() - 86400 for v in O._load()["connect_codes"].values()),
      "spent and long-expired connection codes are dropped")

# ---------------------------------------------------------------- the ops connector's separate grant

print("\nThe Cascade Ops connector still needs a code made on the server")
q = urllib.parse.urlencode({"client_id": CID, "redirect_uri": CB, "response_type": "code",
                            "code_challenge": CHALLENGE, "code_challenge_method": "S256",
                            "resource": O.OPS_RESOURCE})
page = asyncio.run(O.authorize_get(request("/oauth/authorize", None, query=q)))
check(b"Connect to Cascade Ops" in bytes(page.body), "the ops connector gets its own approval page")
rt_ops = bytes(page.body).split(b'name="req" value="', 1)[1].split(b'"', 1)[0].decode()
plain = O.new_connect_code(15, note="not-ops")
r = asyncio.run(O.authorize_post(request("/oauth/authorize", {"req": rt_ops, "code": plain})))
check(b"connect-code --ops" in bytes(r.body), "a plain code is refused for it")
check(O._load()["connect_codes"][O._h(plain.replace("-", ""))].get("used_at") is None,
      "and that code is not spent by the attempt")
ops_code = O.new_connect_code(15, note="ops", ops=True)
r = asyncio.run(O.authorize_post(request("/oauth/authorize", {"req": rt_ops, "code": ops_code})))
check(r.status_code == 302, "an --ops code is accepted", r.status_code)
gcode = urllib.parse.parse_qs(urllib.parse.urlparse(r.headers["location"]).query)["code"][0]
st, opstok = post(O.token, grant_type="authorization_code", client_id=CID, code=gcode, redirect_uri=CB,
                  code_verifier=VERIFIER)
check(st == 200 and opstok["scope"] == "ops", "and grants ops and nothing else", (st, opstok))

print(f"\n{P} passed, {F} failed")
sys.exit(1 if F else 0)

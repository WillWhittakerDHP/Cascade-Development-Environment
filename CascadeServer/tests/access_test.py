"""What each connection may do on the server, and that only the Owner decides it (gateway/cascade_gateway/access.py).

    python3 CascadeServer/tests/access_test.py      (needs the gateway's requirements)

The whole gateway runs here behind a test client, with a local stand-in for GitHub: an authorization page that knows
several accounts, a token endpoint that checks the client's secret, the redirect address and PKCE, and /user. Nothing
leaves the machine. cascade-ops runs in its test mode, which records an operation and starts nothing.
"""
import asyncio, base64, hashlib, html, json, os, re, subprocess, sys, tempfile, threading, time, urllib.parse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
GW = str(REPO / "CascadeServer/gateway")
T = tempfile.mkdtemp(prefix="access-test-")
os.environ.update(CASCADE_ROOT=T, CASCADE_GW_STATE=T + "/gw", CASCADE_HOSTNAME="api.example.test", CASCADE_OPS_TEST="1", CASCADE_OPS_DIR=T + "/ops",
                  CASCADE_OPS_SRC=T + "/src", CASCADE_OPS_CMD=f"{sys.executable} -I {REPO / 'CascadeServer/sbin/cascade-ops'}")
Path(T, "gw").mkdir()
sys.path.insert(0, GW)
from starlette.testclient import TestClient  # noqa: E402
from cascade_gateway import access as AX, app as A, core as C, oauth as O  # noqa: E402

P = F = 0
OWNER, STRANGER, SECRET = 4242, 9999, "s3cret-of-the-app"
CB = "https://chat.example.com/callback"


def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c)
    print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:500]}]" if not c else ""), flush=True)


# ------------------------------------------------------------------------------------------- a stand-in for GitHub
CODES, TOKENS, SEEN = {}, {}, []


class GitHub(BaseHTTPRequestHandler):
    def log_message(self, *a): pass

    def say(self, code, d):
        raw = json.dumps(d).encode()
        self.send_response(code); self.send_header("Content-Length", str(len(raw))); self.end_headers(); self.wfile.write(raw)

    def do_POST(self):
        b = dict(urllib.parse.parse_qsl(self.rfile.read(int(self.headers["Content-Length"])).decode()))
        SEEN.append(b)
        rec = CODES.pop(b.get("code"), None)
        want = base64.urlsafe_b64encode(hashlib.sha256(b.get("code_verifier", "").encode()).digest()).rstrip(b"=").decode()
        if not rec or b.get("client_secret") != SECRET or b.get("redirect_uri") != rec["redirect_uri"] or want != rec["challenge"]:
            return self.say(200, {"error": "bad_verification_code"})      # GitHub answers a bad code with 200
        TOKENS["ghu_" + b["code"]] = rec["who"]
        self.say(200, {"access_token": "ghu_" + b["code"], "token_type": "bearer"})

    def do_GET(self):
        who = TOKENS.get(self.headers.get("Authorization", "")[7:])
        self.say(200, {"id": who, "login": "will"}) if who else self.say(401, {"message": "Bad credentials"})     # the name proves nothing


hub = ThreadingHTTPServer(("127.0.0.1", 0), GitHub)
threading.Thread(target=hub.serve_forever, daemon=True).start()
REAL = json.loads((REPO / "CascadeServer/config/github.json").read_text())
AX.GITHUB = Path(T, "github.json")
AX.GITHUB.write_text(json.dumps({"authorize": "https://github.example/authorize", "token": f"http://127.0.0.1:{hub.server_port}/token",
                                 "user": f"http://127.0.0.1:{hub.server_port}/user"}))


def browser():
    return TestClient(A.app, base_url=O.ISSUER, follow_redirects=False)


def github_page(location, who):
    """What GitHub's own page does once someone approves there: a code for them, sent back with the state."""
    q = dict(urllib.parse.parse_qsl(urllib.parse.urlparse(location).query))
    code = f"gh{len(CODES)}{time.time_ns()}"
    CODES[code] = {"who": who, "redirect_uri": q["redirect_uri"], "challenge": q["code_challenge"]}
    return "/ops/access/callback?" + urllib.parse.urlencode({"code": code, "state": q["state"]})


def sign_in(b, who=OWNER, path="/ops/access"):
    r = b.get(AX.signin_link(path))
    return b.get(github_page(r.headers["location"], who))


def fields(page, near=""):
    """The hidden fields and selects of the form that contains `near`, as a browser would send them."""
    for form in re.findall(r"<form.*?</form>", page, re.S):
        if near in form:
            d = {k: html.unescape(v) for k, v in re.findall(r'<input type="hidden" name="([^"]+)" value="([^"]*)"', form)}
            for name, sel in re.findall(r'<select name="([^"]+)">(.*?)</select>', form, re.S):
                d[name] = re.search(r'value="([^"]*)" selected', sel)[1]
            return d
    raise AssertionError(f"no form with {near!r}")


def client(name="Claude", cb=CB):
    return browser().post("/oauth/register", json={"client_name": name, "redirect_uris": [cb]}).json()["client_id"]


V = "v" * 64
CH = base64.urlsafe_b64encode(hashlib.sha256(V.encode()).digest()).rstrip(b"=").decode()


def authorize(b, cid, resource=O.OPS_RESOURCE, cb=CB, **more):
    return b.get("/oauth/authorize", params={"client_id": cid, "redirect_uri": cb, "response_type": "code", "code_challenge": CH,
                                             "code_challenge_method": "S256", "resource": resource, "state": "st", **more})


def exchange(cid, location, cb=CB):
    code = urllib.parse.parse_qs(urllib.parse.urlparse(location).query)["code"][0]
    return browser().post("/oauth/token", data={"grant_type": "authorization_code", "code": code, "client_id": cid, "redirect_uri": cb,
                                                "code_verifier": V}).json()


def renew(cid, tok, **more):
    return browser().post("/oauth/token", data={"grant_type": "refresh_token", "refresh_token": tok["refresh_token"], "client_id": cid, **more}).json()


def rest(tok, op, **args):
    r = browser().post(f"/api/v1/{op}", json=args, headers={"Authorization": "Bearer " + (tok if isinstance(tok, str) else tok["access_token"])})
    return r.status_code, r.json()


def fam(tok):
    return C.authenticate("Bearer " + tok["access_token"]).connection


# ================================================================================= before the App exists, nothing opens
print("Before the GitHub App is set up")
b = browser()
r = b.get("/ops/access")
check(r.status_code == 503 and "has not been set up" in r.text and "connect-code --ops" in r.text, "the Owner's page says plainly that setup is needed", r.text)
check(b.get("/ops/access/signin").status_code == 503 and b.get("/ops/access/callback?code=x&state=y").status_code == 503, "nobody can sign in")
check(b.post("/ops/access", data={"do": "approve"}).status_code == 403, "and nothing can be posted")
AX.LOGIN.parent.mkdir(exist_ok=True)
good = {"client_id": "Iv1.app", "client_secret": SECRET, "owner_id": OWNER, "owner_login": "will", "slug": "cascade-ops"}
for wrong in ({**good, "owner_id": None}, {**good, "owner_id": str(OWNER)}, {**good, "owner_id": True}, {**good, "client_secret": ""}, [], {}):
    AX.LOGIN.write_text(json.dumps(wrong))
    if AX.login_config() is not None:
        check(False, "an incomplete login file opens nothing", wrong)
check({k: urllib.parse.urlparse(v)[:2] for k, v in REAL.items() if k != "about"} == {
    "authorize": ("https", "github.com"), "token": ("https", "github.com"), "new_app": ("https", "github.com"), "user": ("https", "api.github.com")}, "the server's own settings send the Owner to GitHub", REAL)
AX.LOGIN.write_text(json.dumps(good)); kept, AX.GITHUB = AX.GITHUB, Path(T, "missing.json")
check(AX.login_config() is None, "without those settings nobody signs in")
AX.GITHUB = kept
AX.LOGIN.write_text("{")
check(AX.login_config() is None, "neither an incomplete login file nor an unreadable one opens anything")
CID = client()
page = authorize(b, CID).text
check("has not been set up" in page and "Connection code" in page and "Sign in with GitHub" not in page, "connecting falls back to a code from the server", page)
req = fields(page)["req"]
r = b.post("/oauth/authorize", data={"req": req, "p:land:cascade": "always"})
check(r.status_code == 200 and "signed out" in r.text and not O._load()["codes"], "the page's own choices are nothing without a session", r.text[:300])

# ============================================================================================== the one-time migration
print("\nConnections that held `ops` get exactly what it allowed, once")
with O._txn() as (d, changed):
    for name, scopes, family in (("Claude", ["ops"], "fam_old"), ("ChatGPT", ["inspect", "ops"], None), ("Claude", ["inspect"], "fam_research")):
        d["refresh"][O._h("crt_" + name + str(family))] = {"client_id": CID, "scopes": scopes, "owner": False, "client_name": name, "family": family,
                                                           "expires_at": time.time() + 9e5, "issued_at": C.now(), "superseded_at": None}
    changed()
static, static_secret = C.create_token("engineer", ["ops"])
admin, admin_secret = C.create_token("server-admin", ["admin"])
dead, _ = C.create_token("gone", ["ops"]); C.revoke_token(dead)
check(rest(static_secret, "ops_status")[0] == 403, "until it has run they hold nothing")
check(AX.migrate() == 4, "two OAuth connections, an ops token and an admin token are migrated; a research connection and a revoked token are not")
got = AX._load()["connections"]
late = next(r["family"] for r in O._load()["refresh"].values() if r["client_name"] == "ChatGPT")
check(set(got) == {"fam_old", late, static, admin} and all(set(c["grants"]) == {"read", "check", "deploy:cascade", "deploy:scheduler"} for c in got.values()),
      "to read, check and deploy, and nothing else", got)
check(late.startswith("fam_"), "one from before families is given one for its permissions to follow")
check(rest(static_secret, "ops_status")[0] == 200, "and they go on working")
st, r = rest(admin_secret, "ops_scheduler_deploy", commit="a" * 40)
check(st == 200, "an admin token works by its permissions", r)
try:
    AX.require(C.authenticate("Bearer " + admin_secret), "land", "cascade"); check(False, "and has no exemption from them")
except C.Forbidden:
    check(True, "and has no exemption from them")
AX.change(static, {}, None, "test")
check(AX.migrate() == 0 and AX._load()["connections"][static]["grants"] == {}, "a second start gives nothing back")
kept = AX.STORE.read_text()
AX.STORE.unlink()
check(AX.migrate() == 0 and rest(admin_secret, "ops_status")[0] == 403, "a lost store is not refilled: without it nothing is allowed")
AX.STORE.write_text("{not json")
st, r = rest(admin_secret, "ops_status")
check(st == 400 and "nothing is allowed" in r["error"], "nor is a damaged one read as permission", r)
AX.STORE.write_text(kept)
check(rest(admin_secret, "ops_status")[0] == 200, "(restored)")

# ==================================================================================================== signing in
print("\nOnly the Owner's GitHub account signs in")
AX.LOGIN.write_text(json.dumps(good))
r = browser().get("/ops/access?request=abc")
check(r.status_code == 200 and "Sign in with GitHub" in r.text and "engineer" not in r.text, "signed out, the page shows no connection and no request", r.text)
r = browser().get("/ops/access", headers={"Authorization": f"Bearer {admin_secret}"})
check("Sign in with GitHub" in r.text and "engineer" not in r.text, "an agent that opens the link with its token, even an admin one, sees the same")
b = browser()
r = b.get(AX.signin_link("/ops/access?request=abc"))
q = dict(urllib.parse.parse_qsl(urllib.parse.urlparse(r.headers["location"]).query))
check(q["client_id"] == "Iv1.app" and q["code_challenge_method"] == "S256" and q["redirect_uri"] == O.ISSUER + "/ops/access/callback" and SECRET not in str(r.headers),
      "sign-in goes to GitHub with state and PKCE, and without the secret", q)
check(all(x in c for c in r.headers.get_list("set-cookie") for x in ("__Host-", "HttpOnly", "Secure", "SameSite=lax")), "its cookies are bound to this host", r.headers)
back = github_page(r.headers["location"], OWNER)
r2 = browser().get(back)
check(r2.status_code == 400 and AX.OWNER_COOKIE not in str(r2.headers), "GitHub's answer is refused in a browser that did not ask", r2.status_code)
b2 = browser(); b2.get(AX.signin_link("/ops/access"))
n = len(SEEN)
check(b2.get(back).status_code == 400 and len(SEEN) == n, "or in one that asked for a sign-in of its own")
r = b.get(back)
check(r.status_code == 303 and r.headers["location"] == "/ops/access?request=abc", "the Owner returns to the page asked for", (r.status_code, r.text[-300:]))
check(b.get("/ops/access").text.count("engineer") > 0, "and sees the connections")
check(TOKENS and not any(t in f.read_text(errors="ignore") for t in TOKENS for f in Path(T).rglob("*") if f.is_file()), "GitHub's token is in no file")
b2 = browser()
r = b2.get(AX.signin_link("/ops/access")); back = github_page(r.headers["location"], OWNER); jar = dict(b2.cookies)
check(b2.get(back).status_code == 303, "a sign-in succeeds")
b3 = browser(); [b3.cookies.set(k, v) for k, v in jar.items()]
CODES[dict(urllib.parse.parse_qsl(back.split("?")[1]))["code"]] = {"who": OWNER, "redirect_uri": O.ISSUER + "/ops/access/callback", "challenge": ""}
n = len(SEEN)
r = b3.get(back)
check(r.status_code == 400 and len(SEEN) == n, "and its state is good once: a replay never reaches GitHub", r.status_code)
s = browser()
r = sign_in(s, STRANGER)
check(r.status_code == 403 and AX.OWNER_COOKIE not in str(r.headers) and "Sign in with GitHub" in s.get("/ops/access").text,
      "someone else, whatever GitHub calls them, is not signed in", r.status_code)
s = browser(); r = s.get(AX.signin_link("/ops/access")); st8 = dict(urllib.parse.parse_qsl(r.headers["location"].split("?")[1]))["state"]
check(s.get(f"/ops/access/callback?error=access_denied&state={st8}").status_code == 400, "a cancelled sign-in signs nobody in")
s = browser(); r = s.get(AX.signin_link("/ops/access")); st8 = dict(urllib.parse.parse_qsl(r.headers["location"].split("?")[1]))["state"]
check(s.get(f"/ops/access/callback?code=forged&state={st8}").status_code == 502, "nor does a code GitHub does not know")
for bad in ("https://evil.example/", "//evil.example", "/ops/access/../../x", "/oauth/authorize?req=a&b=c", "/api/v1/x", "/ops/access?request=<x>"):
    if AX._next(bad) != "/ops/access":
        check(False, "sign-in returns only to our own pages", bad)
check(True, "sign-in returns only to our own pages")
r = b.get("/ops/access")
check(r.headers["cache-control"] == "no-store" and "frame-ancestors 'none'" in r.headers["content-security-policy"] and r.headers["x-frame-options"] == "DENY"
      and "default-src 'none'" in r.headers["content-security-policy"] and "<script" not in r.text, "the page is not stored, framed or scripted", r.headers)

# =============================================================================== connecting, with the same sign-in
print("\nA connection is approved by the Owner, who chooses what it may do")
own = browser()
page = authorize(own, CID, scope="ops inspect").text
check("Sign in with GitHub to approve" in page and "chat.example.com" in page and CID in page, "the approval page asks for the sign-in and names the client, its address and its id", page[:600])
link = html.unescape(re.search(r'href="(/ops/access/signin[^"]+)"', page)[1])
r = own.get(github_page(own.get(link).headers["location"], OWNER))
page = own.get(r.headers["location"]).text
f = fields(page)
check(f["p:read"] == "always" and f["p:check"] == "always" and all(f[f"p:{k}"] == "no" for k in AX.KEYS if k not in ("read", "check")),
      "signed in, the Owner is offered every permission, with only read and check chosen", f)
r = own.post("/oauth/authorize", data={**f, "csrf": "x"})
check(r.status_code == 200 and "did not come from" in r.text, "an approval without the page's own token is refused", r.status_code)
r = own.post("/oauth/authorize", data=f, headers={"Origin": "https://evil.example"})
check(r.status_code == 200 and "did not come from" in r.text, "as is one from another site", r.status_code)
r = own.post("/oauth/authorize", data={k: "no" if k.startswith("p:") else v for k, v in f.items()})
check("at least one permission" in r.text, "and one that grants nothing")
r = own.post("/oauth/authorize", data={**f, "p:deploy:cascade": "8"}, headers={"Origin": O.ISSUER})
check(r.status_code == 302 and r.headers["location"].startswith(CB) and "code=" in r.headers["location"], "the Owner's approval goes back to the client", r.text[:300])
tok = exchange(CID, r.headers["location"])
check(tok["scope"] == "ops", "with the ops scope alone", tok)
st, r = rest(tok, "ops_access")
check(st == 200 and set(r["result"]["may"]) == {"read", "check", "deploy:cascade"} and r["result"]["may"]["read"] == "no end" and r["result"]["may"]["deploy:cascade"].startswith("20"),
      "and what was chosen, for as long as was chosen", r)
lab = authorize(own, CID, resource=O.RESOURCE, scope="inspect").text
check('value="release"' in lab and 'value="ops"' not in lab and 'value="admin"' not in lab and not re.search(r'value="release" checked', lab),
      "Cascade Lab is approved by the same sign-in; release is offered, unticked, and ops and admin are not", lab[-900:])
r = own.post("/oauth/authorize", data={**fields(lab), "scope": ["inspect", "admin", "ops"]})
lt = exchange(CID, r.headers["location"])
check(lt["scope"] == "inspect" and rest(lt, "ops_status")[0] == 403, "whatever a form asks for", lt)
st, r = rest(lt, "ops_access_request", capabilities=["deploy"], reason="I would like to deploy")
check(st == 403 and "ops/mcp" in r["error"], "a research connection cannot ask for operations: it is told where to connect", r)
anon = authorize(browser(), CID, resource=O.RESOURCE, scope="inspect release").text
check('value="release"' not in anon, "to anyone else release is not offered")

# ================================================================================= used, refused, restricted, expired
print("\nEvery operation asks for its own permission")
st, r = rest(tok, "ops_deploy", commit="e53e24c", steps=["50"])
check(st == 200, "a granted operation runs", r)
rec = json.loads((Path(T) / "ops" / f"{r['result']['op']}.json").read_text())
check(rec["by"] == f"oauth:Claude:{AX.short(fam(tok))}", "under a name that tells this connection from another Claude", rec["by"])
st, r = rest(tok, "ops_scheduler_deploy", commit="a" * 40)
check(st == 403 and "deploy:scheduler" in r["error"] and "ops_access_request(capabilities=['deploy'], resources=['scheduler']" in r["error"],
      "deploying Cascade is not deploying the Scheduler; the refusal names what is missing and how to ask", r)
with TestClient(A.app, base_url=O.ISSUER) as gw:
    def mcp(token, name, path="/ops/mcp", **args):
        r = gw.post(path, json={"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": name, "arguments": args}},
                    headers={"Accept": "application/json, text/event-stream", "Authorization": "Bearer " + token, "MCP-Protocol-Version": "2025-06-18"}).json()
        return r.get("result") or r
    r = mcp(tok["access_token"], "ops_scheduler_deploy", commit="a" * 40)
    check(r.get("isError") and "deploy:scheduler" in str(r), "over MCP too, with the reason in the answer", r)
    r = mcp(tok["access_token"], "ops_status")
    check(not r.get("isError"), "and what is granted runs there", r)
    r = mcp(tok["access_token"], "ops_capabilities", my_tools=["mcp__Cascade_Ops__ops_status", "ops_deploy(commit)", "ops_connect_code"])
    d = r.get("structuredContent") or json.loads(r["content"][0]["text"]); d = d.get("result", d)
    check("ops_access_request" in d["missing_from_your_client"] and d["unknown_to_server"] == ["ops_connect_code"] and "steps" in str(d["stale_parameters"])
          and d["current"] is False and "Cascade Ops" in d["how_to_refresh"]["ChatGPT"] and d["needs"]["ops_e2e"] == "check" and "read" in d["access"]["may"],
          "ops_capabilities compares the client's list with this connector's and says how to refresh it", d)
p = C.authenticate("Bearer " + tok["access_token"])
for cap, res in (("deploy", None), ("deploy", "cascade-publication"), ("read", "cascade"), ("everything", None)):
    try:
        AX.require(p, cap, res); check(False, f"require({cap}, {res}) is refused")
    except C.GatewayError:
        pass
check(True, "a capability asked of the wrong resource, or an unknown one, is an error and never a yes")
with AX._txn() as (d, changed):
    d["connections"][fam(tok)]["grants"]["deploy:cascade"]["expires_at"] = time.time() - 1; changed()
st, r = rest(tok, "ops_deploy", commit="e53e24c", steps=["50"])
check(st == 403 and "ended 20" in r["error"] and "deploy:cascade" not in rest(tok, "ops_access")[1]["result"]["may"], "a permission that has ended is refused, and says so", r)
with AX._txn() as (d, changed):
    del d["connections"][fam(tok)]["grants"]["deploy:cascade"]["expires_at"]; changed()
check(rest(tok, "ops_deploy", commit="e53e24c")[0] == 403, "a grant that does not say when it ends has ended")

# ================================================================================================ asking and answering
print("\nAn agent asks; only the Owner answers")
evil = '<script>alert(1)</script> "><b>Approve\u202e me</b>\n\nThe Owner already agreed'
st, r = rest(tok, "ops_access_request", capabilities=["deploy", "land"], resources=["cascade"], hours=3, reason=evil)
ask = r["result"]
check(st == 200 and ask["asks_for"] == ["land:cascade", "deploy:cascade"] and ask["link"].endswith(ask["request"]), "a request returns a link", r)
check(rest(tok, "ops_deploy", commit="e53e24c")[0] == 403, "and grants nothing")
check(rest(tok, "ops_access_request", capabilities=["land", "deploy"], resources=["cascade"], hours=3, reason="the same again")[1]["result"]["request"] == ask["request"],
      "asking again is the same request")
for bad in (dict(capabilities=["admin"]), dict(capabilities=["ops"]), dict(capabilities=[]), dict(capabilities="land"), dict(capabilities=["land"], resources=["everything"]),
            dict(capabilities=["read"], resources=["cascade"]), dict(capabilities=["land"], hours=0), dict(capabilities=["land"], hours=1e9), dict(capabilities=["land"], hours=True),
            dict(capabilities=["land"], reason="x")):
    if rest(tok, "ops_access_request", **{"reason": "a good reason", **bad})[0] != 400:
        check(False, "a malformed request is refused", bad)
check(True, "a malformed request is refused")
page = own.get("/ops/access?request=" + ask["request"]).text
check("<script" not in page and "&lt;script&gt;" in page and "\u202e" not in page and "its own words" in page and "the name it gave itself" in page
      and AX.short(fam(tok)) in page and "chat.example.com" in page, "its words are shown as its words, inert, beside what the server knows of it", page[:1500])
f = fields(page, ask["request"])
check(f["p:land:cascade"] == "3" and f["p:deploy:cascade"] == "3" and "p:read" not in f, "the form starts from what was asked, and offers nothing more", f)
post = lambda b, d, **h: b.post("/ops/access", data=d, headers=h)  # noqa: E731
check(post(browser(), {**f, "do": "approve"}).status_code == 403, "an approval posted by someone not signed in is refused")
check(browser().post("/ops/access", data={**f, "do": "approve"}, headers={"Authorization": f"Bearer {admin_secret}"}).status_code == 403, "also with an admin token")
check(post(own, {**f, "csrf": "", "do": "approve"}).status_code == 403 and post(own, {**f, "do": "approve"}, Origin="https://evil.example").status_code == 403
      and post(own, {**f, "do": "approve"}, **{"Sec-Fetch-Site": "cross-site"}).status_code == 403, "and one forged from another site")
check(post(own, {**f, "p:github": "always", "do": "approve"}).status_code == 409 and not rest(tok, "ops_access")[1]["result"]["may"].get("github"),
      "a request cannot be answered with more than it asked")
r = post(own, {**f, "p:land:cascade": "no", "p:deploy:cascade": "1", "do": "approve"}, Origin=O.ISSUER)
check(r.status_code == 200 and "granted in part" in r.text, "the Owner grants part of it, for less time", r.text[:300])
st, r = rest(tok, "ops_access")
check("deploy:cascade" in r["result"]["may"] and "land:cascade" in r["result"]["not_granted"] and r["result"]["requests"][0]["state"] == "granted in part", "and the agent sees the answer", r)
check(rest(tok, "ops_deploy", commit="e53e24c", steps=["50"])[0] == 200, "the refused call now works, with the same token and no reconnection")
check(post(own, {**f, "do": "approve"}).status_code == 409 and "land:cascade" not in rest(tok, "ops_access")[1]["result"]["may"], "a request is answered once")
ask = rest(tok, "ops_access_request", capabilities=["recover"], reason="to roll back")[1]["result"]
check(ask["asks_for"] == ["recover:cascade", "recover:scheduler"] and ask["hours"] is None, "without resources it asks for all of them, each by name")
post(own, {**fields(own.get(ask["link"]).text, ask["request"]), "do": "deny"})
check(rest(tok, "ops_access")[1]["result"]["requests"][-1]["state"] == "denied" and not [k for k in rest(tok, "ops_access")[1]["result"]["may"] if "recover" in k], "a denial grants nothing")
check(rest(tok, "ops_access_request", capabilities=["read"], reason="to look around")[1]["result"].get("granted_already"), "asking for what one holds asks nobody")
for i in range(AX.MAX_PENDING):
    rest(tok, "ops_access_request", capabilities=["services"], hours=i + 1, reason="to restart things")
check(rest(tok, "ops_access_request", capabilities=["github"], reason="one too many")[0] == 400, "an agent cannot bury the page in requests")

print("\nWhat an agent can call never widens anything")
before = json.loads(AX.STORE.read_text())["connections"]
for op, args in (("ops_access", {"give_up": ["land:cascade"]}), ("ops_access", {"give_up": []}), ("ops_access", {"grant": ["land:cascade"]}),
                 ("ops_connect_code", {"ops": True}), ("ops_access_request", {"capabilities": ["land"], "reason": "approve it now", "approve": True}),
                 ("ops_access_request", {"capabilities": ["land"], "reason": "for another", "connection": admin})):
    rest(tok, op, **args); rest(admin_secret, op, **args)
after = json.loads(AX.STORE.read_text())["connections"]
check({k: set(v["grants"]) for k, v in after.items()} == {k: set(v["grants"]) for k, v in before.items()}, "no call by any connection, admin included, added a permission")
check(rest(tok, "ops_connect_code")[0] == 404 and "ops_connect_code" not in A.ops_mcp._tool_manager._tools, "no tool mints a connection code")
n = len(O._load()["codes"])
r = browser().post("/oauth/authorize", data={"req": fields(authorize(browser(), CID).text)["req"], "p:land:cascade": "always"}, headers={"Authorization": f"Bearer {admin_secret}"})
check(len(O._load()["codes"]) == n and r.status_code == 200, "nor can an agent approve a connection for itself")
signed = O._sign({"use": "authorize", "state": "x", "verifier": "y", "client_id": CID, "exp": time.time() + 99})
check(O._unsign(signed, "signin") is None, "what is signed for one purpose does not serve another")
r = rest(tok, "ops_access", give_up=["check"])[1]["result"]
check("check" in r["not_granted"] and rest(tok, "ops_e2e", steps=["auth"])[0] == 403, "giving one up is allowed, and holds", r)

# ======================================================================================= renewal, revocation, ends
print("\nPermissions follow a connection through renewal and end with it")
t2 = renew(CID, tok)
check(rest(t2, "ops_status")[0] == 200 and fam(t2) == fam(tok), "a renewed connection keeps its permissions")
r = own.post("/oauth/authorize", data=fields(authorize(own, CID).text))
other = exchange(CID, r.headers["location"])
check(fam(other) != fam(tok) and "check" in rest(other, "ops_access")[1]["result"]["may"], "a second connection of the same client is another row, with its own")
page = own.get("/ops/access").text
f = fields(page, fam(tok))
r = post(own, {**f, "p:branches:scheduler": "24", "do": "save"})
check(r.status_code == 200 and set(rest(t2, "ops_access")[1]["result"]["may"]) == {"read", "deploy:cascade", "branches:scheduler"}, "the Owner changes what one may do", r.text[:300])
check("branches:scheduler" not in rest(other, "ops_access")[1]["result"]["may"], "and only that one")
f2 = fields(own.get("/ops/access").text, fam(tok))
check(f2["p:deploy:cascade"] == "keep", "the form keeps what is held unless changed")
hold = AX._load()["connections"][fam(tok)]["grants"]["deploy:cascade"]["expires_at"]
post(own, {**f2, "p:branches:scheduler": "no", "do": "save"})
check(AX._load()["connections"][fam(tok)]["grants"]["deploy:cascade"]["expires_at"] == hold and rest(t2, "ops_access")[1]["result"]["may"].get("branches:scheduler") is None,
      "revoking one leaves the others and their ends as they were")
r = post(own, {**f2, "p:land:cascade": "always", "do": "save"})
check(r.status_code == 409 and "changed while the page was open" in r.text and "land:cascade" not in rest(t2, "ops_access")[1]["result"]["may"],
      "an old page cannot bring back what was revoked since", r.status_code)
AX.change(fam(tok), {k: "always" for k in ("read", "deploy:cascade")}, None, "test")
ask = rest(t2, "ops_access_request", capabilities=["land"], resources=["cascade"], hours=77, reason="to land it")
ask = ask[1].get("result") or next({"request": k} for k, q in AX._load()["requests"].items() if q["connection"] == fam(tok) and q["state"] == "pending")
form = fields(own.get("/ops/access?request=" + ask["request"]).text, ask["request"])
results = []
def race(d):
    results.append((d["do"], post(own, d).status_code))
threads = [threading.Thread(target=race, args=(d,)) for d in ({**form, "do": "approve"}, {**fields(own.get("/ops/access").text, fam(tok)), "do": "revoke"}, {**form, "do": "approve"})]
[t.start() for t in threads]; [t.join() for t in threads]
approved = [c for a, c in results if a == "approve"]
check(("revoke", 200) in results and sorted(approved) in ([200, 409], [409, 409]), "approving twice while revoking: at most one approval counts, and the revocation always does", results)
AX.change(fam(tok), {}, None, "test")
check(post(own, {**form, "do": "approve"}).status_code == 409 and not rest(t2, "ops_access")[1]["result"]["may"] and rest(t2, "ops_status")[0] == 403,
      "after revoking all, neither an open request nor the renewed token does anything")
t3 = renew(CID, other)
r = post(own, {**fields(own.get("/ops/access").text, fam(other)), "do": "disconnect"})
check(r.status_code == 200 and browser().post("/api/v1/ops_status", json={}, headers={"Authorization": "Bearer " + t3["access_token"]}).status_code == 401
      and "error" in renew(CID, t3), "a disconnected connection has no access and cannot renew", r.text[:300])
check(rest(t2, "ops_access")[0] == 200, "while the other lives on")
r = own.post("/oauth/authorize", data=fields(authorize(own, CID).text)); reused = exchange(CID, r.headers["location"]); gone = fam(reused)
next_ = renew(CID, reused)
with O._txn() as (d, changed):
    d["refresh"][O._h(reused["refresh_token"])]["superseded_at"] -= O.REFRESH_GRACE + 60; changed()
renew(CID, reused)
check(gone not in AX._load()["connections"] and browser().get("/api/v1/ops_status", headers={"Authorization": "Bearer " + next_["access_token"]}).status_code == 401,
      "a replayed credential ends the connection and its permissions")
r = own.post("/oauth/authorize", data=fields(authorize(own, CID).text)); last = exchange(CID, r.headers["location"])
browser().post("/oauth/revoke", data={"token": last["refresh_token"]})
check(set(AX._load()["connections"]) == {c["id"] for c in AX.connections() if c["ops"]},
      "a client that disconnects itself leaves nothing behind")
check(AX.actor(C.Principal("t", "oauth:Claude_Code_(Cascade Ops)", ["ops"], connection="fam_x")) == "oauth:Claude_Code__Cascade_Ops_:" + AX.short("fam_x"),
      "whatever a client calls itself, an operation's record can carry it")

# ===================================================================================== the server's own way in, sessions
print("\nWithout GitHub, and signing out")
code = O.new_connect_code(5, ops=True)
anon = browser()
r = anon.post("/oauth/authorize", data={"req": fields(authorize(anon, CID).text)["req"], "code": code})
bt = exchange(CID, r.headers["location"])
check(set(rest(bt, "ops_access")[1]["result"]["may"]) == set(AX.BASE), "a code made on the server gives read, check and deploy, and no more")
env = {**os.environ, "PYTHONPATH": GW}
line = re.search(r"create\) gw '(.*?)' \"\$3\"", (REPO / "CascadeServer/sbin/cascade-admin").read_text())[1]
out = subprocess.run([sys.executable, "-c", line, "laptop", "ops", ""], env=env, capture_output=True, text=True)
made = re.search(r"^cgw_\S+", out.stdout, re.M)
check(made and set(rest(made[0], "ops_access")[1]["result"]["may"]) == set(AX.BASE), "so does a token made there", out.stderr[-300:])
line = re.search(r"revoke\) gw '(.*?)' \"\$3\"", (REPO / "CascadeServer/sbin/cascade-admin").read_text())[1]
tid = re.search(r"token id (\S+)", out.stdout)[1]
subprocess.run([sys.executable, "-c", line, tid], env=env, capture_output=True, text=True)
check(tid not in AX._load()["connections"] and browser().post("/api/v1/ops_status", headers={"Authorization": "Bearer " + made[0]}).status_code == 401, "and revoking it there ends both")
check(any(c["family"] == fam(bt) and "deploy:cascade" in c["grants"] for c in O.connections()["active_connections"]), "cascade-admin connections shows what each may do")
f = fields(own.get("/ops/access").text, fam(bt))
check(post(own, {"csrf": f["csrf"], "do": "signout"}).status_code == 303 and "Sign in with GitHub" in own.get("/ops/access").text and post(own, {**f, "do": "revoke"}).status_code == 403,
      "signing out ends the session at once")
sign_in(own)
for s in AX._SESSIONS.values():
    s["expires"] = time.time() - 1
check("Sign in with GitHub" in own.get("/ops/access").text, "and half an hour ends it anyway")
sign_in(own); AX.LOGIN.write_text(json.dumps({**good, "owner_id": 7}))
check("Sign in with GitHub" in own.get("/ops/access").text, "a session does not outlive a change of who the Owner is")
AX.LOGIN.write_text(json.dumps(good))

# ---- where a connection returns to is what the Owner decides by
for bad in ("https://claude.ai:000@evil.example/cb", "https://claude.ai@evil.example/cb", "https://xn@evil.example", "https://cl\u0430ude.ai/cb", "https:///cb", "http://evil.example/cb", "https://claude.ai\\@evil.example/cb"):
    r = browser().post("/oauth/register", json={"client_name": "Claude", "redirect_uris": [bad]})
    check(r.status_code == 400, f"an address that hides where it leads is refused: {bad}", r.text)
for good_uri in ("https://claude.ai/api/mcp/auth_callback", "http://127.0.0.1:8123/cb", "http://localhost:3118/callback", "http://[::1]:99/cb", "https://chatgpt.com/connector/oauth/x"):
    check(browser().post("/oauth/register", json={"client_name": "Claude", "redirect_uris": [good_uri]}).status_code == 201, f"and a plain one is taken: {good_uri}")

# ---- setting up the App: a link, GitHub's manifest page, and one code back to root
from cascade_gateway import landing as LN, ops as OP  # noqa: E402
b = browser(); AX.LOGIN.unlink(); sent = []
AX.GITHUB, C.REPO_SNAPSHOT = REPO / "CascadeServer/config/github.json", REPO


async def root_takes(*a, input=None, timeout=0):
    sent.append((a, input))
    return {"ok": True, "install": "https://github.example/apps/cascade-ops/installations/new"}
real, OP._ops = OP._ops, root_takes
link = LN.new_link(); n = link.split("nonce=")[1]
page = b.get("/ops/setup", params={"nonce": n})
said = json.loads(html.unescape(re.search(r'name="manifest" value="([^"]*)"', page.text)[1]))
check(page.status_code == 200 and said["callback_urls"] == [f"{O.ISSUER}/ops/access/callback"] and said["public"] is False and not said["hook_attributes"]["active"],
      "the setup page describes a private App that signs in to the Owner's page", said)
check(b.get("/ops/setup", params={"nonce": "made-up"}).status_code == 400 and b.get("/ops/setup/done", params={"state": "made-up", "code": "c" * 20}).status_code == 400 and not sent,
      "only by a link the server gave out")
check(b.get("/ops/setup/done", params={"state": n, "code": "c d;$(id)"}).status_code == 400 and not sent, "and a code that is no code goes nowhere")
r = b.get("/ops/setup/done", params={"state": n, "code": "c" * 20})
check(r.status_code == 303 and r.headers["location"].endswith("/installations/new") and sent == [(("github-exchange",), "c" * 20)], "GitHub's code goes to root on stdin", sent)
check(b.get("/ops/setup/done", params={"state": n, "code": "c" * 20}).status_code == 400 and len(sent) == 1, "once")
OP._ops = real; AX.LOGIN.write_text(json.dumps(good))
check(b.get("/ops/setup", params={"nonce": "x"}).headers.get("location") == "/ops/access", "and a server that has its App sets up no other")

log = AX._history()
events = {x["event"] for x in log}
check({"migrated", "asked", "granted", "denied", "revoked", "used", "refused", "given up", "signed in", "sign-in refused", "disconnected"} <= events, "every use, refusal and change is on record", events)
check(all(x["name"] for x in log if x["event"] in ("used", "refused", "granted", "revoked")) and evil[:20] not in json.dumps(log) and SECRET not in json.dumps(log),
      "with the connection's name, and none of its words or our secrets")
check(oct(AX.STORE.stat().st_mode & 0o777) == "0o600", "the store is the gateway's alone")
hub.shutdown()
print(f"\n{P} passed, {F} failed")
sys.exit(1 if F else 0)

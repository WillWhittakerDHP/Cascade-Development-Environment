"""Landing over the gateway: ops_land, the server's GitHub App (ops_setup and its two pages), and the repository settings the App
may apply (ops_github). The work is root's: cascade-ops starts cascade-land in the operation's own unit, and cascade-github
holds the App's key. Nothing here sees a credential; the setup page passes GitHub's one-time code on and forgets it.

Making the App (once): ops_setup gives a link. Its page sends the Owner's browser to GitHub with the App's description
(GitHub's manifest flow); the Owner confirms there, signed in as they already are; GitHub returns the browser here with a code,
which root exchanges for the App's credentials and keeps only if the App belongs to the Owner's account. So whoever opens
the link, only the Owner can complete it. Then GitHub asks on which repositories to install the App.
"""
from __future__ import annotations

import asyncio, html, json, os, re, secrets, time

from starlette.requests import Request
from starlette.responses import RedirectResponse
from starlette.routing import Route

from . import access as AX, core as C, oauth as O

REPOS, SETUP_TTL = ("cascade", "scheduler"), 1800
SHA_RE = re.compile(r"[0-9a-f]{40}")
SETTINGS = ("checks-source", "actions-off")
STORE = C.STATE / "secrets" / "github-app-setup.json"        # digests of the links given out, until used or lapsed


def manifest():
    """The App as this server wants it. Root compares what GitHub made with the same lines of the policy."""
    app = json.loads((C.REPO_SNAPSHOT / "CascadeServer/config/landing.json").read_text())["app"]
    return {"name": "Cascade Ops", "url": O.ISSUER, "public": False, "default_permissions": app["permissions"], "default_events": app["events"],
            "hook_attributes": {"url": f"{O.ISSUER}/healthz", "active": False}, "redirect_url": f"{O.ISSUER}/ops/setup/done",
            "callback_urls": [f"{O.ISSUER}/ops/access/callback"], "setup_url": f"{O.ISSUER}/ops/access",
            "description": "Checks changes on the Cascade server, lands them on main, and signs the Owner in to Cascade Ops."}


def _links():
    try:
        return {k: t for k, t in json.loads(STORE.read_text()).items() if t > time.time()}
    except (OSError, ValueError):
        return {}


def new_link():
    n = secrets.token_urlsafe(24)
    with C.store_lock("setup"):
        STORE.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        C.atomic_json(STORE, {**_links(), O._h(n): time.time() + SETUP_TTL}); os.chmod(STORE, 0o600)
    return f"{O.ISSUER}/ops/setup?nonce={n}"


def _spend(n):
    with C.store_lock("setup"):
        d = _links()
        ok = d.pop(O._h(n), None) is not None
        if ok:
            C.atomic_json(STORE, d); os.chmod(STORE, 0o600)
        return ok


async def setup_page(request: Request):
    n = request.query_params.get("nonce", "")
    if AX.login_config():
        return RedirectResponse("/ops/access", 303)
    if O._h(n) not in _links():
        return AX.shell("This link has lapsed", "<p>Ask your agent for a new one (ops_setup).</p>", 400)
    site = json.loads(AX.GITHUB.read_text())["new_app"]
    return AX.shell("Set up Cascade Ops on GitHub", f"""<p>This makes a private GitHub App in your account. With it the server lands
changes it has checked, and you sign in here to decide what each agent may do.</p><div class="box"><b>1.</b> GitHub shows the App. Tap
<i>Create GitHub App</i>.<br><b>2.</b> GitHub asks where to install it. Choose <i>Only select repositories</i> and pick
Cascade-Development-Environment, Cascade and DHP_Differential_Scheduler.</div>
<form method="post" action="{html.escape(site + '?state=' + n)}">
<input type="hidden" name="manifest" value="{html.escape(json.dumps(manifest()))}"><button class="go">Continue on GitHub</button></form>
<p><small>No key or password is shown or typed. The App's key stays on the server, readable by root alone.</small></p>""",
                    form_action="/".join(site.split("/")[:3]))


async def setup_done(request: Request):
    q = request.query_params
    if not re.fullmatch(r"[A-Za-z0-9_-]{10,200}", q.get("code", "")) or not _spend(q.get("state", "")):
        return AX.shell("Nothing was set up", "<p>This page was opened without a setup in progress. Ask your agent for a new link "
                        "(ops_setup). If GitHub made an App, delete it there first.</p>", 400)
    from . import ops as P
    try:
        got = await P._ops("github-exchange", input=q["code"], timeout=60)
    except C.GatewayError as e:
        return AX.shell("Nothing was set up", f'<p class="err">{html.escape(str(e))}</p>', 502)
    return RedirectResponse(got["install"], 303, headers={"Cache-Control": "no-store"})


ROUTES = [Route("/ops/setup", setup_page, methods=["GET"]), Route("/ops/setup/done", setup_done, methods=["GET"])]
PUBLIC_PATHS = tuple(r.path for r in ROUTES)


def register(mcp, me, RO, run, by):
    """The tools, and their REST operations. `run` starts cascade-ops; `by` names the connection."""

    def repository(name):
        if name not in REPOS:
            raise C.GatewayError(f"repository: {' or '.join(REPOS)}")
        return name

    @mcp.tool()
    async def ops_land(repository: str, source: str, expected_main: str, message: str = "", check_only: bool = False) -> dict:
        """Put a pushed change on main after the server has checked it (land; check_only=true needs only check, and stops after the
        checks). repository: "cascade" (Cascade-Development-Environment) or "scheduler" (DHP_Differential_Scheduler). source: the
        full commit that holds the change, on any ordinary branch. expected_main: the full commit of main you made it against
        and looked at; if main is elsewhere nothing starts. What stands between main and source becomes ONE commit
        (message: needed when source is several commits ahead). The checks come from the deployed policy, run on the
        server in sandboxes without credentials, and what passed is what lands, exactly. If main moves meanwhile, the change
        is rebuilt on it and checked again. Returns an operation id at once; follow it with ops_status, whose `landing` gives
        each check, the failures with their output, and `landed`, the commit now on main. The same call again is safe.
        A Cascade change to code the server runs needs land:server as well. Landing deploys nothing: ops_deploy and ops_scheduler_deploy do. It starts no GitHub Actions."""
        p = me(); repo = _repo(repository)
        AX.require(p, "check") if check_only is True else AX.require(p, "land", repo)
        for k, v in (("source", source), ("expected_main", expected_main)):
            if not isinstance(v, str) or not SHA_RE.fullmatch(v):
                raise C.GatewayError(f"{k}: a full commit, 40 hexadecimal digits")
        if not isinstance(message, str) or len(message) > 10000:
            raise C.GatewayError("message: up to 10000 characters")
        kind = ["--check"] if check_only is True else ["--server-code"] if repo == "cascade" and "land:server" in AX.describe(p)["may"] else []
        return await run("land", by(p), repo, source, expected_main, *kind, input=message, timeout=90)
    _repo = repository

    @mcp.tool()
    async def ops_setup() -> dict:
        """The server's GitHub App (read): what it may do and where it is installed; or, while there is none, a link that lets Will
        make it from a phone in two taps. Landing, the access page and ops_github need it. Give Will the link as it is."""
        AX.require(me(), "read")
        if AX.login_config():
            return await run("github-status", timeout=60)
        return {"app": None, "link": new_link(), "valid_minutes": SETUP_TTL // 60,
                "for": "Will, signed in to GitHub as the owner of the repositories; an App made by anyone else is refused"}

    @mcp.tool()
    async def ops_github(repository: str, setting: str, digest: str | None = None) -> dict:
        """One listed setting of a repository on GitHub (github; the preview needs read). setting: "checks-source": main accepts
        a commit only with the check `checks` made by this server's App; every other rule stays as it is. "actions-off":
        GitHub Actions disabled for the repository. Without digest: the setting now, what it would become, and a digest. With that
        digest: apply exactly that, then read it back. A setting that would drop or loosen a rule is refused."""
        p = me(); repo = _repo(repository)
        if setting not in SETTINGS:
            raise C.GatewayError(f"setting: {' or '.join(SETTINGS)}")
        if digest is None:
            AX.require(p, "read")
        else:
            AX.require(p, "github")
            if not isinstance(digest, str) or not re.fullmatch(r"[0-9a-f]{64}", digest):
                raise C.GatewayError("digest: the one the preview gave")
        return await run("github-setting", by(p), repo, setting, *([digest] if digest else []), timeout=90)

    return {"ops_land": (ops_land, True), "ops_setup": (ops_setup, True), "ops_github": (ops_github, True)}

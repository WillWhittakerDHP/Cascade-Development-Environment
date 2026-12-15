"""The card atlas: one page over the whole research memory, served privately at https://<lessons host>/atlas/.

Two things, kept apart so each can change without the other:

  the page   Atlas/app/index.html on the `atlas` branch of Cascade-Development-Environment (GitHub). That branch
             is the one authoritative source. Claude Code edits it with git; ChatGPT (or any Lab client) edits it
             in a Lab workspace made with base="atlas", previews it at /atlas/preview/<workspace>/, and accepts it
             with atlas_accept, which fast-forwards the branch. The gateway re-reads the branch at most once a
             minute, so an accepted change appears at the bookmark without a deploy.
  the data   an edition per research-memory commit, built and kept by the research service
             (ROOT/atlas/editions/<commit>.json, never rewritten). The page fetches it; nothing in the page is data,
             so a refresh of the data never touches a visual edit.

Readers: anyone (the site is open, Owner 9 Dec 2026). Laying out a new edition is limited per address (BUILDS).
URLs: /atlas/ (latest), /atlas/e/<commit>/ (an edition, for permalinks), /atlas/preview/<ws>/ (a draft);
#card=<id> selects a card, &view=neighbourhood|map, &relates=0 hides relates.
"""
from __future__ import annotations

import asyncio, collections, html, json, os, re, subprocess, time
from pathlib import Path

from starlette.requests import Request
from starlette.responses import HTMLResponse, JSONResponse, Response
from starlette.routing import Route

from . import core as C, lessons as LS, research as R

BRANCH = "atlas"
PAGE = "Atlas/app/index.html"
README = "Atlas/README.md"
SOURCE_URL = os.environ.get("CASCADE_ATLAS_SOURCE_URL", C.REPO_URL)
SOURCE_GIT = C.STATE / "atlas" / "source.git"
REFETCH = 60                                    # seconds between looks at the branch
HEX = re.compile(r"[0-9a-f]{7,40}")
_src = {"at": 0.0, "commit": None, "lock": None}
_building: dict[str, asyncio.Task] = {}


def public_url(path=""):
    return f"https://{LS.HOST or '<lessons host>'}/atlas/{path}"


# ------------------------------------------------------------------------------------------- the page source

def _git(*args, check=True):
    p = subprocess.run(["git", f"--git-dir={SOURCE_GIT}", "-c", "core.hooksPath=/dev/null", *args],
                       env={"PATH": "/usr/bin:/bin", "HOME": str(C.STATE), "GIT_TERMINAL_PROMPT": "0",
                            "GIT_CONFIG_NOSYSTEM": "1"}, capture_output=True, timeout=120)
    if check and p.returncode:
        raise C.GatewayError(f"atlas source: git {args[0]} failed: {p.stderr.decode(errors='replace')[-400:]}")
    return p.stdout


def _fetch_source(force=False):
    if not force and time.monotonic() - _src["at"] < REFETCH and _src["commit"]:
        return _src["commit"]
    if not SOURCE_GIT.exists():
        SOURCE_GIT.parent.mkdir(parents=True, exist_ok=True)
        _git("init", "-q", "--bare")
    r = subprocess.run(["git", f"--git-dir={SOURCE_GIT}", "fetch", "-q", "--depth=200", SOURCE_URL,
                        f"+refs/heads/{BRANCH}:refs/heads/{BRANCH}"],
                       env={"PATH": "/usr/bin:/bin", "HOME": str(C.STATE), "GIT_TERMINAL_PROMPT": "0"},
                       capture_output=True, timeout=120)
    _src["at"] = time.monotonic()
    if r.returncode and not _src["commit"]:
        # Offline but fetched before: serve what we have.
        have = _git("rev-parse", "-q", "--verify", f"refs/heads/{BRANCH}", check=False).decode().strip()
        if not have:
            raise C.GatewayError("the atlas page source (branch atlas) could not be fetched")
    _src["commit"] = _git("rev-parse", f"refs/heads/{BRANCH}").decode().strip()
    return _src["commit"]


async def source():
    if _src["lock"] is None:
        _src["lock"] = asyncio.Lock()
    async with _src["lock"]:
        commit = await asyncio.to_thread(_fetch_source)
    page = await asyncio.to_thread(_git, "show", f"{commit}:{PAGE}")
    return commit, page.decode("utf-8", errors="replace")


def source_info(commit=None):
    repo = SOURCE_URL.removesuffix(".git")
    return {"repository": repo, "branch": BRANCH, "page": PAGE, "readme": README, "commit": commit,
            "view_source": f"{repo}/blob/{BRANCH}/{PAGE}", "history": f"{repo}/commits/{BRANCH}/Atlas",
            "edit": ("Claude Code: git checkout atlas, edit Atlas/app/index.html, push to atlas (the served page "
                     "follows within a minute). Any Lab client (ChatGPT included): workspace_create(ws, "
                     "base=\"atlas\"), file_read/file_write Atlas/app/index.html, open the preview link, then "
                     "atlas_accept(ws, message)."),
            "preview": public_url("preview/<workspace>/"),
            "data": "The page holds no data: it fetches editions from /atlas/data/, so data refreshes never touch "
                    "an edit. Keep it that way: read the config element and fetch."}


def _inject(page: str, config: dict):
    tag = ('<script id="atlas-config" type="application/json">'
           + json.dumps(config).replace("</", "<\\/") + "</script>")
    m = re.search(r"<head[^>]*>", page, re.I)
    return page[:m.end()] + tag + page[m.end():] if m else tag + page


# ------------------------------------------------------------------------------------------- access

# The atlas is open (Owner, 9 Dec 2026): anyone on the lessons host reads it. What is limited is cost: laying out an
# edition that doesn't exist yet takes seconds of the research service, so one address may start BUILDS an hour.
BUILDS = 12
_builds: dict[str, "collections.deque"] = {}


def _ours(r: Request):
    return None if LS._ours(r) else Response(status_code=404)


async def _new_build_allowed(r: Request, at):
    """True when the edition at `at` (None: the head) exists, or this address may start one more build."""
    try:
        eds = await _json("/atlas/editions", {})
    except C.GatewayError:
        return True
    want = (eds["head"] if at is None else at).lower()
    if any(e["commit"].startswith(want) for e in eds["editions"]):
        return True
    return not LS._limited(_builds, r.client.host if r.client else "?", BUILDS)


def gated(fn):
    async def h(r: Request):
        denied = _ours(r)
        if denied is not None:
            return denied
        try:
            return await fn(r)
        except C.NotFound as e:
            return JSONResponse({"ok": False, "error": str(e)}, 404)
        except C.GatewayError as e:
            return JSONResponse({"ok": False, "error": str(e)}, getattr(e, "status", 400))
    return h


# ------------------------------------------------------------------------------------------- research data

async def _raw(path, body, timeout=600):
    """The research service's reply bytes, unparsed (an edition is served exactly as stored)."""
    try:
        reader, writer = await asyncio.wait_for(asyncio.open_unix_connection(R.SOCK), 10)
    except (OSError, asyncio.TimeoutError):
        raise R.Unavailable("the research memory service is not running")
    raw = json.dumps(body).encode()
    writer.write(f"POST {path} HTTP/1.1\r\nHost: research\r\nContent-Type: application/json\r\n"
                 f"Content-Length: {len(raw)}\r\nConnection: close\r\n\r\n".encode() + raw)
    await writer.drain()
    data = await asyncio.wait_for(reader.read(), timeout)
    writer.close()
    head, _, payload = data.partition(b"\r\n\r\n")
    lines = head.decode("latin-1").split("\r\n")
    hdrs = {k.strip().lower(): v.strip() for k, _, v in (x.partition(":") for x in lines[1:])}
    return int(lines[0].split()[1]), hdrs, payload


async def _json(path, body):
    code, _, payload = await _raw(path, body, timeout=180)
    res = json.loads(payload or b"{}")
    if code != 200:
        raise (C.NotFound if code == 404 else C.GatewayError)(f"research memory refused ({code}): {res.get('error')}")
    res.pop("ok", None)
    return res


async def _edition(at):
    code, hdrs, payload = await _raw("/atlas/edition", {"at": at} if at else {})
    if code != 200:
        err = json.loads(payload or b"{}").get("error")
        raise (C.NotFound if code in (400, 404) else C.GatewayError)(f"edition: {err}")
    return hdrs.get("x-atlas-commit"), payload


def _build_head():
    t = _building.get("head")
    if t is None or t.done():
        _building["head"] = asyncio.create_task(_edition(None))


def _data_response(commit, payload, extra=None):
    h = {"Cache-Control": "private, max-age=31536000, immutable" if not extra else "no-store",
         "X-Atlas-Commit": commit or ""}
    h.update(extra or {})
    return Response(payload, media_type="application/json", headers=h)


async def data_latest(r: Request):
    """The current memory's edition if built; otherwise the newest built one at once, with X-Atlas-Building naming
    the head being built (?wait=1 waits for it instead)."""
    eds = await _json("/atlas/editions", {})
    head, built = eds["head"], eds["editions"]
    if (r.query_params.get("wait") or not built) and not any(e["commit"] == head for e in built) \
            and not await _new_build_allowed(r, None):
        return JSONResponse({"ok": False, "error": "too many new editions requested from here; try again later"}, 429)
    if r.query_params.get("wait") or not built or any(e["commit"] == head for e in built):
        c, p = await _edition(None)
        return _data_response(c, p, {"X-Atlas-Head": head})
    _build_head()
    newest = max(built, key=lambda e: e.get("commit_time") or "")
    c, p = await _edition(newest["commit"])
    return _data_response(c, p, {"X-Atlas-Head": head, "X-Atlas-Building": head})


async def data_at(r: Request):
    at = r.path_params["commit"].lower()
    if not HEX.fullmatch(at):
        raise C.GatewayError("an edition is named by its memory commit (7-40 hex digits)")
    if not await _new_build_allowed(r, at):
        return JSONResponse({"ok": False, "error": "too many new editions requested from here; try again later "
                                                    "(editions already laid out open at once)"}, 429)
    c, p = await _edition(at)
    if len(at) < 40:            # a short name may grow ambiguous: don't let a cache keep it forever
        return _data_response(c, p, {"X-Atlas-Resolved": c})
    return _data_response(c, p)


async def edition_citations(r: Request):
    commit = r.path_params["commit"]
    if not re.fullmatch(r"[0-9a-f]{40}", commit):
        return JSONResponse({"error": "A full memory commit is required."}, 400)
    code, _, raw = await _raw("/atlas/citations", {"at": commit})
    if code != 200:
        return Response(raw, status_code=code, media_type="application/json", headers={"Cache-Control": "no-store"})
    return _data_response(commit, raw)


async def api_card(r: Request):
    q = r.query_params
    return JSONResponse(await _json("/atlas/card", {k: q.get(k) for k in ("id", "at") if q.get(k)}),
                        headers={"Cache-Control": "private, max-age=300"})


async def api_editions(r: Request):
    return JSONResponse(await _json("/atlas/editions", {}), headers={"Cache-Control": "no-store"})


async def api_changes(r: Request):
    q = r.query_params
    body = {"focus": q.get("focus"), "since": q.get("since"), "until": q.get("until"),
            "neighbours": q.get("neighbours") not in (None, "", "0", "false")}
    return JSONResponse(await _json("/changes", {k: v for k, v in body.items() if v not in (None, "")}),
                        headers={"Cache-Control": "no-store"})


async def api_source(r: Request):
    commit = await asyncio.to_thread(_fetch_source)
    return JSONResponse(source_info(commit), headers={"Cache-Control": "no-store"})


# ------------------------------------------------------------------------------------------- pages

async def _page(page, config, source_commit):
    config = dict(config, base="/atlas/", url=public_url(), source=source_info(source_commit))
    return HTMLResponse(_inject(page, config), headers={"Cache-Control": "no-store",
                                                         "Content-Security-Policy": "frame-ancestors 'none'"})


async def page_latest(r: Request):
    commit, page = await source()
    return await _page(page, {"mode": "latest", "edition": None}, commit)


async def page_edition(r: Request):
    at = r.path_params["commit"].lower()
    if not HEX.fullmatch(at):
        return Response("an edition is named by its memory commit", status_code=404)
    commit, page = await source()
    return await _page(page, {"mode": "edition", "edition": at}, commit)


async def page_preview(r: Request):
    ws = r.path_params["ws"]
    m = await asyncio.to_thread(C.get_ws, ws)
    if m.get("base") != BRANCH:
        raise C.GatewayError(f"{ws} was not made from the atlas branch (workspace_create base=\"atlas\")")
    page = await asyncio.to_thread(C.read_file, ws, PAGE)
    at = r.query_params.get("at")
    return await _page(page, {"mode": "preview", "workspace": ws,
                              "edition": at.lower() if at and HEX.fullmatch(at.lower()) else None,
                              "accept": f"atlas_accept(workspace=\"{ws}\", message=…)"}, None)


async def to_slash(r: Request):
    return Response(status_code=308, headers={"Location": r.url.path + "/"})


ROUTES = [Route("/atlas", to_slash), Route("/atlas/", gated(page_latest)),
          Route("/atlas/e/{commit}", to_slash), Route("/atlas/e/{commit}/", gated(page_edition)),
          Route("/atlas/preview/{ws}", to_slash), Route("/atlas/preview/{ws}/", gated(page_preview)),
          Route("/atlas/data/latest", gated(data_latest)), Route("/atlas/data/{commit}.json", gated(data_at)),
          Route("/atlas/data/{commit}/citations.json", gated(edition_citations)),
          Route("/atlas/api/card", gated(api_card)), Route("/atlas/api/editions", gated(api_editions)),
          Route("/atlas/api/changes", gated(api_changes)), Route("/atlas/api/source", gated(api_source))]
PUBLIC_PREFIX = "/atlas/"         # and "/atlas" itself (app.Auth): the cookie gate above guards them


# ------------------------------------------------------------------------------------------- accepting a draft

def accept(principal: C.Principal, ws: str, message: str):
    """Commit the workspace's Atlas/ changes and fast-forward the atlas branch to them."""
    C.require(principal, "lean")
    m = C.get_ws(ws)
    if m.get("base") != BRANCH:
        raise C.GatewayError(f"{ws} was not made from the atlas branch; make one with workspace_create(base=\"atlas\")")
    if not message or len(message) > 2000:
        raise C.GatewayError("a commit message (≤2000 chars) is required")
    C.git(ws, "fetch", "-q", "origin", f"+refs/heads/{BRANCH}:refs/remotes/origin/{BRANCH}")
    # Only Atlas/ is taken; anything else in the workspace (notes, reports) stays there, uncommitted.
    left = [x[3:].strip('"') for x in C.git(ws, "status", "--porcelain", "--untracked-files=all").splitlines()
            if x[3:] and not x[3:].strip('"').startswith("Atlas/")]
    C.git(ws, "reset", "-q")
    C.git(ws, "add", "-A", "--", "Atlas")
    if C.git(ws, "diff", "--cached", "--name-only").strip():
        author = f"{principal.name} via Cascade Lab <cascade-lab@users.noreply.github.com>"
        C.git(ws, "-c", f"user.name={principal.name} (Cascade Lab {ws})", "-c",
              "user.email=cascade-lab@users.noreply.github.com", "commit", "-q", f"--author={author}", "-m",
              message + f"\n\nCascade-Lab-Workspace: {ws}\nCascade-Atlas-Accepted-By: {principal.name}")
    tip = f"refs/remotes/origin/{BRANCH}"
    if C.git(ws, "rev-parse", "HEAD").strip() == C.git(ws, "rev-parse", tip).strip():
        return {"accepted": False, "note": "nothing to accept: the draft's Atlas/ matches the atlas branch",
                "left_in_workspace": left[:50]}
    rebased = False
    if _not_ancestor(ws, tip):
        # The branch moved since the draft began (someone else accepted, or Claude Code pushed): replay the draft.
        p = C.git(ws, "-c", "user.name=Cascade Lab", "-c", "user.email=cascade-lab@users.noreply.github.com",
                  "rebase", "-q", "--autostash", tip, check=False)
        if _rebasing(ws):
            C.git(ws, "rebase", "--abort", check=False)
            raise C.GatewayError("the atlas branch changed since this draft began and the two edits conflict; "
                                 "start a fresh draft (workspace_create base=\"atlas\") and redo the edit there"
                                 + (f" ({p[-300:]})" if p else ""))
        rebased = True
    touched = [x for x in C.git(ws, "diff", "--name-only", f"{tip}..HEAD").splitlines() if x]
    if any(not x.startswith("Atlas/") for x in touched):
        raise C.GatewayError("the draft's history touches files outside Atlas/: " + ", ".join(touched[:20]))
    page = C.git(ws, "show", f"HEAD:{PAGE}", check=False)
    if "<html" not in page.lower() or len(page) > C.MAX_FILE:
        raise C.GatewayError(f"{PAGE} is missing or is not an HTML page; nothing accepted")
    res = C.push_branch(ws, BRANCH)
    if not res.get("pushed"):
        raise C.GatewayError(f"the atlas branch was not updated: {res.get('why') or res.get('detail')}")
    head = C.git(ws, "rev-parse", "HEAD").strip()
    _src["at"] = 0.0                       # the bookmark shows it on the next request
    return {"accepted": True, "commit": head, "files": touched, "replayed_onto_newer_branch": rebased,
            "left_in_workspace": left[:50],
            "url": public_url(), "history": source_info()["history"],
            "note": "Live at the atlas URL now (reload). The workspace can carry on with further edits, or be retired."}


def _not_ancestor(ws, tip):
    return subprocess.run(["git", f"--git-dir={C.ws_gitdir(ws)}", "merge-base", "--is-ancestor", tip, "HEAD"],
                          env={"PATH": "/usr/bin:/bin", "HOME": str(C.STATE)}, capture_output=True).returncode == 1


def _rebasing(ws):
    gd = Path(C.ws_gitdir(ws))
    return (gd / "rebase-merge").exists() or (gd / "rebase-apply").exists()


async def info():
    commit = None
    try:
        commit = await asyncio.to_thread(_fetch_source)
    except C.GatewayError:
        pass
    return {"url": public_url(), "edition_permalink": public_url("e/<memory commit>/#card=<card id>"),
            "preview": public_url("preview/<workspace>/"), "source": source_info(commit),
            "access": "open: anyone can read it"}


def register(mcp, me, RO):
    @mcp.tool(annotations=RO)
    async def atlas_info() -> dict:
        """The card atlas: its private URL, where its page source lives, and how to edit and preview it. Every
        current card in the research memory on one map, with neighbourhoods, a card reader, relations and editions
        over time. To change how it looks: workspace_create(ws, base="atlas"), edit Atlas/app/index.html with
        file_read/file_write, open the preview link (preview/<ws>/), then atlas_accept. Link into it with
        …/atlas/e/<memory commit>/#card=<card id>."""
        return await info()

    @mcp.tool()
    async def atlas_accept(workspace: str, message: str) -> dict:
        """Accept a previewed atlas draft: commits the workspace's changes under Atlas/ and fast-forwards the atlas
        branch, so the page at the atlas URL (and in Claude Code's checkout of the branch) is the new one. Only
        Atlas/ is taken: other files in the workspace (notes, reports) stay there, uncommitted, and are listed. The
        workspace must have been made with base="atlas". Edit with file_edit or file_write; neither needs a
        commission."""
        return await asyncio.to_thread(accept, me(), workspace, message)

    return {"atlas_info": (lambda **k: info(), False),
            "atlas_accept": (lambda **k: asyncio.to_thread(accept, me(), k.get("workspace"), k.get("message")), True)}

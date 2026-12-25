"""The Atlas: one page over the mathematics, at https://<lessons host>/atlas/lean/.

The page draws the Lean corpus: every module of the adopted foundation and the research corpus, what each rests on, and
its statements. Two things, kept apart so each can change without the other:

  the page   Atlas/app/index.html on the `atlas` branch of Cascade-Development-Environment (GitHub). That branch
             is the one authoritative source. Claude Code edits it with git; ChatGPT (or any Lab client) edits it
             in a Lab workspace made with base="atlas", previews it at /atlas/preview/<workspace>/, and accepts it
             with atlas_accept, which fast-forwards the branch. The gateway re-reads the branch at most once a
             minute, so an accepted change appears at the bookmark without a deploy.
  the data   the served corpus edition's `views/atlas.json` and facts (edition.py). The page fetches it; nothing in
             the page is data, so a refresh of the data never touches a visual edit.

Readers: anyone (the site is open, Owner 9 Dec 2026). /atlas/ leads there; any other address under /atlas/ answers 410
with the present one.
"""
from __future__ import annotations

import asyncio, html, json, os, re, subprocess, time
from pathlib import Path

from starlette.requests import Request
from starlette.responses import HTMLResponse, JSONResponse, Response
from starlette.routing import Route

from . import core as C, edition as ED, facts as F, lessons as LS

BRANCH = "atlas"
PAGE = C.ATLAS_PAGE
README = "Atlas/README.md"
SOURCE_URL = os.environ.get("CASCADE_ATLAS_SOURCE_URL", C.REPO_URL)
SOURCE_GIT = C.STATE / "atlas" / "source.git"
REFETCH = 60                                    # seconds between looks at the branch
HEX = re.compile(r"[0-9a-f]{7,40}")
_src = {"at": 0.0, "commit": None, "lock": None}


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
            "view_source": f"{repo}/blob/{BRANCH}/{PAGE}",
            "edit": ("Claude Code: git checkout atlas, edit Atlas/app/index.html, push to atlas (the served page "
                     "follows within a minute). Any Lab client (ChatGPT included): workspace_create(\"atlas-<name>\", "
                     "base=\"atlas\"), file_read/file_write Atlas/app/index.html in the `ws` it returns, open the preview "
                     "link of atlas-<name>, then atlas_accept(ws)."),
            "preview": public_url("preview/<workspace>/"),
            "data": "The page holds no data: it fetches it from /atlas/lean/data/, so data refreshes never touch "
                    "an edit. Keep it that way: read the config element and fetch."}


def _inject(page: str, config: dict):
    tag = ('<script id="atlas-config" type="application/json">'
           + json.dumps(config).replace("</", "<\\/") + "</script>")
    m = re.search(r"<head[^>]*>", page, re.I)
    return page[:m.end()] + tag + page[m.end():] if m else tag + page


# ------------------------------------------------------------------------------------------- access

def _ours(r: Request):
    return None if LS._ours(r) else Response(status_code=404)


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


def _data_response(commit, payload, extra=None):
    h = {"Cache-Control": "private, max-age=31536000, immutable" if not extra else "no-store",
         "X-Atlas-Commit": commit or ""}
    h.update(extra or {})
    return Response(payload, media_type="application/json", headers=h)


async def api_source(r: Request):
    commit = await asyncio.to_thread(_fetch_source)
    return JSONResponse(source_info(commit), headers={"Cache-Control": "no-store"})


# ------------------------------------------------------------------------------------------- pages

LEAN = "/atlas/lean/"


def _page(page, config, source_commit):
    config = dict(config, base=LEAN, corpus=True, url=public_url("lean/"), source=source_info(source_commit))
    return HTMLResponse(_inject(page, config), headers={"Cache-Control": "no-store",
                                                         "Content-Security-Policy": "frame-ancestors 'none'"})


async def page_latest(r: Request):
    return Response(status_code=302, headers={"Location": LEAN, "Cache-Control": "no-store"})


async def gone(r: Request):
    """Any address under /atlas/ that is not one of the present map's."""
    denied = _ours(r)
    if denied is not None:
        return denied
    url = public_url("lean/")
    return HTMLResponse(f'<!doctype html><html lang="en"><meta charset="utf-8"><title>Atlas</title><p>There is nothing at this '
                        f'address; the Atlas is at <a href="{html.escape(url)}">{html.escape(url)}</a>.</p></html>', 410,
                        headers={"Cache-Control": "no-store"})


async def page_preview(r: Request):
    ws = r.path_params["ws"]
    m = await asyncio.to_thread(C.get_ws, ws)
    if m.get("base") != BRANCH:
        raise C.GatewayError(f"{ws} was not made from the atlas branch (workspace_create base=\"atlas\")")
    page = await asyncio.to_thread(C.read_file, ws, PAGE)
    return _page(page, {"mode": "preview", "workspace": ws, "edition": None,
                        "accept": f"atlas_accept(workspace=\"{ws}" + ("" if m.get("commission") else ":<key>") + "\")"}, None)


# ------------------------------------------------------------------------------------------- the Lean corpus


def _corpus_editions():
    """The corpus edition the page shows: the served one. The server keeps others for its own comparisons."""
    try:
        return [_corpus_edition()]
    except C.GatewayError:
        return []


class Gone(C.NotFound):
    status = 410


def _corpus_edition(at=None):
    d, doc = ED.served()
    if at is None:
        if d is None or not (d / "views/atlas.json").is_file():
            raise C.GatewayError("the served corpus edition has no map: " + (ED.stamp().get("why") or "it predates one"))
        return {"commit": doc["revision"], "commit_time": doc.get("built_at"), "dir": d, "build": doc.get("foundation_build")}
    hits = [e for e in _corpus_editions() if HEX.fullmatch(at) and e["commit"].startswith(at)]
    if len(hits) != 1:
        raise Gone(f"This address showed an earlier map. The corpus as it stands: {public_url('lean/')}")
    return hits[0]


def _corpus_data(at=None):
    e = _corpus_edition(at)
    doc = json.loads((e["dir"] / "views/atlas.json").read_text(encoding="utf-8"))
    return e["commit"], {**doc, "commit": e["commit"], "commit_time": e["commit_time"],
                         "release": str(e["build"] or "").split("+")[0], "foundation_build": e["build"]}


def _module(at, name):
    """A module as the reader pane shows it: its statements as Lean prints them, in the order they are written."""
    e = _corpus_edition(at)
    f, why = F.load()
    if f is None or ED.key() != e["dir"].name:
        raise C.NotFound("statements are read from the served edition; this earlier one keeps only its map" if f else
                         f"the corpus facts are not served: {why}")
    rows = sorted((r for r in f.rows.values() if r["module"] == name), key=lambda r: (r["line"] or 0, r["name"]))
    if not rows:
        raise C.NotFound(f"no module {name[:200]!r} in this edition")
    out = []
    for r in rows:
        if r.get("private"):
            continue
        if r["kind"] == "wanted":
            what = f"open statement ({f.wanted[r['name']]['state']})"
        elif r["kind"] == "theorem":
            what = "theorem" + ("" if r["established"] == "proved" else f" ({r['established']})")
        else:
            what = r["kind"]
        text = (r.get("sig") or r["name"]) + (" :=\n  " + r["value"].replace("\n", "\n  ") if r.get("value") else "")
        text += "".join("\n  | " + p.replace("\n", "\n    ") for p in r.get("parts") or ())
        out.append(f"**{r['name']}** · {what}\n\n" + (r["doc"].strip() + "\n\n" if r.get("doc") else "") + f"```lean\n{text}\n```\n")
    tier = rows[0]["tier"]
    return {"commit": e["commit"], "id": name, "title": name, "body": "\n".join(out) or "Only private declarations.",
            "frontmatter": {"kind": tier, "file": rows[0]["file"]}, "version_flag": None,
            "lean": [r["name"] for r in rows if not r.get("private")][:60], "retired": False, "heads": []}


async def lean_page(r: Request):
    commit, page = await source()
    at = r.path_params.get("commit")
    if at is not None:
        await asyncio.to_thread(_corpus_edition, at.lower())
    return _page(page, {"mode": "edition" if at else "latest", "edition": at and at.lower()}, commit)


async def lean_data(r: Request):
    at = r.path_params.get("commit")
    commit, doc = await asyncio.to_thread(_corpus_data, at and at.lower())
    raw = json.dumps(doc, ensure_ascii=False, separators=(",", ":")).encode()
    extra = {"X-Atlas-Head": commit} if at is None else {"X-Atlas-Resolved": commit}
    return _data_response(commit, raw, extra)


async def lean_citations(r: Request):
    """Which declarations each module holds, in the page's citation form (1: adopted, 2: research)."""
    e = await asyncio.to_thread(_corpus_edition, r.path_params["commit"].lower())
    cards = {}
    f, _ = F.load()
    for x in f.rows.values() if f and ED.key() == e["dir"].name else ():
        if not x.get("private"):
            cards.setdefault(x["module"], {})[x["name"]] = 1 if x["tier"] == "foundation" else 2
    return _data_response(e["commit"], json.dumps({"schema": "cascade.atlas-citations/1", "commit": e["commit"], "cards": cards},
                                                  ensure_ascii=False, separators=(",", ":")).encode(), {"X-Atlas-Resolved": e["commit"]})


async def lean_card(r: Request):
    q = r.query_params
    at = (q.get("at") or "").lower() or None
    return JSONResponse(await asyncio.to_thread(_module, at, q.get("id") or ""), headers={"Cache-Control": "private, max-age=300"})


async def lean_editions(r: Request):
    eds = await asyncio.to_thread(_corpus_editions)
    return JSONResponse({"editions": [{"commit": e["commit"], "commit_time": e["commit_time"]} for e in eds],
                         "head": _corpus_edition()["commit"]}, headers={"Cache-Control": "no-store"})


async def lean_changes(r: Request):
    return JSONResponse({"events": [], "cards": {}, "history_limits": [{"where": "This map", "reading": (
        "a module's history is the repository's: its commits, and the comparison between two editions")}]},
        headers={"Cache-Control": "no-store"})


async def to_slash(r: Request):
    return Response(status_code=308, headers={"Location": r.url.path + "/"})


ROUTES = [Route("/atlas", to_slash), Route("/atlas/", gated(page_latest)),
          Route("/atlas/lean", to_slash), Route("/atlas/lean/", gated(lean_page)),
          Route("/atlas/lean/e/{commit}", to_slash), Route("/atlas/lean/e/{commit}/", gated(lean_page)),
          Route("/atlas/lean/data/latest", gated(lean_data)), Route("/atlas/lean/data/{commit}.json", gated(lean_data)),
          Route("/atlas/lean/data/{commit}/citations.json", gated(lean_citations)),
          Route("/atlas/lean/api/card", gated(lean_card)), Route("/atlas/lean/api/editions", gated(lean_editions)),
          Route("/atlas/lean/api/changes", gated(lean_changes)), Route("/atlas/lean/api/source", gated(api_source)),
          Route("/atlas/preview/{ws}", to_slash), Route("/atlas/preview/{ws}/", gated(page_preview)),
          Route("/atlas/{rest:path}", gone)]
PUBLIC_PREFIX = "/atlas/"         # and "/atlas" itself (app.Auth)


# ------------------------------------------------------------------------------------------- accepting a draft

def accept(principal: C.Principal, ws: str):
    """Commit the workspace's change to the page and fast-forward the atlas branch to it."""
    C.require(principal, "lean")
    m = C.get_ws(ws)
    if m.get("base") != BRANCH:
        raise C.GatewayError(f"{ws} was not made from the atlas branch; make one with workspace_create(base=\"atlas\")")
    C.git(ws, "fetch", "-q", "origin", f"+refs/heads/{BRANCH}:refs/remotes/origin/{BRANCH}")
    C.git(ws, "reset", "-q")
    C.git(ws, "add", "--", PAGE)
    if C.git(ws, "diff", "--cached", "--name-only").strip():
        author = f"{principal.name} via Cascade Lab <cascade-lab@users.noreply.github.com>"
        C.git(ws, "-c", f"user.name={principal.name} (Cascade Lab {ws})", "-c",
              "user.email=cascade-lab@users.noreply.github.com", "commit", "-q", f"--author={author}", "-m",
              C.change_message(ws) + f"\n\nCascade-Lab-Workspace: {ws}\nCascade-Atlas-Accepted-By: {principal.name}")
    tip = f"refs/remotes/origin/{BRANCH}"
    if C.git(ws, "rev-parse", "HEAD").strip() == C.git(ws, "rev-parse", tip).strip():
        return {"accepted": False, "note": "nothing to accept: the draft is the page as it is"}
    rebased = False
    if not C.git(ws, "merge-base", "HEAD", tip, check=False).strip():
        raise C.GatewayError("this draft and the atlas branch have no history in common; start a fresh draft "
                             "(workspace_create base=\"atlas\") and redo the edit there")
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
    if any(x != PAGE for x in touched):
        raise C.GatewayError(f"the draft's history touches more than {PAGE}: " + ", ".join(touched[:20]))
    page = C.git(ws, "show", f"HEAD:{PAGE}", check=False)
    if "<html" not in page.lower() or len(page) > C.MAX_FILE:
        raise C.GatewayError(f"{PAGE} is missing or is not an HTML page; nothing accepted")
    res = C.push_branch(ws, BRANCH)
    if not res.get("pushed"):
        raise C.GatewayError(f"the atlas branch was not updated: {res.get('why') or res.get('detail')}")
    head = C.git(ws, "rev-parse", "HEAD").strip()
    _src["at"] = 0.0                       # the bookmark shows it on the next request
    return {"accepted": True, "commit": head, "files": touched, "replayed_onto_newer_branch": rebased,
            "url": public_url("lean/"),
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
    return {"url": public_url("lean/"), "edition_permalink": public_url("lean/e/<corpus revision>/#card=<module>"),
            "what": "the Lean corpus on one map: every module, what it rests on, and its statements",
            "preview": public_url("preview/<workspace>/"), "source": source_info(commit),
            "access": "open: anyone can read it"}


def register(mcp, me, RO):
    @mcp.tool(annotations=RO)
    async def atlas_info() -> dict:
        """The Atlas: the Lean corpus on one map, open to anyone: its URL, where its page source lives, and how to edit
        and preview it. To change how it looks: workspace_create("atlas-<name>", base="atlas"), edit Atlas/app/index.html
        with file_read/file_write in the `ws` it returns, open the preview link (preview/atlas-<name>/), then atlas_accept(ws). Link to a module with
        …/atlas/lean/#card=<module>."""
        return await info()

    @mcp.tool()
    async def atlas_accept(workspace: str) -> dict:
        """Accept a previewed atlas draft: commits the workspace's change to Atlas/app/index.html and fast-forwards the
        atlas branch, so the page at the atlas URL (and in Claude Code's checkout of the branch) is the new one. The
        page is the one file such a workspace holds and takes. The workspace must have been made with base="atlas".
        Edit with file_edit or file_write; neither needs a commission."""
        return await asyncio.to_thread(accept, me(), workspace)

    return {"atlas_info": (lambda **k: info(), False),
            "atlas_accept": (lambda **k: asyncio.to_thread(accept, me(), k.get("workspace")), True)}

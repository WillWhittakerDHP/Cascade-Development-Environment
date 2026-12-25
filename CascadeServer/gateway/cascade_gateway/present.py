"""What a call may read: the adopted foundation, the current corpus, and the work of the open commission it belongs to.

`gate` runs before every tool on both transports (app.py) and looks at the arguments, not the tool, so a tool added
later is held to the same rule. An investigator's call reaches

    workspaces    of the commission it names; and one made without a commission, by the name with its key that
                  workspace_create gave its maker (`<workspace>:<key>`), which the tools then see without the key
    draws         of the commission it names; of another open one, that and how a draw was made (the bank decides)
    revisions     the current one; and one its commission is bound to: a commit of main in its `revisions`, given when it
                  was opened or amended, or that it was opened on, of which the corpus is read; or a commit of its own
                  branches, of which the corpus and what those branches changed are read. Whatever is named, that commit,
                  or the commit of main the branch stands on, is one whose own tree says it is served (core.served)
    foundations   the adopted release and its ordinary build

For a commission's workspaces, draws and revisions the call also gives a `participant_id` issued in that commission,
which is open. When it is stopped its lead reads no more of it, and the specialists who were at work have a day to
finish; when it is closed nobody does. How a draw was made stays readable to another line, whatever became of its commission. A connection with `ops` or `release` also reads every registered release and stopped work, and
may rerun a declaration at the commit its receipt names (inspect_experimental: Lean's answer, not the old files).

This is not authentication. The commission and participant a call names are its own statement: every session of one
connection shares that connection's permissions, and `lead` is an id in every commission. A commission's unfinished Lean
is read by whoever next leads it, its comments included: they cannot be told from the work.
"""
from __future__ import annotations

import asyncio
import json
import re

from . import core as C

HEX = re.compile(r"[0-9a-f]{40}")
SHORT = re.compile(r"[0-9a-f]{7,40}")
# (tool -> parameters) whose value is a place in Git rather than a Library or bank `source`
OTHER_SOURCES = re.compile(r"^library_")
ENGINEERING_ONLY = {"compare_versions": "it compares releases of the foundation"}
# Reads and makes what belongs to the commission named, with nothing else in the call to show it.
OF_A_COMMISSION = {"workspace_create", "ws_create", "workspace_list", "ws_list", "lab_usage", "retrieve_draw",
                   "inspect_sampling_provenance", "provenance"}


class NotHere(C.Forbidden):
    pass


def published_heads(cid):
    """The commits the commission's own workspaces published."""
    out = set()
    for f in (C.STATE / "published").glob("*.json") if (C.STATE / "published").is_dir() else ():
        try:
            if json.loads(f.read_text()).get("commission") == cid:
                out.add(f.stem)
        except (OSError, ValueError):
            continue
    return out


async def own_revision(principal, cid, commit, participant):
    """Whether a commit is one this commission is bound to: a served commit of main that it was given to read or was opened
    on, or a commit its own branches add to one. Refuses a call that may not read the commission's work."""
    from . import inspect as I, research as R, trials as TR
    if not cid or not SHORT.fullmatch(commit):
        return False
    mine = await R.member(principal, cid, participant)
    main = await asyncio.to_thread(C.on_main)
    bound = [*(mine.get("revisions") or ()), TR.store_of(R._registry().get(cid)) or "-"]
    if any(x.startswith(commit) for x in bound) and len(hits := [x for x in main if x.startswith(commit)]) == 1:
        return await asyncio.to_thread(C.served, hits[0])
    heads = published_heads(cid)
    return await asyncio.to_thread(lambda: any(I.on_branch(commit, h, main) for h in heads))


def _workspace(ws, key, cid, principal, retiring=False):
    """Refuse a workspace of another commission, and one of none without its key; True for one of the commission named."""
    try:
        m = json.loads(C.ws_meta_path(ws).read_text()) if C.WS_RE.fullmatch(ws) else None
    except (OSError, ValueError):
        m = None
    if m is None or m.get("system"):
        return False                                    # not there: the tool says so
    if ws in C.TEST_SLOTS and principal.name == "e2e-test":
        return False
    if not m.get("commission"):
        if not C.key_fits(m, key):
            raise NotHere(f"{ws} belongs to no commission: only the name workspace_create gave with it, {ws}:<key>, opens it")
    elif m["commission"] != cid:
        raise NotHere(f"{ws} is not a workspace of " + (cid or "a call that names no commission") +
                      (": pass the commission it belongs to" if not cid else "; workspace_list(commission=…) shows yours"))
    if m.get("unreadable") and not retiring:
        raise NotHere(f"{ws}: {C.UNREADABLE}")
    return bool(m.get("commission"))


async def _source(value, cid, principal, participant):
    """Refuse a source that is not the adopted foundation's or the commission's own; True for the commission's."""
    from . import inspect as I
    if not value or value == I._source_for():
        return False
    if value.startswith("exp:"):
        if await own_revision(principal, cid, value[4:], participant):
            return True
        raise NotHere("this reads the adopted foundation, or a revision your own commission is bound to; the current corpus is "
                      "read with development, inspect_definition and search_theorems")
    if value.startswith("archive:") or value in I.sources_registry()[0]:
        raise NotHere(f"the adopted foundation is {I._source_for()}; leave `source` out")
    return False


async def gate(name, args, principal):
    """Refuse a call that would read outside what the module's docstring says. Sets core.ENGINEERING for this call, and
    takes the key off the name of a workspace in `args`."""
    wide = C.engineering(principal)
    C.ENGINEERING.set(wide)
    a = args if isinstance(args, dict) else {}
    if principal is None:
        return
    s = {k: v for k, v in a.items() if isinstance(v, str) and v}
    source = None if OTHER_SOURCES.match(name) else s.get("source")
    if wide:
        if source and source.startswith(("exp:", "archive:")) and name in ("source_read", "source_list"):
            raise NotHere("a commit's result is rerun with inspect_experimental; its old files are not served")
        return
    if name in ENGINEERING_ONLY:
        raise NotHere(f"{name} needs the ops or release permission: {ENGINEERING_ONLY[name]}")
    from . import named as NP, research as R
    cid = s.get("commission")
    cid = R.canonical(cid) if cid and R.is_commission_number(cid) else None
    own = bool(cid) and name in OF_A_COMMISSION
    if s.get("workspace") and name not in ("workspace_create", "ws_create", "release_workspace_create"):
        ws, _, key = s["workspace"].partition(":")
        own |= _workspace(ws, key, cid, principal, name in ("workspace_retire", "ws_retire"))
        a["workspace"] = ws
    population, key = s.get("population"), None
    if population and population.startswith("workspace:") and population.count(":") == 2:
        population, key = population.rsplit(":", 1)
        a["population"] = population
    kind, what = NP.parse(population)
    if kind == "workspace":
        own |= _workspace(what, key, cid, principal)
    elif kind == "revision":
        if not await own_revision(principal, cid, what, s.get("participant_id")):
            raise NotHere("population: the current corpus, the adopted build, or a workspace or revision of your own commission")
        own = True
    if not name.startswith(("library_", "bank_", "release_", "ops_")):
        own |= await _source(source, cid, principal, s.get("participant_id"))
        if s.get("release") and s["release"] != (active := C.versions()["cascade"]["active_release"]):
            raise NotHere(f"the adopted release is {active}; leave `release` out")
        if s.get("build") and s["build"] not in (C.ordinary_build_name(), C.foundation_identity(C.ordinary_build_name()).get("build_id")):
            raise NotHere(f"the ordinary build is {C.ordinary_build_name()}; leave `build` out")
    base = (s.get("base") or "").removeprefix("exp:")
    if name in ("workspace_create", "ws_create") and HEX.fullmatch(base) and not await own_revision(principal, cid, base, s.get("participant_id")):
        raise NotHere("base: main, a commit of main your commission was given to read (`revisions`), or one its own workspaces published")
    if own:
        await R.member(principal, cid, s.get("participant_id"))

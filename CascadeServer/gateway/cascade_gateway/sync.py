"""Bringing a workspace up to the corpus head, when its investigator asks (#455).

A workspace stays on the revision it started from. `workspace_sync(main="plan")` says what coming up to the served
corpus would do to its own files, and changes nothing; `main="<plan id>"` does that plan. The mathematics is the
served corpus's own CascadeMemory/consolidation/sync.py, run in the workspace's sandbox (cascade-job, profile `sync`) on
the readings the refresh keeps. Here are the Git half and the promise that goes with it: whatever fails, the workspace is put back at the commit it was on.
"""
from __future__ import annotations

import asyncio
import hashlib
import json
import re

from . import core as C, edition as ED, questions as Q

TOOLS = "CascadeMemory/consolidation/"
SEEN = "/lab/corpus/readings/"                 # the same directory, as a job sees it
PLANS = C.STATE / "sync"
_BUSY: dict = {}


def _readings():
    return ED.home() / "readings"


def _json(path):
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}


def lean_digest(ws, rev):
    """What the Lean of a revision is (sbin/cascade-corpus-refresh `keys` computes the same)."""
    rows = []
    for line in C.git(ws, "ls-tree", "-r", rev, "--", "CascadeMemory").splitlines():
        meta, path = line.split("\t", 1)
        if path.endswith(".lean") and not path.startswith(TOOLS):
            rows.append((path, meta.split()[2]))
    return hashlib.sha256("\n".join(f"{b} {p}" for p, b in sorted(rows)).encode()).hexdigest()[:12]


def _where(ws):
    """The workspace's pin and the served corpus, with the reading of each."""
    m = C.get_ws(ws)
    if (m.get("kind") or "research") != "research":
        raise C.GatewayError(f"{ws} is a {m['kind']} workspace; only a research workspace is brought up to the corpus")
    d, doc = ED.served()
    target = doc.get("revision") if d else None
    if not target or not (_readings() / target / "READING.json").is_file():
        raise C.GatewayError("the served corpus has no reading to compare with yet; lab_status shows its refresh")
    # The served corpus's own tree, one commit of it. The mirror belongs to root, and git passes no `-c` of ours to the
    # process that reads it: that one is told itself.
    if target not in C.on_main():
        raise C.GatewayError("the served corpus is not on the server's copy of main yet; try again after its next refresh")
    if C.git(ws, "cat-file", "-t", target, check=False).strip() != "commit":
        C.git(ws, "-c", "protocol.file.allow=always", "fetch", "-q", "--no-tags", "--depth=1",
              f"--upload-pack=git -c safe.directory='{C.MIRROR}' -c uploadpack.allowAnySHA1InWant=true upload-pack",
              C.MIRROR.as_uri(), f"+{target}:refs/cascade/corpus")
    head = C.git(ws, "rev-parse", "HEAD").strip()
    pin = C.main_base(ws, head)
    if not pin:
        raise C.GatewayError("this workspace and the served corpus have no commit in common within its history")
    kept = sorted((_json(p) for p in _readings().glob("*/READING.json")), key=lambda r: str(r.get("at")))
    lean = lean_digest(ws, pin)
    at = next((r["revision"] for r in kept if r.get("revision") == pin), None) or \
        next((r["revision"] for r in kept if r.get("lean") == lean), None)
    if at is None:
        raise C.GatewayError(f"no reading is kept of the corpus this workspace started from ({pin[:12]}); open a new workspace and bring "
                             "your files over")
    return {"head": head, "pin": pin, "pin_reading": at, "target": target}


def _changed(ws, pin):
    """The corpus's Lean files the workspace has written or removed since its pin, uncommitted ones included."""
    def lean(names):
        return [n for n in names if n.startswith("CascadeMemory/") and n.endswith(".lean") and not n.startswith(TOOLS)]
    parts = C.git(ws, "diff", "--name-status", "--no-renames", "-z", pin, "--", "CascadeMemory").split("\0")
    pairs = list(zip(parts[0::2], parts[1::2]))
    new = C.git(ws, "ls-files", "--others", "--exclude-standard", "-z", "--", "CascadeMemory").split("\0")
    files = sorted({*lean(n for s, n in pairs if s != "D"), *lean(new)})
    if len(files) > 300:
        raise C.GatewayError(f"{len(files)} files changed since the pin: too many to compare in one job")
    return files, lean(n for s, n in pairs if s == "D")


async def _job(ws, *args):
    seen = tuple(dict.fromkeys(a.removeprefix(SEEN) for a in args if a.startswith(SEEN)))
    rec, out, err = await C.run_job(ws, "sync", list(args), timeout=3600, readings=seen)
    line = next((x for x in reversed(out.splitlines()) if x.startswith("SYNC-RESULT ")), None)
    if line is None:
        raise C.GatewayError(f"the comparison did not finish (job {rec['job']}, exit {rec['exit']}): " + (out + err)[-1200:])
    return rec, json.loads(line.removeprefix("SYNC-RESULT "))


async def examine(ws, what, b):
    w = await asyncio.to_thread(_where, ws)
    files, gone = await asyncio.to_thread(_changed, ws, w["pin"])
    lists = ["--files", *files, *(["--deleted", *gone] if gone else [])]
    if what == "assess":
        if not files and not gone:
            return {"changed": 0, "note": "the workspace has changed no Lean of the corpus"}
        rec, doc = await _job(ws, "assess", "--pin", SEEN + w["pin_reading"], *lists)
        if "stopped" in doc:
            raise C.GatewayError(doc["stopped"])
        asked = await asyncio.to_thread(Q.raise_, doc, "workspace", (b or {}).get("commission"))
        return {"job": rec["job"], "since": w["pin"], "files": files, "deleted": gone, "questions_kept": asked,
                **{k: doc.get(k) for k in ("verdict", "refused", "shown", "questions", "classes", "additions", "coverage")},
                "note": "What main's check would say of these files alone. Nothing was changed or integrated."}
    if w["pin"] == w["target"] or w["pin_reading"] == w["target"]:
        return {"up_to_date": True, "revision": w["pin"], "note": "the workspace starts from the corpus that is served"}
    rec, p = await _job(ws, "plan", "--pin", SEEN + w["pin_reading"], "--target", SEEN + w["target"], *lists)
    if "stopped" in p:
        raise C.GatewayError(p["stopped"])
    merged = (await asyncio.to_thread(C.git, ws, "merge-tree", "--write-tree", "--name-only", "--no-messages",
                                      f"--merge-base={w['pin']}", w["head"], w["target"], check=False))
    clash = [x for x in merged.splitlines()[1:] if x.strip()]
    stops = [k for k, v in (("text_conflicts", clash), ("conflicting_edits", p["conflicting_edits"]), ("name_conflicts", p["name_conflicts"])) if v]
    PLANS.mkdir(exist_ok=True)
    C.atomic_json(PLANS / f"{ws}.json", {**w, "id": p["id"], "stops": stops, "made_at": C.now()})
    await asyncio.to_thread(Q.raise_, {"key": p["id"], "execution": {"status": "completed"}, "classes": p["main_since_the_pin"]["classes"],
                                       "coverage": {"unresolved": p["main_since_the_pin"]["unresolved"]},
                                       "inputs": {"a": {"revision": w["pin"]}, "b": {"revision": w["target"]}}}, "synchronization",
                            (b or {}).get("commission"))
    return {"plan": p["id"], "job": rec["job"], "from": w["pin"], "to": w["target"], "your_files": files,
            "rewrites": p["rewrites"], "sites": len(p["edits"]), "imports": p["imports"], "cannot_rewrite": p["cannot_rewrite"][:60],
            "cannot_rewrite_count": len(p["cannot_rewrite"]), "conflicting_edits": p["conflicting_edits"], "name_conflicts": p["name_conflicts"],
            "text_conflicts": clash, "did_not_compile": p["did_not_compile"], "main_since_the_pin": p["main_since_the_pin"],
            "next": (f"Settle {', '.join(stops)} in your files first, publish, and ask for the plan again." if stops else
                     f'workspace_sync(main="{p["id"]}") does this: merges the corpus in, rewrites these sites, elaborates your files and '
                     "checks that each declaration of yours still says what it said. What it cannot rewrite is left as it is, for you.")
            + " Nothing has been changed, and nothing requires you to."}


async def apply(principal, ws, plan, b):
    p = _json(PLANS / f"{ws}.json")
    if p.get("id") != plan:
        raise C.GatewayError(f"{plan!r} is not this workspace's last plan; main=\"plan\" makes one")
    await asyncio.to_thread(C.may_publish, C.get_ws(ws), b)
    if _BUSY.get(ws):
        raise C.GatewayError("this plan is being applied already")
    _BUSY[ws] = True
    try:
        if p["stops"]:
            raise C.GatewayError(f"the plan has {', '.join(p['stops'])}: settle them in your files and make it again")
        if (await asyncio.to_thread(C.git, ws, "status", "--porcelain")).strip():
            raise C.GatewayError("the workspace has uncommitted changes; publish them first")
        head = (await asyncio.to_thread(C.git, ws, "rev-parse", "HEAD")).strip()
        now = await asyncio.to_thread(_where, ws)
        if head != p["head"] or now["target"] != p["target"]:
            raise C.GatewayError("the workspace or the served corpus has moved since the plan; make it again")
        who = ("-c", f"user.name={principal.name} (Cascade Lab {ws})", "-c", "user.email=cascade-lab@users.noreply.github.com")
        try:
            await asyncio.to_thread(_merge, ws, who, head, now["pin"], p["target"],
                                    f"Bring {ws} up to the corpus at {p['target'][:12]}\n\nCascade-Lab-Sync-Plan: {plan}")
            rec, done = await _job(ws, "apply", "--plan", plan, "--pin", SEEN + p["pin_reading"], "--target", SEEN + p["target"])
            if "stopped" in done:
                raise C.GatewayError(done["stopped"])
            await asyncio.to_thread(C.git, ws, "add", "-u")
            if (await asyncio.to_thread(C.git, ws, "diff", "--cached", "--name-only")).strip():
                await asyncio.to_thread(C.git, ws, *who, "commit", "-q", "--amend", "--no-edit")
        except BaseException as e:
            await asyncio.shield(asyncio.to_thread(_put_back, ws, head))
            if isinstance(e, C.GatewayError):
                raise C.GatewayError(f"not applied, and the workspace is back at {head[:12]}: {e}") from e
            raise
        (PLANS / f"{ws}.json").unlink(missing_ok=True)
        await asyncio.to_thread(C.git, ws, "update-ref", "refs/remotes/origin/main", p["target"])
        await asyncio.to_thread(_trim, ws)
        return {**done, "job": rec["job"], "was": head, "commit": (await asyncio.to_thread(C.git, ws, "rev-parse", "HEAD")).strip(),
                "next": "The merge is in the workspace alone; workspace_publish sends it."}
    finally:
        _BUSY.pop(ws, None)


def _merge(ws, who, head, pin, target, message):
    """The merge commit of the workspace and the served corpus, from their common start `pin`: the store holds each as
    one tree, so git is told the start. The plan found no conflict; one here refuses."""
    tree = C.git(ws, "merge-tree", "--write-tree", "--no-messages", f"--merge-base={pin}", head, target).split()[0]
    made = C.git(ws, *who, "commit-tree", tree, "-p", head, "-p", target, "-F", "-", input=message + "\n").strip()
    C.git(ws, "reset", "-q", "--hard", made)


def _trim(ws):
    """The merge is made and checked; a store that cannot be cut now is cut at the next chance, and is no failure of it."""
    try:
        C.trim(ws)
    except Exception as e:  # noqa: BLE001
        print(f"{ws}: its store is not cut after a merge ({type(e).__name__})", flush=True)
        try:
            C._mark(ws, cut_owed=True)
        except Exception as again:  # noqa: BLE001 — a full disk, say: the next merge or the next start cuts it
            print(f"{ws}: nor is that recorded ({type(again).__name__})", flush=True)


def _put_back(ws, head):
    C.git(ws, "reset", "-q", "--hard", head)

"""The corpus's migration tools as one Lab tool.

Merging what is equal, renaming and moving are done by CascadeMemory/consolidation (consolidate.py and relocate.py), in
the workspace's sandbox and nowhere else. This module chooses the command, binds it to a commission and a participant,
and returns what the tool said. A call plans; only apply=True changes files, and only the workspace's.
"""
from __future__ import annotations

import re

from . import core as C, sync as SY

HOME = "CascadeMemory/consolidation/"
ACTIONS = ("consolidate", "rename", "move", "prepare", "status", "assess")
NAME = re.compile(r"[^\s\"\\]{1,300}")
SHOWN = 14000
ACTIONABLE = 10                 # how a plan that would change something exits (consolidate.py EXIT)


def command(action, targets, names, namespaces, modules, apply, b, label, ws=None, head=None):
    """The script and its arguments."""
    who = ["--commission", b.get("commission") or "none", "--participant", b.get("participant_id") or "none"]
    pairs = [("--decl", names), ("--namespace", namespaces), ("--module", modules)]
    if action == "status":
        return "consolidate.py", ["status", *(["--label", label] if label else [])]
    if action == "prepare":
        return "relocate.py", ["dump", "-j", "3"]
    if action == "consolidate":
        if not targets or any(p for _, p in pairs):
            raise C.GatewayError("consolidate takes targets: files, modules or declarations")
        if not apply:
            return "consolidate.py", ["plan", *targets, "-j", "3"]
        if not label:
            raise C.GatewayError("give the run a label: it names its checkpoint and lets an interrupted run be continued")
        return "consolidate.py", ["apply", *targets, "-j", "3", "--label", label, "--workspace", ws, "--source-revision", head, *who]
    given = [x for flag, p in pairs for old, new in (p or {}).items() for x in (flag, old, new)]
    if targets or not given or action == "rename" and modules or action == "move" and (names or namespaces):
        raise C.GatewayError("rename takes names or namespaces, and move takes modules, each as {old: new}")
    return "relocate.py", ["apply" if apply else "plan", *given, "--kind", action, "-j", "3", *who] if apply else ["plan", *given]


async def run(ws, action, targets=None, names=None, namespaces=None, modules=None, apply=False, label=None, b=None):
    if action not in ACTIONS:
        raise C.GatewayError("action: " + ", ".join(ACTIONS))
    for x in [*(targets or []), *(y for p in (names, namespaces, modules) for kv in (p or {}).items() for y in kv), *([label] if label else [])]:
        if not isinstance(x, str) or not NAME.fullmatch(x) or x.startswith("-"):
            raise C.GatewayError(f"not a name or a path: {x!r}"[:200])
    m = C.get_ws(ws)
    if (m.get("kind") or "research") != "research":
        raise C.GatewayError(f"{ws} is a {m['kind']} workspace; the corpus is changed in research workspaces")
    if action == "assess":
        if targets:
            raise C.GatewayError("assess checks workspace edits. Before editing, use trace_dependencies(direction='used_by') for each target.")
        result = await SY.examine(ws, "assess", b)
        if result.get("changed") != 0:
            result["note"] = ("Compared edited modules with the pinned corpus. Integration separately checks "
                              "downstream builds and external citations. For intentional removal without a successor, "
                              "preserve independent results; where something outside the corpus cites the name, the "
                              "integrating commit's message says so on a line of its own: Removed: NAME")
        return result
    head = C.git(ws, "rev-parse", "HEAD").strip() if apply else None
    script, args = command(action, targets, names, namespaces, modules, apply, b or {}, label, ws, head)
    if not (C.WS_ROOT / ws / "repo" / HOME / script).is_file():
        raise C.GatewayError(f"this workspace's revision has no {script}: open one on the present corpus")
    if apply:
        C.may_publish(m, b)              # whoever may publish the workspace may have it changed, and nobody else
    rec, out, err = await C.run_job(ws, "python", [HOME + script, *args], timeout=3600)
    said = out if len(out) <= SHOWN else out[:SHOWN // 3] + "\n…\n" + out[-2 * SHOWN // 3:]
    doc = {"job": rec, "action": action, "changed_files": bool(apply), "said": said, **({"stderr_tail": err[-1500:]} if err.strip() else {})}
    if script == "relocate.py" and action != "prepare" and rec["exit"] and "relocate.py dump" in out + err:
        doc["next"] = 'migrate(action="prepare") compiles and reads the corpus in this workspace first; most of an hour the first time'
    elif apply and not rec["exit"]:
        doc["next"] = 'migrate(action="assess") says what the check before a merge would say; workspace_publish sends it'
    elif not apply and action in ("consolidate", "rename", "move") and rec["exit"] == ACTIONABLE:
        doc["next"] = "This was a plan. The same call with apply=true does it, in this workspace alone."
    return doc

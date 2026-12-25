"""Lab usage: every tool call recorded where it enters the gateway, and a read-only report over the record.

Every MCP call (MCPServer.call_tool) and every REST call (/api/v1/<op>) appends one line to
state/usage/<UTC date>.jsonl:

  at, via (mcp | rest), tool, connection (the authenticated principal's name), token (its id), workspace,
  commission and participant (as the call supplied them, else null), instrument (for lab: the Lab subcommand),
  args (values of a few safe keys only; never a query, text, content, code or any bank argument), outcome
  (ok | error | cancelled), error (the server's own words, what it quoted of the call left out), secs, class (test | engineering | research)

Recording never fails a call. Lab and Python jobs keep their own record (state/jobs/<date>.jsonl, kept since the
server began): workspace, the first eight arguments that are words, paths or numbers, exit status, duration, and since CE-15 also timeouts and
cancellations. `report` reads both, so instrument use can be counted back to the start of the job log while
attributed call history starts with this recorder.
"""
import ast
import json
import re
import time
from collections import Counter, defaultdict
from datetime import datetime, timedelta, timezone
from pathlib import Path

from . import core as C

USAGE = C.ROOT / "state/usage"
JOBS = C.ROOT / "state/jobs"
SAFE_KEYS = {"workspace", "commission", "participant_id", "name", "id", "path", "source",
             "release", "build", "section", "seed", "a", "b", "focus", "since", "until", "at", "store", "script",
             "direction", "match", "decl", "kind", "grade", "state", "depth", "mode", "view", "files", "module_or_path",
             "check_id", "poll", "connected", "population"}
NO_VALUES = ("bank_", "retrieve_draw", "inspect_sampling", "provenance", "library_read", "lesson_")
ATTRIBUTION = ("commission", "participant_id")


TOKEN = re.compile(r"[^\s\x00-\x1f]{1,200}")
QUOTED = re.compile(r"'[^'\n]*'|\"[^\"\n]*\"|`[^`\n]*`|'.*|\".*", re.S)


def words_only(args, n=8):
    """The arguments of a job that are identifiers, paths or numbers; anything with a space in it is only counted."""
    return [a if isinstance(a, str) and TOKEN.fullmatch(a) else "(text)" for a in (args or [])[:n]]


def _texts(v):
    if isinstance(v, str):
        yield v
    elif isinstance(v, (list, dict)):
        for x in v.values() if isinstance(v, dict) else v:
            yield from _texts(x)


def own_words(error, args=None):
    """An error in the server's words: what it quotes, and what it repeats of the call's own text, is left out."""
    error = error or ""
    for v in _texts(args):
        while " " in v.strip() and (i := error.find(v[:16])) >= 0:
            n = next((n for n, (a, b) in enumerate(zip(error[i:], v)) if a != b), min(len(v), len(error) - i))
            error = error[:i] + "…" + error[i + n:]
    return QUOTED.sub("…", error)[:200] or None


def _short(v, n=120):
    if isinstance(v, str):
        return v[:n] if TOKEN.fullmatch(v) else "(text)"
    if isinstance(v, list):
        return [_short(x, 60) for x in v[:6]]
    if isinstance(v, (int, float, bool)) or v is None:
        return v
    return str(type(v).__name__)


def classify(tool, workspace, commission, connection):
    w = workspace or ""
    if w.startswith("e2e-") or commission == "CE-99" or "e2e" in (connection or ""):
        return "test"
    if w.startswith("eng-") or (commission or "").startswith("CE-") or tool.startswith("ops_"):
        return "engineering"
    return "research"


def keyless(args):
    """The arguments of a call without the key of a workspace made without a commission (`<name>:<key>`): it opens the workspace."""
    parts = {"workspace": 1, "population": 2}
    return {k: ":".join(v.split(":")[:parts[k]]) if k in parts and isinstance(v, str) else v for k, v in args.items()}


def summarize(tool, args):
    args = keyless(args) if isinstance(args, dict) else {}
    out = {k: _short(v) if isinstance(v, str) else None for k, v in (("workspace", args.get("workspace")), ("commission", args.get("commission")),
                                                                     ("participant", args.get("participant_id") or args.get("sealed_by") or None))}
    if tool == "lab" and isinstance(args.get("args"), list):
        words = [a for a in args["args"][:2] if isinstance(a, str) and re.fullmatch(r"[a-z][a-z0-9-]*", a)]
        out["instrument"] = " ".join(words) or None
    elif tool in ("python_script", "python"):
        out["instrument"] = "python_script"
    else:
        out["instrument"] = None
    if tool.startswith(NO_VALUES):
        out["args"] = {"keys": sorted(args)}
    else:
        out["args"] = {k: _short(v) for k, v in sorted(args.items()) if k in SAFE_KEYS}
        if tool == "lab" and isinstance(args.get("args"), list):
            out["args"]["args"] = _short(args["args"])
    return out


def record(via, tool, args, principal, outcome, error, secs):
    """Append one call record. Never raises."""
    try:
        s = summarize(tool, args)
        conn = getattr(principal, "name", None)
        rec = {"at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"), "via": via, "tool": tool,
               "connection": conn, "token": getattr(principal, "token_id", None), **s,
               "outcome": outcome, "error": own_words(error, args), "secs": round(secs, 3),
               "class": classify(tool, s["workspace"], s["commission"], conn)}
        USAGE.mkdir(parents=True, exist_ok=True)
        with open(USAGE / time.strftime("%Y-%m-%d.jsonl", time.gmtime()), "a", encoding="utf-8") as f:
            f.write(json.dumps(rec, sort_keys=True) + "\n")
    except Exception as e:  # noqa: BLE001 — recording must never break a call
        print(f"usage record failed: {type(e).__name__}: {e}", flush=True)


# ------------------------------------------------------------------------------------------------ report

def _read(dirpath, since, until):
    out, first = [], None
    if not dirpath.exists():
        return out, None
    for f in sorted(dirpath.glob("*.jsonl")):
        day = f.stem
        first = first or day
        if day < since[:10] or day > until[:10]:
            continue
        for line in f.read_text(encoding="utf-8", errors="replace").splitlines():
            try:
                r = json.loads(line)
            except ValueError:
                continue
            if since <= (r.get("at") or day) <= until + "Z":
                out.append(r)
    return out, first


def last_calls(hours=24, commission=None, since=None, until=None):
    """When each last made a call that was answered, over the last `hours` or between two times: {commission: at}, or one commission's
    {participant: at}."""
    since = since or time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() - hours * 3600))
    out = {}
    for r in _read(USAGE, since, (until or time.strftime("%Y-%m-%dT%H:%M:%S", time.gmtime())).rstrip("Z"))[0]:
        who = r.get("commission") if commission is None else r.get("commission") == commission and r.get("participant")
        if who and r.get("outcome") == "ok":
            out[who] = max(out.get(who, ""), r.get("at") or "")
    return out


# Structural instruments, the argument that sets each one's mode, and that argument's default. The defaults
# are those of every signature since the recorder began (search_theorems: match="name" since CE-15; compare_unfolded:
# depth=2 since it was added), so a call that supplied none ran with it; the report still labels it as not given.
MODE_ARG = {"search_theorems": ("match", "name"), "compare_unfolded": ("depth", 2)}
STRUCTURAL = ("search_theorems", "compare_unfolded", "trace_dependencies", "find_related_mathlib_results")
ISSUED = re.compile(r"^([a-z][a-z-]{1,30})-(\d+)$")     # participant_issue's ids: <role>-<n>


def role_of(participant):
    """lead, the role of an issued id (critic-2 -> critic), (unrecognized) for any other string, (unattributed) when
    the call supplied none. Never inferred from the connection."""
    if not participant:
        return "(unattributed)"
    if participant == "lead":
        return "lead"
    m = ISSUED.match(participant)
    return m.group(1) if m else "(unrecognized)"


def mode_of(r):
    """The recorded mode of a structural call: 'match=shape', 'depth=3', 'match=(not given; default name)'; None for
    tools without a mode argument."""
    if r.get("tool") not in MODE_ARG:
        return None
    k, default = MODE_ARG[r["tool"]]
    args = r.get("args") if isinstance(r.get("args"), dict) else {}
    return f"{k}={args[k]}" if args.get(k) is not None else f"{k}=(not given; default {default})"


def capability_index(repo=None):
    """(id, command words) for each advertised Lab instrument, read from the deployed registry's syntax (not executed)."""
    p = Path(repo or C.REPO_SNAPSHOT) / "CascadeLab/cascadelab/registry.py"
    if not p.exists():
        return []
    tree = ast.parse(p.read_text(encoding="utf-8"))
    caps = []
    for n in tree.body:
        if isinstance(n, ast.Assign) and any(getattr(t, "id", "") == "CAPABILITIES" for t in n.targets):
            for d in n.value.elts:
                if not isinstance(d, ast.Dict):
                    continue
                e = {}
                for k, v in zip(d.keys, d.values):
                    if isinstance(k, ast.Constant) and k.value in ("id", "entry"):
                        try:
                            e[k.value] = ast.literal_eval(v)
                        except ValueError:
                            pass
                toks = (e.get("entry") or "").split()
                i = toks.index("cascadelab") if "cascadelab" in toks else -1
                words = []
                for tk in toks[i + 1:i + 3]:
                    if not re.fullmatch(r"[a-z][a-z0-9-]*", tk):
                        break
                    words.append(tk)
                if e.get("id"):
                    caps.append((e["id"], words))
    return caps


def _ws_meta(ws):
    for p in (C.ws_meta_path(ws),):
        try:
            return json.loads(Path(p).read_text())
        except (OSError, ValueError):
            continue
    return {}


def report(since=None, until=None, days=7, failures=20, repo=None, commission=None, everyone=True):
    """`everyone=False` counts one commission's calls and jobs (or, with none named, those that named none)."""
    now = datetime.now(timezone.utc)
    until = until or now.strftime("%Y-%m-%dT%H:%M:%S")
    since = since or (now - timedelta(days=days)).strftime("%Y-%m-%dT%H:%M:%S")
    calls, calls_from = _read(USAGE, since, until)
    jobs, jobs_from = _read(JOBS, since, until)
    if not everyone:
        calls = [r for r in calls if (r.get("commission") or None) == commission]
        jobs = [j for j in jobs if (j.get("commission") or _ws_meta(j.get("ws") or "").get("commission")) == commission]
    by = {k: Counter() for k in ("tool", "class", "commission", "participant", "connection", "outcome")}
    fails = []
    by_mode = {t: Counter() for t in MODE_ARG}
    by_role = Counter()
    structural_by_role = defaultdict(Counter)
    grouped = Counter()
    for r in calls:
        role, mode = role_of(r.get("participant")), mode_of(r)
        by_role[role] += 1
        if mode:
            by_mode[r["tool"]][mode] += 1
        if r["tool"] in STRUCTURAL:
            label = r["tool"] + (f" {mode}" if r["tool"] == "search_theorems" else "")
            structural_by_role[role][label] += 1
            grouped[(r.get("commission") or "(none given)", r.get("class") or "?", role, r["tool"], mode or "",
                     r.get("outcome") or "?")] += 1
        by["tool"][r["tool"]] += 1
        by["class"][r.get("class") or "?"] += 1
        by["commission"][r.get("commission") or "(none given)"] += 1
        by["participant"][(f"{r['commission']}/{r['participant']}" if r.get("participant") else "(unattributed)")] += 1
        by["connection"][r.get("connection") or "?"] += 1
        by["outcome"][r.get("outcome")] += 1
        if r.get("outcome") != "ok":
            fails.append({k: r.get(k) for k in ("at", "tool", "workspace", "commission", "participant", "instrument",
                                                "outcome")} | {"error": own_words(r.get("error"))})
    caps = capability_index(repo)
    meta_cache = {}
    inst = defaultdict(lambda: {"runs": 0, "failed": 0, "by_class": Counter(), "workspaces": set(),
                                "commissions": set(), "participants_by_workspace": set()})
    lab_runs = []                                   # (command words, class) per Lab job
    for j in jobs:
        a = [x for x in (j.get("args") or []) if isinstance(x, str)]
        prof = j.get("profile")
        cmd = "python_script" if prof == "python" else " ".join(w for w in a[:2] if re.fullmatch(r"[a-z][a-z0-9-]*", w)) or prof
        ws = j.get("ws") or ""
        m = meta_cache.setdefault(ws, _ws_meta(ws))
        cls = classify("lab", ws, m.get("commission"), m.get("created_by"))
        if prof == "lab":
            lab_runs.append((a, cls))
        d = inst[cmd]
        d["runs"] += 1
        d["failed"] += 0 if j.get("exit") == 0 else 1
        if j.get("outcome") in ("timeout", "cancelled"):
            d.setdefault("stopped", 0)
            d["stopped"] += 1
        d["by_class"][cls] += 1
        d["workspaces"].add(ws)
        # The caller's commission when the job recorded it; the workspace's own commission otherwise
        # (jobs logged before callers were recorded). The workspace's origin stays in workspace_creators.
        if j.get("commission") or m.get("commission"):
            d["commissions"].add(j.get("commission") or m["commission"])
        if j.get("commission") and j.get("participant"):
            d.setdefault("callers", set()).add(f"{j['commission']}/{j['participant']}")
        if m.get("created_by_participant"):
            d["participants_by_workspace"].add(f"{m.get('commission')}/{m['created_by_participant']}")
    instruments = {k: {"runs": v["runs"], "failed": v["failed"], "stopped": v.get("stopped", 0),
                       "by_class": dict(v["by_class"]), "workspaces": len(v["workspaces"]),
                       "commissions": sorted(v["commissions"]), "callers": sorted(v.get("callers", ())),
                       "workspace_creators": sorted(v["participants_by_workspace"])}
                   for k, v in sorted(inst.items(), key=lambda kv: -kv[1]["runs"])}

    def used(words, classes=None):
        return bool(words) and any(a[:len(words)] == words and (classes is None or c in classes) for a, c in lab_runs)
    unused_any = sorted(i for i, w in caps if not used(w))
    unused_research = sorted(i for i, w in caps if not used(w, {"research"}))
    return {
        "period": {"since": since, "until": until},
        "record_begins": {"calls": calls_from, "lab_jobs": jobs_from},
        "calls": {"total": len(calls), **{f"by_{k}": dict(v.most_common()) for k, v in by.items()},
                  "recent_failures": fails[-failures:],
                  "by_tool_match": {f"{t} by {MODE_ARG[t][0]}": dict(c.most_common()) for t, c in by_mode.items()},
                  "by_role": dict(by_role.most_common()),
                  "structural_by_role": {k: dict(v.most_common()) for k, v in sorted(structural_by_role.items())},
                  "structural_grouped": {
                      "columns": ["commission", "class", "role", "tool", "mode", "outcome", "calls"],
                      "rows": [[*k, n] for k, n in sorted(grouped.items(), key=lambda kv: (kv[0], -kv[1]))]}},
        "lab_jobs": {"total": len(jobs), "by_instrument": instruments},
        "instruments": {"advertised": len(caps), "not_run_in_period": unused_any,
                        "not_run_in_research_in_period": unused_research},
        "reading": ("Calls are every tool call through the gateway, recorded since CE-15 (record_begins.calls). Lab jobs "
                    "go back to the start of the job log; before CE-15 a job's caller is not recorded, so commissions "
                    "and workspace_creators come from the workspace's own record: who created the workspace, not "
                    "necessarily who ran the job. A participant appears only when the call supplied one; otherwise it "
                    "is counted as unattributed. class: test = e2e runs, engineering = eng-* workspaces and CE "
                    "commissions, research = the rest. not_run_in_period matches instruments by their command words, "
                    "so instruments sharing a command (book1-diff/book1-fuzz, relational/relational-enum) count "
                    "together; runs inside `selftest` count as tests of an instrument, not uses of it."),
        "reading_structural": (
            "by_tool_match, by_role, structural_by_role and structural_grouped count recorded calls, not searches or "
            "uses: polls of a running compare_unfolded, retries and errors are each a call (structural_grouped keeps "
            "the outcome apart), and a count says nothing about what a result changed. mode is the recorded argument; "
            "'(not given; default …)' marks a call that supplied none and so ran with the signature's default. role "
            "is read from the participant id the call supplied: lead, the role of an issued id (critic-2 → critic), "
            "'(unrecognized)' for any other string and '(unattributed)' when none was given; it is never inferred from "
            "the connection, so unattributed calls are not evidence of no use by any role. class 'research' is what "
            "the test and engineering rules leave over, so unattributed engineering work outside eng-* workspaces and "
            "CE commissions counts there. structural_grouped is the joint breakdown (commission × class × role × tool "
            "× mode × outcome) that per-commission comparisons need; Lab instruments such as dir compare and dir "
            "duplicates are counted under lab_jobs, not here."),
    }

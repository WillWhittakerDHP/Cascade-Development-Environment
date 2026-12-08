#!/usr/bin/env python3
"""Compaction ends a Cascade lead's (or specialist's) session. Claude Code hook, one script for four events:

  PreCompact      write a "stopped" marker for this agent (lead: session_id; specialist: session_id + agent_id),
                  file the transcript to the lab under the commission, and (lead only) stop the commission there.
  SessionStart    matcher compact: inject the stop notice. matcher startup: list the commission's handoff and unread
                  returns (and the predecessor's), and name the phase skill from the commission number's letter.
  PreToolUse      while this agent's marker exists, refuse everything except what is needed to stop properly.

Acts ONLY in a commission session: $CASCADE_COMMISSION, or a line "Commission: B3-A14" in the session's first user
message. Any other session (engineering, chat) is untouched. Talks to the lab over REST with $CASCADE_LAB_URL and
$CASCADE_LAB_TOKEN; without them the marker and the guard still work and the notice says what could not be filed.
Owner's decisions (DESIGN_COMMISSIONS.md): specialists stop too; only a new session clears a marker.
"""
import base64
import gzip
import json
import os
import re
import sys
import time
import urllib.request
from pathlib import Path

CID = re.compile(r"\b(?:B\d{1,2}-[AB]-?\d{2,3}|CE-?\d{2,3}|[AB]\d{3})\b")      # B3-A14 (B3-A-14 as ChatGPT writes it), CE-01
CID_LINE = re.compile(r"(?im)^[\s>*#_`-]*commission(?:\s+(?:id|number|no\.?))?[\s*_`]*[:\-\u2014][\s*_`]*(B\d{1,2}-[AB]-?\d{2,3}|CE-?\d{2,3}|[AB]\d{3})\b")
STATE = Path(os.environ.get("CASCADE_HOME") or Path.home() / ".cascade")
STOPPED = STATE / "stopped"
# What a stopped agent may still do: read, read the commission, post the handoff, file returns, wait for running
# specialists, and tell Will.
ALLOW_EXACT = {"Read", "Grep", "Glob", "LS", "NotebookRead", "TaskGet", "TaskList", "TaskOutput", "BashOutput", "ToolSearch",
               "SendUserMessage", "PushNotification"}
ALLOW_SUFFIX = ("__commission_status", "__handoff_post", "__return_file", "__return_mark", "__file_read",
                "__file_list", "__lab_status")
# The one exception to "dispatch nothing" (Owner, 7 Dec 2026): a stopped LEAD may issue and dispatch one archivist
# for preservation. Specialists may not.
ARCHIVIST = "cascade-archivist"


def read_input():
    try:
        return json.load(sys.stdin)
    except ValueError:
        return {}


def first_user_text(transcript_path):
    try:
        with open(transcript_path, encoding="utf-8", errors="ignore") as f:
            for line in f:
                try:
                    e = json.loads(line)
                except ValueError:
                    continue
                msg = e.get("message") or {}
                if e.get("type") == "user" or msg.get("role") == "user":
                    c = msg.get("content", "")
                    if isinstance(c, list):
                        c = "\n".join(x.get("text", "") for x in c if isinstance(x, dict) and x.get("type") == "text")
                    if isinstance(c, str) and c.strip():
                        return c
    except OSError:
        pass
    return ""


def canonical(cid):
    """One form for a commission number: B3-A-14 and B3-A14 are the same commission, stored as B3-A14; CE01 is
    CE-01."""
    return re.sub(r"^CE(\d)", r"CE-\1", re.sub(r"^(B\d{1,2}-[AB])-(\d)", r"\1\2", cid))


def commission(inp):
    env = os.environ.get("CASCADE_COMMISSION", "")
    if CID.fullmatch(env or ""):
        return canonical(env)
    for path in (inp.get("agent_transcript_path"), inp.get("transcript_path")):
        if path:
            m = CID_LINE.search(first_user_text(path))
            if m:
                return canonical(m.group(1))
    return None


def participant(inp, cid):
    """The lead is `lead`; a specialist's id (e.g. critic-2) is the one its lead gave it in its first message."""
    if not inp.get("agent_id"):
        return "lead"
    text = first_user_text(inp.get("agent_transcript_path") or "")
    m = re.search(r"participant[_ ]id\W{0,4}([a-z][a-z-]{1,30}-\d{1,3})\b", text, re.I)
    return m.group(1) if m else None


def marker(inp):
    sid = re.sub(r"[^A-Za-z0-9_.-]", "_", inp.get("session_id") or "unknown")
    aid = inp.get("agent_id")
    return STOPPED / (f"{sid}__{re.sub(r'[^A-Za-z0-9_.-]', '_', aid)}.json" if aid else f"{sid}.json")


def lab(op, body, timeout=60):
    url, tok = os.environ.get("CASCADE_LAB_URL"), os.environ.get("CASCADE_LAB_TOKEN")
    if not url or not tok:
        return None, "CASCADE_LAB_URL / CASCADE_LAB_TOKEN are not set in this session"
    req = urllib.request.Request(f"{url.rstrip('/')}/api/v1/{op}", data=json.dumps(body).encode(), method="POST",
                                 headers={"Authorization": f"Bearer {tok}", "Content-Type": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            d = json.load(r)
    except Exception as e:  # noqa: BLE001 — a hook must never crash the session
        try:
            d = json.load(e)  # HTTPError carries the gateway's JSON
        except Exception:  # noqa: BLE001
            return None, f"{type(e).__name__}: {e}"[:300]
    return (d.get("result"), None) if d.get("ok") else (None, str(d.get("error"))[:300])


def out(obj):
    print(json.dumps(obj))
    sys.exit(0)


def precompact(inp):
    cid = commission(inp)
    if not cid:
        sys.exit(0)
    m = marker(inp)
    m.parent.mkdir(parents=True, exist_ok=True)
    who = participant(inp, cid)
    rec = {"commission": cid, "session_id": inp.get("session_id"), "agent_id": inp.get("agent_id"),
           "participant_id": who, "trigger": inp.get("trigger"), "stopped_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
           "filed": {}}
    path = inp.get("agent_transcript_path") or inp.get("transcript_path")
    try:
        raw = Path(path).read_text(encoding="utf-8", errors="ignore") if path else ""
    except OSError:
        raw = ""
    if raw:
        gz = gzip.compress(raw.encode("utf-8"), 6)
        cut = 0
        while len(gz) * 4 // 3 > 7_500_000:          # the server takes 8 MB per request: keep the LATEST part
            cut = cut + max(1, len(raw) // 5) if cut else len(raw) // 5
            gz = gzip.compress(raw[cut:].encode("utf-8"), 6)
        r, err = lab("commission_transcript", {"commission": cid, "session_id": inp.get("session_id") or "unknown",
                                               "agent_id": inp.get("agent_id"), "participant_id": who,
                                               "trigger": inp.get("trigger"), "truncated_head_chars": cut,
                                               "transcript_gz_b64": base64.b64encode(gz).decode()}, timeout=120)
        rec["filed"]["transcript"] = r or {"error": err}
    if not inp.get("agent_id"):
        r, err = lab("commission_stop", {"commission": cid, "reason": f"lead session {inp.get('session_id')} compacted "
                                         f"({inp.get('trigger') or 'auto'})"})
        rec["filed"]["commission_stop"] = r or {"error": err}
    m.write_text(json.dumps(rec, indent=1))
    sys.exit(0)


NOTICE = """CASCADE STOP: this session was compacted and is now STOPPED (commission {cid}, Owner's rule: compaction ends a
lead's session). Work from here only to stop properly:
1. Write or update the handoff with handoff_post (commission {cid}, participant_id lead): the state of the question,
   provisional claims and why, rivals kept apart, open threads, draw/seal/review ids.
2. Hand preservation to the archivist: issue it with participant_issue (role archivist), then dispatch ONE
   cascade-archivist with "Mode: PRESERVE", "Commission: {cid}" and its participant id. It rebuilds what it needs
   from the commission; give it nothing else. Dispatch nothing else. Wait for specialists already running and make
   sure each filed its return (return_file). If you can't, skip this step: the commission stays listed as
   preservation outstanding.
3. Tell Will the commission stopped and where the handoff is. Then end.
Every other tool is refused until a NEW session starts (resuming this one does not clear the stop).{extra}"""


def sessionstart(inp, event="SessionStart"):
    cid = commission(inp)
    if not cid:
        sys.exit(0)
    src = inp.get("source")
    if src == "compact" and marker(inp).exists():
        st = json.loads(marker(inp).read_text())
        bad = [k for k, v in st.get("filed", {}).items() if isinstance(v, dict) and v.get("error")]
        extra = ("\nNOT filed to the lab (" + ", ".join(bad) + "): tell Will.") if bad else ""
        out({"hookSpecificOutput": {"hookEventName": "SessionStart", "additionalContext": NOTICE.format(cid=cid, extra=extra)}})
    if src == "startup":
        phase = "phase-a-investigator" if cid.split("-")[1][0] == "A" else "phase-b-synthesizer"
        lines = [f"Cascade commission {cid}: Phase {cid.split('-')[1][0]} — load the {phase} skill if you lead it."]
        r, err = lab("commission_status", {"commission": cid})
        if r is None:
            lines.append(f"Could not read the commission from the lab ({err}). If it is new, register it with "
                         f"commission_open; otherwise tell Will.")
        else:
            c = r["commission"]
            lines.append(f"State: {c['state']}. Participants issued: {', '.join(p['id'] for p in c['participants'])}. "
                         f"Issue each specialist an id with participant_issue before dispatching it.")
            if r.get("handoff"):
                lines.append("This commission has a handoff from an earlier session; read it with commission_status.")
            if r.get("unread"):
                lines.append(f"Unread returns: {r['unread']} (commission_status lists them, unread first).")
            out_ = (r.get("preservation") or {}).get("outstanding")
            if out_:
                lines.append("Preservation outstanding here (" + "; ".join(out_) + "): an archivist can take it with "
                             "Mode: PRESERVE when convenient.")
            p = r.get("predecessor")
            if p:
                pp, _e = lab("commission_status", {"commission": p["commission"]})
                pout = ((pp or {}).get("preservation") or {}).get("outstanding")
                if pout:
                    lines.append(f"Preservation outstanding in {p['commission']} (" + "; ".join(pout) + "): an "
                                 "archivist can take it with Mode: PRESERVE when convenient.")
                lines.append(f"It continues {p['commission']}: its handoff and {len(p['unread_returns'])} return(s) not "
                             f"yet taken up are in commission_status; mark them with return_mark (taken_up=true).")
        out({"hookSpecificOutput": {"hookEventName": event, "additionalContext": "\n".join(lines)}})
    sys.exit(0)


def first_prompt(inp):
    """UserPromptSubmit: the session-start note, given on the FIRST prompt that names a commission. At SessionStart
    the launch prompt is not in the transcript yet, so only $CASCADE_COMMISSION can be seen there."""
    m = CID_LINE.search(inp.get("prompt") or "")
    seen = STATE / "announced" / re.sub(r"[^A-Za-z0-9_.-]", "_", inp.get("session_id") or "unknown")
    if not m or inp.get("agent_id") or seen.exists():
        sys.exit(0)
    seen.parent.mkdir(parents=True, exist_ok=True)
    seen.write_text(canonical(m.group(1)))
    os.environ["CASCADE_COMMISSION"] = canonical(m.group(1))
    sessionstart(dict(inp, source="startup"), event="UserPromptSubmit")


def pretooluse(inp):
    m = marker(inp)
    if not m.exists():
        sys.exit(0)
    name = inp.get("tool_name") or ""
    if name in ALLOW_EXACT or name.endswith(ALLOW_SUFFIX):
        sys.exit(0)
    st = json.loads(m.read_text())
    if not inp.get("agent_id"):
        ti = inp.get("tool_input") or {}
        if name.endswith("__participant_issue") and ti.get("role") == "archivist":
            sys.exit(0)
        if name in ("Agent", "Task") and ti.get("subagent_type") == ARCHIVIST and not st.get("archivist_dispatched"):
            st["archivist_dispatched"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
            m.write_text(json.dumps(st, indent=1))
            sys.exit(0)
    who = "This specialist" if inp.get("agent_id") else "This session"
    out({"hookSpecificOutput": {"hookEventName": "PreToolUse", "permissionDecision": "deny",
                                "permissionDecisionReason": (
                                    f"CASCADE STOP: {who} was compacted at {st.get('stopped_at')} and is stopped "
                                    f"(commission {st.get('commission')}). Refused: {name}. Allowed now: reading, "
                                    "commission_status, handoff_post, return_file, waiting for running specialists, "
                                    "messaging Will and (lead only, once) issuing and dispatching one "
                                    "cascade-archivist with Mode: PRESERVE. Post the handoff (lead) or file your "
                                    "return (specialist), then end.")}})


if __name__ == "__main__":
    inp = read_input()
    {"PreCompact": precompact, "SessionStart": sessionstart, "PreToolUse": pretooluse,
     "UserPromptSubmit": first_prompt}.get(
        inp.get("hook_event_name") or (sys.argv[1] if len(sys.argv) > 1 else ""), lambda _: sys.exit(0))(inp)

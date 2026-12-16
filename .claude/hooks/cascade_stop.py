#!/usr/bin/env python3
"""Compaction ends a Cascade lead's (or specialist's) session. Claude Code hook, one script for four events:

  PreCompact      write a "stopped" marker for this agent (lead: session_id; specialist: session_id + agent_id),
                  file the transcript to the lab under the commission, and (lead only) stop the commission there.
  SessionStart    matcher compact: inject the stop notice. matcher startup: name the phase skill from the commission
                  number's letter and list unread returns (and the predecessor's). Phase A and B keep their
                  mathematics in the cards: no handoff is written or pointed to, and no lead report is filed.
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

CID = re.compile(r"\b(?:B\d{1,2}-[AB]-?\d{2,3}|C[ET]-?\d{2,3}|[ABC]\d{3})\b")  # B3-A14 (B3-A-14 as ChatGPT writes it), CE-01, C001, CT-01
CID_LINE = re.compile(r"(?im)^[\s>*#_`-]*commission(?:\s+(?:id|number|no\.?))?[\s*_`]*[:\-\u2014][\s*_`]*(B\d{1,2}-[AB]-?\d{2,3}|C[ET]-?\d{2,3}|[ABC]\d{3})\b")
STATE = Path(os.environ.get("CASCADE_HOME") or Path.home() / ".cascade")
STOPPED = STATE / "stopped"
# What a stopped agent may still do: read, read the commission, file returns (a specialist's own; a lead files those of
# specialists still running), post the handoff (not in Phase A or B), wait for running specialists, and tell Will.
ALLOW_EXACT = {"Read", "Grep", "Glob", "LS", "NotebookRead", "TaskGet", "TaskList", "TaskOutput", "BashOutput", "ToolSearch",
               "SendUserMessage", "PushNotification"}
ALLOW_SUFFIX = ("__commission_status", "__return_file", "__return_mark", "__file_read", "__file_list", "__lab_status")
HANDOFF = "__handoff_post"                 # allowed after a stop only outside Phase A and B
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


def phase(cid):
    """A, B, C, E (engineering) or None (recovery RR-…), from the number: A001/B001/C001, B3-A14, CE-01, CT-01 (a
    Phase C trial), RR-13."""
    if re.fullmatch(r"[ABC]\d{3}", cid):
        return cid[0]
    if cid.startswith("CT-"):
        return "C"
    m = re.fullmatch(r"B\d{1,2}-([AB])\d{2,3}", cid)
    if m:
        return m.group(1)
    return "E" if cid.startswith("CE-") else None


def cards_only(cid):
    """Phase A, B and C mathematical commissions: the mathematics lives in the cards (for C, in its working edition's
    cards); no lead handoff or lead report."""
    return phase(cid) in ("A", "B", "C")


def canonical(cid):
    """One form for a commission number: B3-A-14 and B3-A14 are the same commission, stored as B3-A14; CE01 is
    CE-01."""
    return re.sub(r"^(C[ET])(\d)", r"\1-\2", re.sub(r"^(B\d{1,2}-[AB])-(\d)", r"\1\2", cid))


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

# Phase A and B (Owner, 9 Dec 2026): the mathematics is in the cards, so stopping writes no handoff and no report.
NOTICE_CARDS = """CASCADE STOP: this session was compacted and is now STOPPED (commission {cid}, Owner's rule: compaction ends a
lead's session). Work from here only to stop properly:
1. If a question or opening worth keeping is not yet in a card (a question, extension, conjecture, missing
   connection or limitation), file it for the archivist: return_file (commission {cid}, participant_id lead,
   report_request_id openings-1). For each: what it asks, why it matters, what is known, what it connects to.
   Mathematics only, no account of the run; successors never see it. If there is none, skip this.
2. Hand preservation to the archivist: issue it with participant_issue (role archivist), then dispatch ONE
   cascade-archivist with "Mode: PRESERVE", "Commission: {cid}" and its participant id. It puts the commission's
   mathematics, your openings included, into the cards from the commission itself; give it nothing else (no account
   of your work). Dispatch nothing else. If you can't, skip this step: the commission stays listed as preservation
   outstanding.
3. Wait for specialists already running and make sure each filed its return (return_file, under its own id).
4. Tell Will the commission stopped. You may list the cards you created, compressed, revised or otherwise touched
   (current card ids; a deleted card only briefly described, unlinked). Nothing more: no handoff, no lead report,
   no summary card or successor memo. Then end.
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
        text = (NOTICE_CARDS if cards_only(cid) else NOTICE).format(cid=cid, extra=extra)
        if phase(cid) == "C":
            text += ("\nPhase C: the archivist's PRESERVE keeps partial work, broken callers and late returns in the "
                     "edition against the versions they were made on; it never enacts. A fresh lead of the "
                     "continuing commission finishes the reconstruction.")
        out({"hookSpecificOutput": {"hookEventName": "SessionStart", "additionalContext": text}})
    if src == "startup":
        ph, cards = phase(cid), cards_only(cid)
        skill = {"A": "phase-a-investigator", "B": "phase-b-synthesizer", "C": "phase-c-consolidator"}.get(ph)
        lines = [f"Cascade commission {cid}: Phase {ph} — load the {skill} skill if you lead it." if skill else
                 f"Cascade commission {cid}" + (" (engineering)." if ph == "E" else ".")]
        if cards:
            lines.append("The question is the brief in commission_status. The mathematics is in the current cards "
                         "(research_on for the question's concepts). Leads write no handoff and file no report.")
        if ph == "C":
            lines.append("Phase C works in its working edition: every call that names this commission reaches the "
                         "edition's cards (commission_status shows its store), never production. Its Lean lives in "
                         "the commission's workspaces (workspace_list). Unfinished work is recovered from the "
                         "edition, the workspaces and the returns, not from any transcript"
                         + (" (a trial of the C route: CT numbers never take a live C number)." if cid.startswith("CT-")
                            else "."))
        r, err = lab("commission_status", {"commission": cid})
        if r is None:
            lines.append(f"Could not read the commission from the lab ({err}). If it is new, register it with "
                         f"commission_open; otherwise tell Will.")
        else:
            c = r["commission"]
            lines.append(f"State: {c['state']}. Participants issued: {', '.join(p['id'] for p in c['participants'])}. "
                         f"Issue each specialist an id with participant_issue before dispatching it.")
            if r.get("handoff") and not cards:
                lines.append("This commission has a handoff from an earlier session; read it with commission_status.")
            if r.get("unread"):
                lines.append(f"Unread {'specialist ' if cards else ''}returns: {r['unread']} (commission_status "
                             f"lists them, unread first).")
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
                if cards:
                    lines.append(f"It continues {p['commission']}: its brief and {len(p['unread_returns'])} specialist "
                                 f"return(s) not yet taken up are in commission_status; mark those you take up with "
                                 f"return_mark (taken_up=true).")
                else:
                    lines.append(f"It continues {p['commission']}: its handoff and {len(p['unread_returns'])} return(s) "
                                 f"not yet taken up are in commission_status; mark them with return_mark (taken_up=true).")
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


# In a Phase C session, the Cascade Lab tools that read or write commission-scoped state must name a Phase C
# commission: the gateway routes such a call to the commission's working edition (and its own sweep ledger), while
# a call naming none would reach production (CE-23). Tools without a commission parameter are not listed.
C_SCOPED = re.compile(r"__(?:research_(?!schema$|status$)\w+|sweep_\w+|bank_(?!status$)\w+|workspace_(?:create|publish|retire|sync)"
                      r"|file_(?:write|edit)|commission_(?:open|status|stop)|participant_issue|return_(?:file|mark)"
                      r"|release_workspace_create)$")


CHAINS = STATE / "c-chains"
WALK_SECS = 6.0
# What a successor may do under a predecessor's commission: read its material and mark its returns as taken up.
# Everything else (records, revisions, relations, reviews, returns, participants, workspace and file writes, sweep
# marks, bank calls) is attributed to whoever it names, so it must name the session's own commission. An inherited
# probe is edited under the successor's own commission: the guard looks only at the commission named, not at whose
# workspace it is.
PRED_OK = re.compile(r"__(?:commission_status|return_mark|research_(?:on|search|get|history|between|partners|grounds"
                     r"|changes|log|view|validate|reuse))$")


def c_chain(cid):
    """The session's own Phase C commission and the ones it continues (its predecessors in the same reconstruction),
    nearest first. Read from commission_status(...).commission.continues, walked back, and cached under
    $CASCADE_HOME/c-chains/<cid>.json: a commission's `continues` is fixed when it is opened. If the lab cannot be
    reached the chain is the session's own commission only and nothing is cached (fails closed: a predecessor is
    refused until the lab answers, never a stranger accepted)."""
    f = CHAINS / f"{re.sub(r'[^A-Za-z0-9_.-]', '_', cid)}.json"
    try:
        chain = json.loads(f.read_text()).get("chain")
        if isinstance(chain, list) and chain and chain[0] == cid:
            return chain
    except (OSError, ValueError, AttributeError):
        pass
    chain, cur = [cid], cid
    deadline = time.monotonic() + WALK_SECS  # well inside the PreToolUse hook's 10 s: a timed-out hook lets the call through
    while len(chain) < 20:
        left = deadline - time.monotonic()
        if left < 0.5:
            return [cid] if len(chain) == 1 else chain  # out of time: fail closed, cache nothing
        r, err = lab("commission_status", {"commission": cur}, timeout=min(3.0, left))
        if err or not isinstance(r, dict):
            return [cid] if len(chain) == 1 else chain  # partial walks are not cached
        nxt = ((r.get("commission") or {}).get("continues") or "").strip()
        if not nxt or not CID.fullmatch(nxt) or phase(canonical(nxt)) != "C" or canonical(nxt) in chain:
            break
        cur = canonical(nxt)
        chain.append(cur)
    try:
        CHAINS.mkdir(parents=True, exist_ok=True)
        f.write_text(json.dumps({"chain": chain, "at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}))
    except OSError:
        pass
    return chain


def phase_c_guard(inp):
    """Deny a commission-scoped Cascade Lab call from a Phase C session unless it names the session's own commission.
    A predecessor in the same reconstruction (one this commission continues) may be named only to read its material
    or mark its returns taken up (PRED_OK); new work under it is refused. Any other commission, Phase C or not, is
    refused: it would attribute this reconstruction's work to another one (or, naming none, reach production)."""
    name = inp.get("tool_name") or ""
    if "Cascade_Lab__" not in name or not C_SCOPED.search(name):
        return
    cid = commission(inp)
    if not cid or phase(cid) != "C":
        return
    named = (inp.get("tool_input") or {}).get("commission")
    named = canonical(named.strip()) if isinstance(named, str) and CID.fullmatch(named.strip()) else None
    tool = name.split("__")[-1]
    ti = inp.get("tool_input") or {}
    if tool == "return_mark" and ti.get("by_commission") is not None:
        # return_mark attributes the uptake to by_commission (first come, then Conflict on the server): it must be
        # this session's own commission, whichever commission's returns are being marked.
        by = ti.get("by_commission")
        by = canonical(by.strip()) if isinstance(by, str) and CID.fullmatch(by.strip()) else by
        if by != cid:
            out({"hookSpecificOutput": {"hookEventName": "PreToolUse", "permissionDecision": "deny",
                                        "permissionDecisionReason": (
                                            f"CASCADE PHASE C: this session works in commission {cid}. return_mark "
                                            f"records the uptake under by_commission={by!r}; pass "
                                            f"by_commission=\"{cid}\". Returns are taken up only by the commission "
                                            "that uses them.")}})
    if named == cid:
        return
    chain = c_chain(cid) if named and phase(named) == "C" else [cid]
    if named in chain and PRED_OK.search(name):
        return
    if named in chain:
        why = (f"{tool} under {named} would attribute new work to the predecessor. This session ({cid}) may read "
               f"{named}'s material and mark its returns taken up; everything it writes (records, revisions, "
               f"returns, participants, workspace and file edits, an inherited probe included) goes under "
               f"commission=\"{cid}\".")
    elif named:
        why = (f"{name.split('__')[-1]} names {named}, which is not this reconstruction: this session works in "
               f"{cid}" + (f", continuing {', '.join(chain[1:])}" if len(chain) > 1 else "") +
               f". Pass commission=\"{cid}\" (or a predecessor's, to read or mark its returns). Naming another "
               "commission would attribute this work to it.")
    else:
        why = (f"{name.split('__')[-1]} must name it: pass commission=\"{cid}\" (and your participant_id). Without "
               "it the call would reach production.")
    out({"hookSpecificOutput": {"hookEventName": "PreToolUse", "permissionDecision": "deny",
                                "permissionDecisionReason": (
                                    f"CASCADE PHASE C: this session works in commission {cid}'s working edition. " + why)}})


def pretooluse(inp):
    m = marker(inp)
    if not m.exists():
        phase_c_guard(inp)
        sys.exit(0)
    name = inp.get("tool_name") or ""
    st = json.loads(m.read_text())
    cards = cards_only(st.get("commission") or "")
    if name in ALLOW_EXACT or name.endswith(ALLOW_SUFFIX) or (name.endswith(HANDOFF) and not cards):
        sys.exit(0)
    if not inp.get("agent_id"):
        ti = inp.get("tool_input") or {}
        if name.endswith("__participant_issue") and ti.get("role") == "archivist":
            sys.exit(0)
        if name in ("Agent", "Task") and ti.get("subagent_type") == ARCHIVIST and not st.get("archivist_dispatched"):
            st["archivist_dispatched"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
            m.write_text(json.dumps(st, indent=1))
            sys.exit(0)
    who = "This specialist" if inp.get("agent_id") else "This session"
    if cards:
        allowed = ("reading, commission_status, return_file (specialists' returns, and the lead's openings return "
                   "with report_request_id openings-…), waiting for running specialists, "
                   "messaging Will and (lead only, once) issuing and dispatching one cascade-archivist with Mode: "
                   "PRESERVE. Phase A/B: no handoff and no lead report; questions the lead could not put in cards go "
                   "in its openings return; the lead may list the cards it touched in its "
                   "last message to Will. A specialist files its return, then ends.")
    else:
        allowed = ("reading, commission_status, handoff_post, return_file, waiting for running specialists, "
                   "messaging Will and (lead only, once) issuing and dispatching one cascade-archivist with Mode: "
                   "PRESERVE. Post the handoff (lead) or file your return (specialist), then end.")
    out({"hookSpecificOutput": {"hookEventName": "PreToolUse", "permissionDecision": "deny",
                                "permissionDecisionReason": (
                                    f"CASCADE STOP: {who} was compacted at {st.get('stopped_at')} and is stopped "
                                    f"(commission {st.get('commission')}). Refused: {name}. Allowed now: {allowed}")}})


if __name__ == "__main__":
    inp = read_input()
    {"PreCompact": precompact, "SessionStart": sessionstart, "PreToolUse": pretooluse,
     "UserPromptSubmit": first_prompt}.get(
        inp.get("hook_event_name") or (sys.argv[1] if len(sys.argv) > 1 else ""), lambda _: sys.exit(0))(inp)

"""The compaction stop hook (.claude/hooks/cascade_stop.py), driven with hook inputs as Claude Code sends them.
    python3 scripts/tests/cascade_stop_test.py
No live Lab is contacted. Tests that need a Lab or Git remote use local fixtures.
"""
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HOOK = Path(__file__).resolve().parents[2] / ".claude/hooks/cascade_stop.py"
T = Path(tempfile.mkdtemp(prefix="cascade-stop-test-"))
ENV = {k: v for k, v in os.environ.items() if k not in ("CASCADE_LAB_URL", "CASCADE_LAB_TOKEN", "CASCADE_COMMISSION",
                                                                "CLAUDE_PROJECT_DIR")}  # never save this checkout
ENV["CASCADE_HOME"] = str(T / "home")
passed = failed = 0


def ok(cond, what, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + what + (f"  [{extra}]" if not cond and extra else ""))


def transcript(name, first):
    p = T / name
    p.write_text(json.dumps({"type": "user", "message": {"role": "user", "content": first}}) + "\n"
                 + json.dumps({"type": "assistant", "message": {"role": "assistant", "content": "ok"}}) + "\n")
    return str(p)


def hook(inp, env=None):
    r = subprocess.run([sys.executable, "-I", str(HOOK)], input=json.dumps(inp), capture_output=True, text=True,
                       env=env or ENV, timeout=30)
    return r.returncode, (json.loads(r.stdout) if r.stdout.strip() else None), r.stderr


def decision(o):
    return (o or {}).get("hookSpecificOutput", {}).get("permissionDecision")


lead_t = transcript("lead.jsonl", "# Commission B3-A14 brief\n\n**Commission:** B3-A14\n\nInvestigate placement.")
eng_t = transcript("eng.jsonl", "Fix the deploy script. (Earlier work mentioned B3-A07 in passing.)")
spec_t = transcript("spec.jsonl", "You are cascade-critic. Commission: B3-A14. participant_id: critic-2. Review this claim.")

# 1. A session that is not a commission's is untouched.
rc, o, _ = hook({"hook_event_name": "PreCompact", "session_id": "eng1", "transcript_path": eng_t, "trigger": "auto"})
ok(rc == 0 and not list((T / "home").rglob("*.json")), "non-commission session: compaction leaves no marker")
rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "eng1", "transcript_path": eng_t, "tool_name": "Bash"})
ok(rc == 0 and o is None, "non-commission session: tools unaffected")

# 2. A lead compacts.
rc, o, _ = hook({"hook_event_name": "PreCompact", "session_id": "lead1", "transcript_path": lead_t, "trigger": "manual"})
mk = T / "home/stopped/lead1.json"
ok(rc == 0 and mk.exists() and json.loads(mk.read_text())["commission"] == "B3-A14", "lead compaction writes its marker")
st = json.loads(mk.read_text())
ok("error" in st["filed"]["transcript"] and "error" in st["filed"]["commission_stop"],
   "without the lab, what could not be filed is recorded")
rc, o, _ = hook({"hook_event_name": "SessionStart", "source": "compact", "session_id": "lead1", "transcript_path": lead_t})
ctx = (o or {}).get("hookSpecificOutput", {}).get("additionalContext", "")
ok("CASCADE STOP" in ctx and "NOT filed to the lab" in ctx and "Mode: PRESERVE" in ctx, "compact notice injected", ctx[:200])
ok("handoff_post" not in ctx and "no handoff, no lead report" in ctx and "cards you created" in ctx,
   "Phase A/B notice: no handoff, no report; the lead may list the cards it touched", ctx)
ok("report_request_id openings-1" in ctx and ctx.index("openings-1") < ctx.index("Mode: PRESERVE")
   and "successors never see it" in ctx, "Phase A/B notice: openings go to the archivist before the PRESERVE dispatch", ctx)
for tool, want in (("Bash", "deny"), ("Edit", "deny"), ("Agent", "deny"), ("mcp__Cascade_Lab__bank_draw", "deny"),
                   ("mcp__Cascade_Lab__lean_check", "deny"), ("mcp__Cascade_Lab__workspace_publish", "deny"),
                   ("Read", None), ("Grep", None), ("ToolSearch", None), ("TaskOutput", None), ("SendUserMessage", None),
                   ("mcp__Cascade_Lab__handoff_post", "deny"), ("mcp__Cascade_Lab__return_file", None),
                   ("mcp__Cascade_Lab__commission_status", None)):
    rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "lead1", "transcript_path": lead_t, "tool_name": tool})
    ok(decision(o) == want, f"stopped lead: {tool} {'refused' if want else 'allowed'}", o)
rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "lead1", "transcript_path": lead_t, "tool_name": "Bash"})
ok("CASCADE STOP" in o["hookSpecificOutput"]["permissionDecisionReason"], "the refusal names the stop condition")

rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "lead1", "transcript_path": lead_t, "tool_name": "Agent",
                 "tool_input": {"subagent_type": "cascade-archivist", "prompt": "Mode: PRESERVE"}})
ok(o is None, "stopped Phase A lead: one preserving archivist allowed")
rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "lead1", "transcript_path": lead_t, "tool_name": "Agent",
                 "tool_input": {"subagent_type": "cascade-archivist", "prompt": "Mode: PRESERVE"}})
ok(decision(o) == "deny", "but only one")
rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "lead1", "transcript_path": lead_t, "tool_name": "Bash"})
ok("no handoff" in o["hookSpecificOutput"]["permissionDecisionReason"]
   and "handoff_post," not in o["hookSpecificOutput"]["permissionDecisionReason"], "the refusal names no handoff for Phase A/B")

# 2b. Outside Phase A and B (engineering CE-, recovery RR-) the handoff stays.
ce_t = transcript("ce.jsonl", "Commission: CE-04\n\nEngineering task.")
hook({"hook_event_name": "PreCompact", "session_id": "ce1", "transcript_path": ce_t, "trigger": "auto"})
rc, o, _ = hook({"hook_event_name": "SessionStart", "source": "compact", "session_id": "ce1", "transcript_path": ce_t})
ok("handoff_post" in (o or {}).get("hookSpecificOutput", {}).get("additionalContext", ""), "CE commission: notice keeps the handoff")
rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "ce1", "transcript_path": ce_t, "tool_name": "mcp__Cascade_Lab__handoff_post"})
ok(o is None, "CE commission: stopped lead may still post its handoff")
for cid, want in (("B3-A14", True), ("B3-B02", True), ("A008", True), ("B007", True), ("CE-04", False), ("RR-13", False)):
    lt = transcript(f"ph-{cid}.jsonl", f"Commission: {cid}")
    hook({"hook_event_name": "PreCompact", "session_id": f"ph-{cid}", "transcript_path": lt, "trigger": "auto"})
    rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": f"ph-{cid}", "transcript_path": lt,
                     "tool_name": "mcp__Cascade_Lab__handoff_post"})
    ok(rc == 0 and (decision(o) == "deny") == want, f"{cid}: handoff after stop {'refused' if want else 'allowed'}", o)

# 3. A specialist dispatched before the compaction keeps working (its calls carry agent_id).
rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "lead1", "agent_id": "a1", "agent_type": "cascade-critic",
                 "transcript_path": lead_t, "agent_transcript_path": spec_t, "tool_name": "mcp__Cascade_Lab__lean_check"})
ok(o is None, "specialist of a stopped lead keeps working")

# 4. A specialist's own compaction stops that specialist only (Owner's decision).
rc, o, _ = hook({"hook_event_name": "PreCompact", "session_id": "lead2", "agent_id": "a7", "agent_type": "cascade-critic",
                 "transcript_path": transcript("lead2.jsonl", "Commission: B3-A14"), "agent_transcript_path": spec_t,
                 "trigger": "auto"})
smk = T / "home/stopped/lead2__a7.json"
ok(smk.exists() and json.loads(smk.read_text())["participant_id"] == "critic-2", "specialist compaction: its own marker, its id")
ok("commission_stop" not in json.loads(smk.read_text())["filed"], "a specialist's compaction does not stop the commission")
rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "lead2", "agent_id": "a7", "agent_type": "cascade-critic",
                 "transcript_path": str(T / "lead2.jsonl"), "tool_name": "mcp__Cascade_Lab__bank_draw"})
ok(decision(o) == "deny", "compacted specialist: work refused")
rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "lead2", "agent_id": "a7",
                 "transcript_path": str(T / "lead2.jsonl"), "tool_name": "mcp__Cascade_Lab__return_file"})
ok(o is None, "compacted specialist: may file its return")
rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "lead2", "transcript_path": str(T / "lead2.jsonl"), "tool_name": "Bash"})
ok(o is None, "its lead is not stopped by the specialist's compaction")
rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "lead2", "agent_id": "a8",
                 "transcript_path": str(T / "lead2.jsonl"), "tool_name": "Bash"})
ok(o is None, "nor is another specialist")

# 5. Only a new session clears the stop.
rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "lead1", "transcript_path": lead_t, "tool_name": "Bash"})
ok(decision(o) == "deny", "resuming the compacted session: still stopped")
rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "lead1-new", "transcript_path": lead_t, "tool_name": "Bash"})
ok(o is None, "a new session is not stopped")

# 6. Startup names the phase from the commission number; $CASCADE_COMMISSION also selects.
rc, o, _ = hook({"hook_event_name": "SessionStart", "source": "startup", "session_id": "new1", "transcript_path": lead_t})
ctx = (o or {}).get("hookSpecificOutput", {}).get("additionalContext", "")
ok("phase-a-investigator" in ctx and "Could not read the commission" in ctx, "startup: Phase A skill, lab unreachable said", ctx)
rc, o, _ = hook({"hook_event_name": "SessionStart", "source": "startup", "session_id": "new2", "transcript_path": eng_t},
                env=dict(ENV, CASCADE_COMMISSION="B3-B02"))
ok("phase-b-synthesizer" in (o or {}).get("hookSpecificOutput", {}).get("additionalContext", ""), "startup: Phase B via env")
rc, o, _ = hook({"hook_event_name": "PreCompact", "session_id": "gpt1", "trigger": "auto",
                 "transcript_path": transcript("gpt.jsonl", "Commission: B3-A-15\n\nA brief written by ChatGPT.")})
mk = T / "home/stopped/gpt1.json"
ok(mk.exists() and json.loads(mk.read_text())["commission"] == "B3-A15", "ChatGPT's B3-A-15 is recognized, as B3-A15")
# 7. The start note comes with the first prompt that names the commission (once per session).
rc, o, _ = hook({"hook_event_name": "UserPromptSubmit", "session_id": "fp1", "prompt": "Commission: B9-A99\n\nTest."})
ctx = (o or {}).get("hookSpecificOutput", {})
ok(ctx.get("hookEventName") == "UserPromptSubmit" and "B9-A99" in ctx.get("additionalContext", "")
   and "phase-a-investigator" in ctx.get("additionalContext", ""), "first prompt: the start note, with the phase skill", o)
rc, o, _ = hook({"hook_event_name": "UserPromptSubmit", "session_id": "fp1", "prompt": "Commission: B9-A99 again"})
ok(o is None, "only once per session")
for cid, skill in (("A008", "phase-a-investigator"), ("B007", "phase-b-synthesizer")):
    rc, o, err = hook({"hook_event_name": "UserPromptSubmit", "session_id": f"fp-{cid}", "prompt": f"Commission: {cid}\n\nGo."})
    ctx = (o or {}).get("hookSpecificOutput", {}).get("additionalContext", "")
    ok(rc == 0 and skill in ctx and f"Phase {cid[0]}" in ctx and "current cards" in ctx and "handoff" in ctx
       and "read it with commission_status" not in ctx, f"first prompt {cid}: phase skill and cards (no crash)", (rc, err[-300:], ctx))
    ok("`maintained`" in ctx and "what stays with it" in ctx, f"first prompt {cid}: says what `maintained` on a card means", ctx)
rc, o, _ = hook({"hook_event_name": "UserPromptSubmit", "session_id": "fp-ce", "prompt": "Commission: CE-04\n\nGo."})
ctx = (o or {}).get("hookSpecificOutput", {}).get("additionalContext", "")
ok("skill" not in ctx and "engineering" in ctx, "CE commission: no phase skill named", ctx)
rc, o, _ = hook({"hook_event_name": "UserPromptSubmit", "session_id": "fp2", "prompt": "Fix the deploy script."})
ok(o is None, "a prompt without a commission line: nothing")
# 8. Phase C (CE-23): live C001 and trials CT-01, from the environment and from the first message; lead and specialist
# stops; the archivist is allowed for preservation; a fresh session recovers; A, B and CE unchanged (above).
for cid, canon in (("C001", "C001"), ("CT-01", "CT-01"), ("CT07", "CT-07")):
    rc, o, err = hook({"hook_event_name": "UserPromptSubmit", "session_id": f"fp-{cid}", "prompt": f"Commission: {cid}\n\nGo."})
    ctx = (o or {}).get("hookSpecificOutput", {}).get("additionalContext", "")
    ok(rc == 0 and "phase-c-consolidator" in ctx and "Phase C" in ctx and canon in ctx and "working edition" in ctx
       and ("trial" in ctx) == cid.startswith("CT"), f"first prompt {cid}: Phase C skill, edition, trial said iff CT", (rc, err[-300:], ctx))
    ok("`maintained`" in ctx and "memory.py revision status" in ctx, f"first prompt {cid}: names the subject revision as well as the cards", ctx)
rc, o, _ = hook({"hook_event_name": "SessionStart", "source": "startup", "session_id": "c-env", "transcript_path": eng_t},
                env=dict(ENV, CASCADE_COMMISSION="CT-02"))
ok("phase-c-consolidator" in (o or {}).get("hookSpecificOutput", {}).get("additionalContext", ""), "startup: Phase C via env")
c_lead = transcript("c-lead.jsonl", "Commission: CT-03\n\nReconstruct the subject.")
c_spec = transcript("c-spec.jsonl", "You are cascade-formalizer. Commission: CT-03. participant_id: formalizer-1. Repair callers.")
rc, o, _ = hook({"hook_event_name": "PreCompact", "session_id": "clead", "transcript_path": c_lead, "trigger": "auto"})
mk = T / "home/stopped/clead.json"
ok(mk.exists() and json.loads(mk.read_text())["commission"] == "CT-03", "C lead compaction writes its marker")
rc, o, _ = hook({"hook_event_name": "SessionStart", "source": "compact", "session_id": "clead", "transcript_path": c_lead})
ctx = (o or {}).get("hookSpecificOutput", {}).get("additionalContext", "")
ok("STOPPED" in ctx and "openings-1" in ctx and "never enacts" in ctx and "handoff_post" not in ctx,
   "C stop notice: cards-only stop, PRESERVE never enacts", ctx)
ok("at its passage" in ctx and "subject's revision" in ctx and "can no longer write" in ctx,
   "C stop notice: a subject revision is in the workspace; what is not at its passage goes in the openings return", ctx)
for tool, ti, want in (("Bash", {}, "deny"), ("mcp__Cascade_Lab__file_edit", {}, "deny"),
                       ("mcp__Cascade_Lab__handoff_post", {}, "deny"), ("mcp__Cascade_Lab__return_file", {}, None),
                       ("mcp__Cascade_Lab__participant_issue", {"role": "archivist"}, None),
                       ("mcp__Cascade_Lab__participant_issue", {"role": "formalizer"}, "deny"),
                       ("Agent", {"subagent_type": "cascade-archivist"}, None),
                       ("Agent", {"subagent_type": "cascade-archivist"}, "deny")):
    rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "clead", "transcript_path": c_lead,
                     "tool_name": tool, "tool_input": ti})
    ok(decision(o) == want, f"stopped C lead: {tool} {ti or ''} -> {want or 'allowed'}", o)
rc, o, _ = hook({"hook_event_name": "PreCompact", "session_id": "clead", "agent_id": "f1", "agent_transcript_path": c_spec,
                 "transcript_path": c_lead, "trigger": "auto"})
mk = T / "home/stopped/clead__f1.json"
ok(mk.exists() and json.loads(mk.read_text())["participant_id"] == "formalizer-1", "C specialist compaction: its own marker and id")
rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "clead", "agent_id": "f1", "agent_transcript_path": c_spec,
                 "transcript_path": c_lead, "tool_name": "mcp__Cascade_Lab__lean_check"})
ok(decision(o) == "deny", "stopped C specialist: refused work", o)
rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "clead", "agent_id": "f1", "agent_transcript_path": c_spec,
                 "transcript_path": c_lead, "tool_name": "Agent", "tool_input": {"subagent_type": "cascade-archivist"}})
ok(decision(o) == "deny", "stopped C specialist: may not dispatch the archivist", o)
rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "clead-fresh", "transcript_path": c_lead, "tool_name": "Bash"})
ok(o is None, "a fresh C session is not stopped")
rc, o, _ = hook({"hook_event_name": "UserPromptSubmit", "session_id": "fp-c-text", "prompt": "Compare C001-style numbering with A001."})
ok(o is None, "C001 in prose without a commission line: nothing")
# 9. In a Phase C session, commission-scoped Cascade Lab calls must name a Phase C commission (CE-23).
g_lead = transcript("g-lead.jsonl", "Commission: CT-05\n\nReconstruct.")
for tool, ti, want in (("mcp__Cascade_Lab__sweep_candidates", {"state": "new"}, "deny"),
                       ("mcp__Cascade_Lab__sweep_candidates", {"state": "new", "commission": "CT-05"}, None),
                       ("mcp__Cascade_Lab__sweep_mark", {"commission": "A001"}, "deny"),
                       ("mcp__Cascade_Lab__research_on", {"concept": "x"}, "deny"),
                       ("mcp__Cascade_Lab__research_on", {"concept": "x", "commission": "CT-05"}, None),
                       ("mcp__Cascade_Lab__commission_status", {"commission": "CT-05"}, None),
                       ("mcp__Cascade_Lab__commission_status", {"commission": "CT-04"}, "deny"),
                       ("mcp__Cascade_Lab__research_record", {"commission": "C001"}, "deny"),
                       ("mcp__Cascade_Lab__research_schema", {}, None),
                       ("mcp__Cascade_Lab__lean_check", {"workspace": "w"}, None),
                       ("mcp__Cascade_Lab__bank_status", {}, None),
                       ("mcp__Cascade_Lab__bank_open", {"case": "x"}, "deny"),
                       ("mcp__Cascade_Lab__release_workspace_create", {"probe": True}, "deny"),
                       ("mcp__Cascade_Lab__release_workspace_create", {"probe": True, "commission": "CT-05"}, None),
                       ("mcp__Cascade_Lab__release_check", {"workspace": "p"}, None),
                       ("Bash", {}, None)):
    rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "glead", "transcript_path": g_lead,
                     "tool_name": tool, "tool_input": ti})
    ok(decision(o) == want, f"C session guard: {tool.split('__')[-1]} {ti} -> {want or 'allowed'}", o)
g_spec = transcript("g-spec.jsonl", "You are cascade-critic. Commission: CT-05. participant_id: critic-1.")
rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "glead", "agent_id": "c1", "agent_transcript_path": g_spec,
                 "transcript_path": g_lead, "tool_name": "mcp__Cascade_Lab__research_get", "tool_input": {"id": "k"}})
ok(decision(o) == "deny", "C specialist guard: an unattributed read is refused", o)
rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "alead", "transcript_path": lead_t,
                 "tool_name": "mcp__Cascade_Lab__sweep_candidates", "tool_input": {}})
ok(o is None, "a Phase A session is not guarded", o)
# 10. Only this reconstruction: the session's own commission and the ones it continues (CE-23 follow-up). A successor
# may name its predecessor; it may not attribute work to an unrelated reconstruction, nor to a later one.
chains = Path(ENV["CASCADE_HOME"]) / "c-chains"
chains.mkdir(parents=True, exist_ok=True)
(chains / "CT-07.json").write_text(json.dumps({"chain": ["CT-07", "CT-06"]}))
s_lead = transcript("s-lead.jsonl", "Commission: CT-07\n\nContinue the reconstruction.")
for ti, want, what in (({"commission": "CT-07", "participant_id": "lead"}, None, "its own commission"),
                       ({"commission": "CT-06", "return_ids": ["001-x"]}, None, "its predecessor"),
                       ({"commission": "CT-05"}, "deny", "an unrelated reconstruction"),
                       ({"commission": "CT-08"}, "deny", "a later reconstruction"),
                       ({"commission": "CE-23"}, "deny", "an engineering commission")):
    rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "slead", "transcript_path": s_lead,
                     "tool_name": "mcp__Cascade_Lab__return_mark", "tool_input": ti})
    ok(decision(o) == want, f"successor guard: {what} -> {want or 'allowed'}", o)
# Predecessor access is not attribution: the successor reads CT-06's material and acknowledges its returns, but files
# nothing new under CT-06; it works on CT-06's inherited probe under its own commission.
for tool, ti, want, what in (
        ("commission_status", {"commission": "CT-06"}, None, "reads the predecessor's returns"),
        ("research_get", {"id": "a29kdqd5", "commission": "CT-06"}, None, "reads a predecessor card"),
        ("research_log", {"commission": "CT-06"}, None, "reads the predecessor's write log"),
        ("return_mark", {"commission": "CT-06", "by_commission": "CT-07", "return_ids": ["004-x"], "taken_up": True},
         None, "acknowledges a predecessor return"),
        ("research_record", {"commission": "CT-06", "participant_id": "lead"}, "deny", "new research under the predecessor"),
        ("research_revise", {"commission": "CT-06", "id": "a29kdqd5"}, "deny", "a revision under the predecessor"),
        ("research_relate", {"commission": "CT-06"}, "deny", "a relation under the predecessor"),
        ("return_file", {"commission": "CT-06", "participant_id": "lead"}, "deny", "a return under the predecessor"),
        ("participant_issue", {"commission": "CT-06", "role": "critic"}, "deny", "a participant under the predecessor"),
        ("file_edit", {"commission": "CT-06", "workspace": "ct06-probe"}, "deny", "a probe edit under the predecessor"),
        ("sweep_mark", {"commission": "CT-06"}, "deny", "a sweep mark under the predecessor"),
        ("bank_open", {"commission": "CT-06"}, "deny", "a bank opening under the predecessor"),
        ("file_edit", {"commission": "CT-07", "workspace": "ct06-probe", "participant_id": "lead"}, None,
         "edits the inherited probe under its own commission"),
        ("research_record", {"commission": "CT-07", "participant_id": "lead"}, None, "new research under its own")):
    rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "slead", "transcript_path": s_lead,
                     "tool_name": f"mcp__Cascade_Lab__{tool}", "tool_input": ti})
    ok(decision(o) == want, f"successor: {what} -> {want or 'allowed'}", o)
    if want:
        ok("CT-07" in str(o) and ("predecessor" in str(o) or "not this reconstruction" in str(o)),
           f"successor: refusal of {tool} names the session's own commission", o)
# return_mark is attributed to by_commission: only this session's own commission may take returns up.
for ti, want, what in (({"commission": "CT-06", "by_commission": "CT-05", "taken_up": True}, "deny", "predecessor's, by an unrelated one"),
                       ({"commission": "CT-07", "by_commission": "CT-05"}, "deny", "own, by an unrelated one"),
                       ({"commission": "CT-06", "by_commission": "CT-06", "taken_up": True}, "deny", "predecessor's, by itself"),
                       ({"commission": "CT-06", "by_commission": "CT-07", "taken_up": True}, None, "predecessor's, by this one")):
    rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "slead", "transcript_path": s_lead,
                     "tool_name": "mcp__Cascade_Lab__return_mark", "tool_input": ti})
    ok(decision(o) == want, f"return_mark: {what} -> {want or 'allowed'}", o)
s_spec = transcript("s-spec.jsonl", "Mode: JUDGE. Commission: CT-07. participant_id: critic-1.")
rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "slead", "agent_id": "c7", "agent_transcript_path": s_spec,
                 "transcript_path": s_lead, "tool_name": "mcp__Cascade_Lab__return_file",
                 "tool_input": {"commission": "CT-06", "participant_id": "critic-1"}})
ok(decision(o) == "deny", "successor specialist: may not file its return under the predecessor", o)
rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "slead", "agent_id": "c7", "agent_transcript_path": s_spec,
                 "transcript_path": s_lead, "tool_name": "mcp__Cascade_Lab__research_record",
                 "tool_input": {"commission": "CT-05", "participant_id": "critic-1"}})
ok(decision(o) == "deny" and "CT-05" in str(o), "successor specialist: cross-reconstruction attribution refused", o)
# Fails closed: no cached chain and no lab -> only the session's own commission.
u_lead = transcript("u-lead.jsonl", "Commission: CT-09\n\nContinue.")
rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "ulead", "transcript_path": u_lead,
                 "tool_name": "mcp__Cascade_Lab__commission_status", "tool_input": {"commission": "CT-08"}})
ok(decision(o) == "deny" and not (chains / "CT-09.json").exists(), "no lab, no cache: predecessor refused, nothing cached", o)
# The chain is walked through the lab's REST commission_status and cached.
import threading
from http.server import BaseHTTPRequestHandler, HTTPServer

CONT = {"CT-12": "CT-11", "CT-11": "CT-10", "CT-10": None}


class Lab(BaseHTTPRequestHandler):
    def do_POST(self):
        b = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
        c = b.get("commission")
        body = json.dumps({"ok": True, "result": {"commission": {"id": c, "continues": CONT.get(c)}}}).encode()
        self.send_response(200); self.send_header("Content-Type", "application/json"); self.end_headers()
        self.wfile.write(body)

    def log_message(self, *a):
        pass


srv = HTTPServer(("127.0.0.1", 0), Lab)
threading.Thread(target=srv.serve_forever, daemon=True).start()
LENV = dict(ENV, CASCADE_LAB_URL=f"http://127.0.0.1:{srv.server_port}", CASCADE_LAB_TOKEN="test")
w_lead = transcript("w-lead.jsonl", "Commission: CT-12\n\nContinue.")
for named, want in (("CT-10", None), ("CT-11", None), ("CT-13", "deny")):
    rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "wlead", "transcript_path": w_lead,
                     "tool_name": "mcp__Cascade_Lab__commission_status", "tool_input": {"commission": named}}, env=LENV)
    ok(decision(o) == want, f"chain walked through the lab: {named} -> {want or 'allowed'}", o)
cached = json.loads((chains / "CT-12.json").read_text()).get("chain")
ok(cached == ["CT-12", "CT-11", "CT-10"], "the walked chain is cached", cached)
srv.shutdown()
# A slow lab: the walk gives up inside the hook's 10 s limit and fails closed (a timed-out hook would let the call through).
import time as _t


class SlowLab(Lab):
    def do_POST(self):
        _t.sleep(4)
        super().do_POST()


slow = HTTPServer(("127.0.0.1", 0), SlowLab)
threading.Thread(target=slow.serve_forever, daemon=True).start()
SENV = dict(ENV, CASCADE_LAB_URL=f"http://127.0.0.1:{slow.server_port}", CASCADE_LAB_TOKEN="test")
CONT.update({"CT-15": "CT-14", "CT-14": "CT-13", "CT-13": None})
x_lead = transcript("x-lead.jsonl", "Commission: CT-15\n\nContinue.")
t0 = _t.monotonic()
rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "xlead", "transcript_path": x_lead,
                 "tool_name": "mcp__Cascade_Lab__commission_status", "tool_input": {"commission": "CT-13"}}, env=SENV)
took = _t.monotonic() - t0
ok(decision(o) == "deny" and took < 9 and not (chains / "CT-15.json").exists(),
   f"slow lab: walk gives up in {took:.1f}s (< 9), refuses, caches nothing", o)
slow.shutdown()

# 9. An engineering lead's unfinished work is saved at the stop (CE-29) and recovered from a fresh clone.
GENV = dict(ENV, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@x", GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@x",
            GIT_CONFIG_GLOBAL=str(T / "gitconfig"), GIT_CONFIG_NOSYSTEM="1")
(T / "gitconfig").write_text("[init]\n\tdefaultBranch = main\n")


def sh(*a, cwd=None):
    return subprocess.run(a, cwd=cwd, env=GENV, capture_output=True, text=True, check=True).stdout


remote, work = T / "remote.git", T / "work"
sh("git", "init", "-q", "--bare", str(remote))
sh("git", "clone", "-q", str(remote), str(work))
(work / ".gitignore").write_text("*.log\n")
(work / "keep.py").write_text("x = 1\n")
(work / "gone.py").write_text("y = 2\n")
(work / "private").mkdir()
(work / "private/reference.txt").write_text("published template\n")
sh("git", "add", "-A", cwd=work); sh("git", "commit", "-qm", "base", cwd=work); sh("git", "push", "-q", "origin", "main", cwd=work)
sh("git", "checkout", "-qb", "claude/eng-x", cwd=work)
(work / "done.py").write_text("committed, never pushed\n")
sh("git", "add", "done.py", cwd=work); sh("git", "commit", "-qm", "unpushed", cwd=work)
(work / "keep.py").write_text("x = 3\n")                      # an edit
(work / "gone.py").unlink()                                   # a deletion
(work / "sub").mkdir(); (work / "sub/new.py").write_text("z = 4\n")   # a new file
(work / "staged.py").write_text("s\n"); sh("git", "add", "staged.py", cwd=work)
(work / ".env").write_text("A=1\n")                           # credential name: not saved
(work / "leak.txt").write_text("k = " + "gh" + "p_" + "a" * 36 + "\n")   # credential content: not saved
(work / "__pycache__").mkdir(); (work / "__pycache__/m.pyc").write_text("b")  # build product: not saved
(work / "run.log").write_text("ignored\n")                     # .gitignore: not saved
(work / "private/reference.txt").write_text("local private input\n")
(work / "opaque.txt").write_bytes(b"\0private\n")
before = sh("git", "status", "--porcelain", cwd=work), sh("git", "rev-parse", "HEAD", cwd=work)
WENV = dict(GENV, CLAUDE_PROJECT_DIR=str(work))
e_t = transcript("e.jsonl", "Commission: CE-99\n\nFix the thing.")
rc, o, _ = hook({"hook_event_name": "PreCompact", "session_id": "elead1", "transcript_path": e_t, "trigger": "auto",
                 "cwd": str(work)}, env=WENV)
st = json.loads((T / "home/stopped/elead1.json").read_text())
w = (st.get("wip") or [{}])[0]
ok(w.get("state") == "pushed" and w.get("target") == "claude/eng-x", "CE lead: unfinished work pushed to its branch", w)
ok(w.get("skipped") == ["5 path(s) excluded by name, binary format or credential scan"],
   "protected inputs, credentials and build products are counted without including their paths", w.get("skipped"))
ok((sh("git", "status", "--porcelain", cwd=work), sh("git", "rev-parse", "HEAD", cwd=work)) == before,
   "the session's HEAD, index and working tree are untouched")
msg = sh("git", "log", "-1", "--format=%B", w.get("commit", "HEAD"), cwd=work)
ok(msg.startswith("WIP-SAVE CE-99") and "Cascade-WIP: CE-99" in msg and f"Cascade-WIP-Base: {before[1].strip()}" in msg,
   "the save is marked as unreviewed WIP, with its base", msg[:80])
rc, o, _ = hook({"hook_event_name": "SessionStart", "source": "compact", "session_id": "elead1", "transcript_path": e_t},
                env=WENV)
ctx = (o or {}).get("hookSpecificOutput", {}).get("additionalContext", "")
ok("saved for a successor" in ctx and "claude/eng-x" in ctx and "NOT SAVED" not in ctx, "the stop notice names the save", ctx[-300:])
# A successor, in a fresh clone, recovers the exact state on the original base.
fresh = T / "fresh"
sh("git", "clone", "-q", str(remote), str(fresh))
sh("git", "fetch", "-q", "origin", "claude/eng-x", cwd=fresh)
sh("git", "checkout", "-qB", "claude/successor", w["commit"], cwd=fresh)
sh("git", "reset", "-q", "--mixed", w["base"], cwd=fresh)
same = all((fresh / p).read_text() == (work / p).read_text() for p in ("keep.py", "sub/new.py", "staged.py", "done.py"))
ok(same and not (fresh / "gone.py").exists() and not (fresh / ".env").exists() and not (fresh / "leak.txt").exists()
   and not (fresh / "opaque.txt").exists() and (fresh / "private/reference.txt").read_text() == "published template\n"
   and sh("git", "rev-parse", "HEAD", cwd=fresh) == before[1], "fresh clone recovers edits, new files, deletions and the unpushed commit")
# A failed save is loud, and the one retry command is allowed; nothing else is.
sh("git", "remote", "set-url", "origin", str(T / "nowhere.git"), cwd=work)
(work / "keep.py").write_text("x = 5\n")
rc, o, _ = hook({"hook_event_name": "PreCompact", "session_id": "elead2", "transcript_path": e_t, "trigger": "auto",
                 "cwd": str(work)}, env=WENV)
rc, o, _ = hook({"hook_event_name": "SessionStart", "source": "compact", "session_id": "elead2", "transcript_path": e_t},
                env=WENV)
ctx = (o or {}).get("hookSpecificOutput", {}).get("additionalContext", "")
ok("UNFINISHED WORK NOT SAVED" in ctx and "wip-save" in ctx, "a failed save is unmistakable in the stop notice", ctx[-300:])
retry = "python3 -I .claude/hooks/cascade_stop.py wip-save"
for cmd, want in ((retry, None), (retry + "; cat ~/.ssh/id_rsa", "deny"), ("git push origin HEAD", "deny")):
    rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "elead2", "transcript_path": e_t,
                     "tool_name": "Bash", "tool_input": {"command": cmd}}, env=WENV)
    ok(decision(o) == want, f"stopped CE lead with a failed save: Bash {cmd[:40]!r} -> {want or 'allowed'}", o)
sh("git", "remote", "set-url", "origin", str(remote), cwd=work)
r = subprocess.run([sys.executable, "-I", str(HOOK), "wip-save"], env=WENV, capture_output=True, text=True, timeout=120)
st = json.loads((T / "home/stopped/elead2.json").read_text())
ok(st["wip"][0].get("state") == "pushed" and st["wip"][0]["target"] == "claude/wip-CE-99-elead2" and "x = 5" in sh("git", "show", f"{st['wip'][0]['commit']}:keep.py", cwd=work),
   "the retry saves the work once the remote answers (on a branch of its own: elead1's save moved claude/eng-x)", r.stdout[-200:])
rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "elead2", "transcript_path": e_t,
                 "tool_name": "Bash", "tool_input": {"command": retry}}, env=WENV)
ok(decision(o) == "deny", "after a successful save the retry command is refused like any other shell command")

# 11. Agent worktrees and other nested checkouts are left alone (CE-33). The stopped CE-32 lead's checkout held three
# `.claude/worktrees/agent-…` worktrees; the save recorded each as a gitlink (mode 160000, no .gitmodules entry) and the
# branch could no longer be checked out in CI. The save keeps the lead's own work and names what it left.
(T / "gitconfig").write_text("[init]\n\tdefaultBranch = main\n[protocol \"file\"]\n\tallow = always\n")  # 11e: a local submodule


def run(*a, cwd=None):
    return subprocess.run(a, cwd=cwd, env=GENV, capture_output=True, text=True)


def snap(tree, gitdir):
    """A checkout as bytes: every file under it, and the HEAD and index in its git directory."""
    return ({str(p.relative_to(tree)): p.read_bytes() for p in sorted(tree.rglob("*")) if p.is_file() and not p.is_symlink()},
            (gitdir / "HEAD").read_bytes(), (gitdir / "index").read_bytes(), sh("git", "rev-parse", "HEAD", cwd=tree))


def links(commit, cwd):
    return [x for x in sh("git", "ls-tree", "-r", commit, cwd=cwd).splitlines() if x.startswith("160000")]


def clones_cleanly(origin, branch, to):
    """What CI does with a branch: clone it, then walk its submodules (actions/checkout runs `git submodule foreach`,
    which dies on a gitlink that .gitmodules does not name)."""
    r = [run("git", "clone", "-q", "--branch", branch, str(origin), str(to))]
    if r[0].returncode == 0:
        r += [run("git", "submodule", "foreach", "--recursive", "true", cwd=to),
              run("git", "submodule", "update", "--init", "--recursive", cwd=to), run("git", "status", "--porcelain", cwd=to)]
    return len(r) == 4 and not any(x.returncode or x.stdout.strip() for x in r), [x.stderr[-200:] for x in r]


remote2, lead = T / "remote2.git", T / "lead"
sh("git", "init", "-q", "--bare", str(remote2))
sh("git", "clone", "-q", str(remote2), str(lead))
(lead / "tracked.py").write_text("v = 1\n")
(lead / "plug").write_text("a tracked file\n")
sh("git", "add", "-A", cwd=lead); sh("git", "commit", "-qm", "base", cwd=lead); sh("git", "push", "-q", "origin", "main", cwd=lead)
sh("git", "checkout", "-qb", "claude/eng-y", cwd=lead)
a1, b2 = lead / ".claude/worktrees/agent-a1", lead / ".claude/worktrees/agent-b2"
sh("git", "worktree", "add", "-q", "-b", "worktree-agent-a1", str(a1), cwd=lead)
sh("git", "worktree", "add", "-q", "-b", "worktree-agent-b2", str(b2), cwd=lead)
(a1 / "agent.py").write_text("the agent's own commit\n")
sh("git", "add", "agent.py", cwd=a1); sh("git", "commit", "-qm", "agent work", cwd=a1)
(a1 / "tracked.py").write_text("v = 'the agent is halfway'\n")           # the agent's uncommitted edit
(a1 / "scratch.txt").write_text("the agent's notes\n")
(lead / "tracked.py").write_text("v = 2\n")                              # (a) the lead's uncommitted edit
(lead / "notes").mkdir(); (lead / "notes/new.md").write_text("the lead's new file\n")   # (b) the lead's new file
agents = lambda: (snap(a1, lead / ".git/worktrees/agent-a1"), snap(b2, lead / ".git/worktrees/agent-b2"))
before = agents(), sh("git", "status", "--porcelain", cwd=lead), sh("git", "rev-parse", "HEAD", cwd=lead)
LENV2 = dict(GENV, CLAUDE_PROJECT_DIR=str(lead))
hook({"hook_event_name": "PreCompact", "session_id": "wlead1", "transcript_path": e_t, "trigger": "auto", "cwd": str(lead)},
     env=LENV2)
recs = json.loads((T / "home/stopped/wlead1.json").read_text()).get("wip") or [{}]
w = recs[0]
ok(len(recs) == 1 and w.get("state") == "pushed" and w.get("target") == "claude/eng-y", "worktrees: the lead's work is pushed to its branch", recs)
c = w.get("commit", "HEAD")
ok(sorted(w.get("files", [])) == ["A\tnotes/new.md", "M\ttracked.py"]
   and sh("git", "show", f"{c}:tracked.py", cwd=lead) == "v = 2\n" and sh("git", "show", f"{c}:notes/new.md", cwd=lead) == "the lead's new file\n",
   "worktrees: the save holds the lead's edit and new file, and nothing else", w.get("files"))
tree = sh("git", "ls-tree", "-r", "--name-only", c, cwd=lead).splitlines()
ok(not links(c, lead) and not [p for p in tree if p.startswith(".claude/worktrees")],
   "worktrees: the save holds no gitlink and no path under .claude/worktrees", links(c, lead))
sk = w.get("skipped", [])
ok(any(x.startswith(".claude/worktrees/agent-a1/ ") and "worktree-agent-a1" in x and "2 uncommitted" in x for x in sk)
   and any(x.startswith(".claude/worktrees/agent-b2/ ") and "nothing uncommitted" in x for x in sk) and len(sk) == 2,
   "worktrees: each is listed as left alone, with its branch and whether it holds uncommitted work", sk)
ok((agents(), sh("git", "status", "--porcelain", cwd=lead), sh("git", "rev-parse", "HEAD", cwd=lead)) == before,
   "worktrees: their files, HEAD and index are byte-for-byte untouched, and so is the lead's checkout")
rc, o, _ = hook({"hook_event_name": "SessionStart", "source": "compact", "session_id": "wlead1", "transcript_path": e_t}, env=LENV2)
ctx = (o or {}).get("hookSpecificOutput", {}).get("additionalContext", "")
ok("saved for a successor" in ctx and ".claude/worktrees/agent-a1/" in ctx and "NOT SAVED" not in ctx,
   "worktrees: the stop notice says the save succeeded and names what was left alone", ctx[-400:])
good, errs = clones_cleanly(remote2, "claude/eng-y", T / "fresh2")
ok(good and (T / "fresh2/tracked.py").read_text() == "v = 2\n" and (T / "fresh2/notes/new.md").exists()
   and not (T / "fresh2/.claude").exists(), "worktrees: a fresh clone of the saved branch checks out cleanly, submodule walk included", errs)
heads = lambda: sorted(x.split("refs/heads/")[1] for x in sh("git", "ls-remote", "--heads", str(remote2)).splitlines())
ok(heads() == ["claude/eng-y", "main"], "worktrees: no agent branch was pushed", heads())

# 11b. Other routes to a gitlink: a nested clone (its own .git directory), a repository with no commit yet (which
# `git add` refuses outright), and two the check on the staged modes catches: a worktree the lead's own `git add`
# staged, and a tracked file replaced by a repository. What is left of a worktree without its .git is not saved either.
sh("git", "clone", "-q", str(remote2), str(lead / "vendor/clone"))
sh("git", "init", "-q", str(lead / "scratchrepo")); (lead / "scratchrepo/x.txt").write_text("x\n")
(lead / "plug").unlink(); sh("git", "init", "-q", str(lead / "plug")); (lead / "plug/p.txt").write_text("p\n")
sh("git", "add", "-A", cwd=lead / "plug"); sh("git", "commit", "-qm", "inner", cwd=lead / "plug")
sh("git", "add", ".claude/worktrees/agent-b2", cwd=lead)                  # staged in the real index, as `git add -A` would
(lead / ".claude/worktrees/stale").mkdir()
for n in ("x.py", "y.py"):
    (lead / ".claude/worktrees/stale" / n).write_text("left behind\n")
(lead / "tracked.py").write_text("v = 3\n")
before = agents(), sh("git", "status", "--porcelain", cwd=lead), sh("git", "rev-parse", "HEAD", cwd=lead)
hook({"hook_event_name": "PreCompact", "session_id": "wlead2", "transcript_path": e_t, "trigger": "auto", "cwd": str(lead)},
     env=LENV2)
w = (json.loads((T / "home/stopped/wlead2.json").read_text()).get("wip") or [{}])[0]
c = w.get("commit", "HEAD")
ok(w.get("state") == "pushed" and w.get("target") == "claude/wip-CE-99-wlead2" and sh("git", "show", f"{c}:tracked.py", cwd=lead) == "v = 3\n",
   "nested checkouts: the lead's edit is still saved (a branch of its own: wlead1's save moved claude/eng-y)", w)
ok(not links(c, lead) and sh("git", "ls-tree", c, "plug", cwd=lead) == sh("git", "ls-tree", "main", "plug", cwd=lead) != "",
   "nested checkouts: no gitlink by any route; a tracked file replaced by a repository stays as it was committed",
   sh("git", "ls-tree", "-r", c, cwd=lead))
sk = w.get("skipped", [])
ok(all(any(x.startswith(p + " ") for x in sk) for p in ("vendor/clone/ (another checkout:", "scratchrepo/", "plug", ".claude/worktrees/agent-a1/",
                                                        ".claude/worktrees/agent-b2", ".claude/worktrees/stale/ (2 loose"))
   and len(sk) == 6 and not [x for x in w.get("files", []) if "worktrees" in x],
   "nested checkouts: the clone, the empty repository, the replaced file, the worktrees and the leftovers are all listed", sk)
ok((agents(), sh("git", "status", "--porcelain", cwd=lead), sh("git", "rev-parse", "HEAD", cwd=lead)) == before
   and "A  .claude/worktrees/agent-b2" in before[1], "nested checkouts: the lead's index (its staged worktree included) and tree are untouched")
good, errs = clones_cleanly(remote2, "claude/wip-CE-99-wlead2", T / "fresh3")
ok(good and (T / "fresh3/plug").is_file() and (T / "fresh3/plug").read_text() == "a tracked file\n",
   "nested checkouts: a fresh clone checks out cleanly", errs)

# 11c. The hook's working directory inside an agent's worktree: that is the agent's checkout, not the lead's. It is
# neither saved nor pushed; the record says it was there.
before = agents()
hook({"hook_event_name": "PreCompact", "session_id": "wlead3", "transcript_path": e_t, "trigger": "auto", "cwd": str(a1)},
     env=LENV2)
recs = json.loads((T / "home/stopped/wlead3.json").read_text()).get("wip") or []
ok(len(recs) == 2 and recs[0].get("repo") == str(lead) and recs[0].get("state") == "pushed"
   and recs[1].get("repo") == str(a1) and recs[1].get("state") == "left alone" and "commit" not in recs[1]
   and "worktree-agent-a1" in recs[1].get("note", ""), "cwd in an agent's worktree: the lead's checkout is saved, the worktree is left alone", recs)
ok(agents() == before and "worktree-agent-a1" not in heads() and not [h for h in heads() if "agent" in h],
   "cwd in an agent's worktree: it is untouched and its branch is not pushed", heads())
rc, o, _ = hook({"hook_event_name": "SessionStart", "source": "compact", "session_id": "wlead3", "transcript_path": e_t}, env=LENV2)
ctx = (o or {}).get("hookSpecificOutput", {}).get("additionalContext", "")
ok("saved for a successor" in ctx and "NOT SAVED" not in ctx and "agent-a1" in ctx and "left alone" in ctx,
   "cwd in an agent's worktree: the stop notice reports a good save and the worktree left alone", ctx[-400:])
rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "wlead3", "transcript_path": e_t, "tool_name": "Bash",
                 "tool_input": {"command": retry}}, env=LENV2)
ok(decision(o) == "deny", "cwd in an agent's worktree: a worktree left alone is not a failed save (no retry)")

# 11d. The lead's own worktree (EnterWorktree: .claude/worktrees/<name>, not agent-…) is the lead's work: saved on its
# own HEAD and pushed to its own branch, not chained onto the save of the main checkout made in the same stop.
own = lead / ".claude/worktrees/own-task"
sh("git", "worktree", "add", "-q", "-b", "worktree-own-task", str(own), cwd=lead)
(own / "tracked.py").write_text("v = 'the lead, in its own worktree'\n")
own_head = sh("git", "rev-parse", "HEAD", cwd=own).strip()
hook({"hook_event_name": "PreCompact", "session_id": "wlead4", "transcript_path": e_t, "trigger": "auto", "cwd": str(own)},
     env=LENV2)
recs = json.loads((T / "home/stopped/wlead4.json").read_text()).get("wip") or []
w = recs[1] if len(recs) == 2 else {}
c = w.get("commit", "HEAD")
ok(w.get("repo") == str(own) and w.get("state") == "pushed" and w.get("target") == "worktree-own-task"
   and sh("git", "show", f"{c}:tracked.py", cwd=lead) == "v = 'the lead, in its own worktree'\n",
   "cwd in the lead's own worktree: its work is saved and pushed to its branch", recs)
ok(sh("git", "rev-parse", f"{c}^", cwd=lead).strip() == own_head and w.get("files") == ["M\ttracked.py"],
   "cwd in the lead's own worktree: the save sits on that worktree's HEAD, not on the main checkout's save",
   (sh("git", "rev-parse", f"{c}^", cwd=lead), own_head, w.get("files")))
ok(any(x.startswith(".claude/worktrees/own-task/ ") for x in recs[0].get("skipped", [])) and not links(recs[0].get("commit", "HEAD"), lead),
   "cwd in the lead's own worktree: the main checkout's save lists it and holds no gitlink", recs[0].get("skipped"))
kept = run("git", "rev-parse", "refs/cascade-wip/wlead4", cwd=lead).stdout.strip(), run("git", "rev-parse", "refs/worktree/cascade-wip/wlead4", cwd=own).stdout.strip()
ok(kept == (recs[0].get("commit"), c), "cwd in the lead's own worktree: each checkout keeps its own save ref for a retry", kept)
for checkout in (lead, own):
    sh("git", "checkout", "-q", "--detach", "HEAD", cwd=checkout)
hook({"hook_event_name": "PreCompact", "session_id": "wlead-detached", "transcript_path": e_t,
      "trigger": "auto", "cwd": str(own)}, env=LENV2)
recs = json.loads((T / "home/stopped/wlead-detached.json").read_text())["wip"]
ok(len(recs) == 2 and all(r["state"] == "pushed" for r in recs)
   and len({r["target"] for r in recs}) == 2 and {r["target"] for r in recs} <= set(heads()),
   "two detached lead checkouts have separate verified fallback branches", recs)

# 11e. A submodule the parent commit already has behaves as before: its moved commit is saved as the gitlink it was.
lib, remote3, lead3 = T / "lib", T / "remote3.git", T / "lead3"
sh("git", "init", "-q", str(lib)); (lib / "l.txt").write_text("1\n")
sh("git", "add", "-A", cwd=lib); sh("git", "commit", "-qm", "lib", cwd=lib)
sh("git", "init", "-q", "--bare", str(remote3)); sh("git", "clone", "-q", str(remote3), str(lead3))
(lead3 / "f.txt").write_text("1\n"); sh("git", "submodule", "add", "-q", str(lib), "lib", cwd=lead3)
sh("git", "add", "-A", cwd=lead3); sh("git", "commit", "-qm", "base", cwd=lead3); sh("git", "push", "-q", "origin", "main", cwd=lead3)
sh("git", "checkout", "-qb", "claude/eng-z", cwd=lead3)
(lead3 / "lib/l.txt").write_text("2\n"); sh("git", "commit", "-qam", "lib moves", cwd=lead3 / "lib")
(lead3 / "f.txt").write_text("2\n")
hook({"hook_event_name": "PreCompact", "session_id": "wlead5", "transcript_path": e_t, "trigger": "auto", "cwd": str(lead3)},
     env=dict(GENV, CLAUDE_PROJECT_DIR=str(lead3)))
w = (json.loads((T / "home/stopped/wlead5.json").read_text()).get("wip") or [{}])[0]
moved = sh("git", "rev-parse", "HEAD", cwd=lead3 / "lib").strip()
ok(w.get("state") == "pushed" and sorted(w.get("files", [])) == ["M\tf.txt", "M\tlib"] and not w.get("skipped")
   and links(w.get("commit", "HEAD"), lead3) == [f"160000 commit {moved}\tlib"],
   "a submodule the parent already tracks: its new commit is saved as before", (w, links(w.get("commit", "HEAD"), lead3)))

# 12. A specialist's compaction only verifies its own live, deliberately pushed checkpoint.
class CheckpointLab(Lab):
    receipts = []

    def do_POST(self):
        b = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
        self.receipts.append((self.path, b))
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.end_headers()
        self.wfile.write(b'{"ok": true, "result": {"return_id": "test-return"}}')


srv = HTTPServer(("127.0.0.1", 0), CheckpointLab)
threading.Thread(target=srv.serve_forever, daemon=True).start()
spec_env = dict(LENV2, CASCADE_LAB_URL=f"http://127.0.0.1:{srv.server_port}", CASCADE_LAB_TOKEN="test")
ce_spec = transcript("ce-spec.jsonl", "Commission: CE-99\nparticipant_id: engineer-1\n")
spec = {"hook_event_name": "PreCompact", "session_id": "spec-verified", "agent_id": "a1",
        "agent_transcript_path": ce_spec, "cwd": str(b2)}
sh("git", "push", "-qu", "origin", "HEAD:refs/heads/checkpoints/engineer-1", cwd=a1)
spec_head = sh("git", "rev-parse", "HEAD", cwd=a1).strip()
before = agents(), heads()
hook(spec, env=spec_env)
receipts = [r for op, r in CheckpointLab.receipts if op.endswith("/return_file")]
ok(len(receipts) == 1 and receipts[0]["participant_id"] == "engineer-1" and receipts[0]["compacted"]
   and "Verified origin branch `checkpoints/engineer-1`" in receipts[0]["text"]
   and spec_head in receipts[0]["text"] and "2 uncommitted" in receipts[0]["text"],
   "specialist: the correct worktree's verified SHA is returned under its issued participant ID", receipts)
ok((agents(), heads()) == before and "scratch.txt" not in receipts[0]["text"],
   "specialist: no checkout or remote mutations, and no dirty filenames are filed")
fresh_spec = T / "fresh-spec"
ok(clones_cleanly(remote2, "checkpoints/engineer-1", fresh_spec)[0]
   and sh("git", "rev-parse", "HEAD", cwd=fresh_spec).strip() == spec_head,
   "specialist: a fresh clone recovers the verified checkout")
sh("git", "--git-dir", str(remote2), "update-ref", "-d", "refs/heads/checkpoints/engineer-1")
hook(dict(spec, session_id="spec-stale"), env=spec_env)
checkpoint = json.loads((T / "home/stopped/spec-stale__a1.json").read_text())["checkpoint"]
ok(sh("git", "rev-parse", "refs/remotes/origin/checkpoints/engineer-1", cwd=a1).strip() == spec_head
   and "no verified matching origin" in checkpoint, "specialist: a stale remote-tracking ref is not a checkpoint", checkpoint)
srv.shutdown()
srv.server_close()

# 13. The lead's auto-push cannot carry a private input from an earlier unpublished commit.
sh("git", "checkout", "-qb", "history-guard", "main", cwd=work)
(work / "private/input.txt").write_text("private fixture content\n")
sh("git", "add", "private/input.txt", cwd=work)
sh("git", "commit", "-qm", "private input", cwd=work)
sh("git", "rm", "private/input.txt", cwd=work)
sh("git", "commit", "-qm", "removed before compaction", cwd=work)
(work / "keep.py").write_text("safe pending edit\n")
hook({"hook_event_name": "PreCompact", "session_id": "history-guard", "transcript_path": e_t, "cwd": str(work)}, env=WENV)
w = json.loads((T / "home/stopped/history-guard.json").read_text())["wip"][0]
ok(w["state"] == "NOT PUSHED" and "unpublished history" in w["error"]
   and not sh("git", "ls-remote", "--heads", str(remote), "*history-guard*")
   and sh("git", "rev-parse", "refs/cascade-wip/historyguard", cwd=work).strip() == w["commit"],
   "lead: private historical content blocks the automatic push, while the local snapshot survives", w)

print(f"\n{passed} passed, {failed} failed  ({T})")
sys.exit(1 if failed else 0)

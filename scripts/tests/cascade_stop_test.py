"""The compaction stop hook (.claude/hooks/cascade_stop.py), driven with hook inputs as Claude Code sends them.
    python3 scripts/tests/cascade_stop_test.py
No lab is contacted (CASCADE_LAB_URL unset): markers, notices and the guard are what is tested here.
"""
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HOOK = Path(__file__).resolve().parents[2] / ".claude/hooks/cascade_stop.py"
T = Path(tempfile.mkdtemp(prefix="cascade-stop-test-"))
ENV = {k: v for k, v in os.environ.items() if k not in ("CASCADE_LAB_URL", "CASCADE_LAB_TOKEN", "CASCADE_COMMISSION")}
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
ok("CASCADE STOP" in ctx and "handoff_post" in ctx and "NOT filed to the lab" in ctx, "compact notice injected", ctx[:200])
for tool, want in (("Bash", "deny"), ("Edit", "deny"), ("Agent", "deny"), ("mcp__Cascade_Lab__bank_draw", "deny"),
                   ("mcp__Cascade_Lab__lean_check", "deny"), ("mcp__Cascade_Lab__workspace_publish", "deny"),
                   ("Read", None), ("Grep", None), ("ToolSearch", None), ("TaskOutput", None), ("SendUserMessage", None),
                   ("mcp__Cascade_Lab__handoff_post", None), ("mcp__Cascade_Lab__return_file", None),
                   ("mcp__Cascade_Lab__commission_status", None)):
    rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "lead1", "transcript_path": lead_t, "tool_name": tool})
    ok(decision(o) == want, f"stopped lead: {tool} {'refused' if want else 'allowed'}", o)
rc, o, _ = hook({"hook_event_name": "PreToolUse", "session_id": "lead1", "transcript_path": lead_t, "tool_name": "Bash"})
ok("CASCADE STOP" in o["hookSpecificOutput"]["permissionDecisionReason"], "the refusal names the stop condition")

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
rc, o, _ = hook({"hook_event_name": "UserPromptSubmit", "session_id": "fp2", "prompt": "Fix the deploy script."})
ok(o is None, "a prompt without a commission line: nothing")
print(f"\n{passed} passed, {failed} failed  ({T})")
sys.exit(1 if failed else 0)

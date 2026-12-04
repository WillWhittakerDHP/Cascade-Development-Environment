#!/usr/bin/env python3
"""PreToolUse guard for lead-investigator sessions (wired in the investigator personas' frontmatter).

Refuses Edit/Write/NotebookEdit on the locked foundation and on the investigator's own rules.  This guard covers the
file-editing tools only; a shell command can still write anywhere.  Server-side enforcement is the engineer's job
(see COMMISSIONS/ENG-INVESTIGATOR-ENFORCEMENT.md).  Exit code 2 blocks the call and shows stderr to the agent.
"""
import json, os, sys

PROTECTED = (".claude/", "GUIDANCE/", "sources/", "CascadeRuntime/", "CLAUDE.md", "AGENTS.md", "VERSIONS.json")

try:
    call = json.load(sys.stdin)
except Exception:  # noqa: BLE001 — an unreadable hook payload must not block work
    sys.exit(0)
inp = call.get("tool_input") or {}
path = inp.get("file_path") or inp.get("notebook_path") or ""
if not path:
    sys.exit(0)
root = os.path.realpath(os.environ.get("CLAUDE_PROJECT_DIR") or call.get("cwd") or ".")
rel = os.path.relpath(os.path.realpath(path), root)
if rel.startswith(".."):
    sys.exit(0)
for p in PROTECTED:
    if rel == p.rstrip("/") or rel.startswith(p if p.endswith("/") else p + "\0"):
        print(f"Refused: {rel} is locked for lead investigators ({p}). The adopted foundation and the investigator's own "
              "rules are not edited from an investigation. If it is wrong, report it to Will with the reason and a "
              "minimal witness.", file=sys.stderr)
        sys.exit(2)
sys.exit(0)

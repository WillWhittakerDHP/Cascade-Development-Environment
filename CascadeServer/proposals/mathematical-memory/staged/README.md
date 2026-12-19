# Staged destination instructions (not live)

These are the investigator, specialist, commissioning-companion and entry-point instructions for the destination in [DESIGN.md](../DESIGN.md). They are reviewed drafts, approved in direction by Will on 17 December 2026 ([DECISIONS.md](../DECISIONS.md), decision 6). **Nothing reads them.** Current investigators and specialists keep using the live files until the switch.

They describe mechanisms that don't exist yet. Each file names its missing mechanisms in one `needs:` comment. A line that points to `EXISTING_MATHEMATICS.md` relies on what that file's comment names. CE-39 revises them against what it actually builds, and they are activated at the switch (CE-40), together with the freeze.

## Why the names differ from the live paths

A `.claude/` directory or a `CLAUDE.md` anywhere in the repository can be loaded by Claude Code, and that would activate these drafts. So `.claude/` is staged as `dot-claude/`, and the three root entry points are staged as `*.staged.md`. Relative links inside the files are written for their live paths, so they resolve only after activation.

## Base

The drafts were written on `main` at `ab52d6f2` with CE-36's pending guidance applied (PR #462, branch `claude/ce36-guidance` at `55ca07f4`, which carries #459). [CHANGES.patch](CHANGES.patch) is the diff against that base, which is the readable way to review them. PRs #460 and #462 have since merged. Reconcile these drafts with the live files, including #475's tool discovery changes, before activation.

The continuous-consolidation amendments of 17 December ([DECISIONS.md](../DECISIONS.md#continuous-consolidation-settled-later-on-17-december), decisions 17–20) were made to these drafts afterwards. They cover the Lexicographer's charter and opening leads, the Architect's opening leads, the Archivist's assignment-bound use of `existing`, the existing-mathematics page, Phase C, and pattern search in place of a Loogle self-index. `CHANGES.patch` predates them, and their own pull request shows them as a diff. CE-39 regenerates `CHANGES.patch` when it revises the drafts against what was built. The later amendments (decisions 29–37: direction of reference, relationships recorded once, the Library, `Wanted` discharge) and the orientation amendments (decisions 22–28: the landscape in the phase skills, the companion notes, Phase C and the specialist directory, and `existing` named as a tool) were made the same way.

The coherence amendments (decisions 38–41) are also in these files. Use the drafts themselves as the reference until CE-39 regenerates the patch. Test the actual tool lists and permissions in fresh sessions, including a companion session and the Architect and Lexicographer dispatches. Verify the Archivist's coverage markers against the server. Keep Phase D dispatch deferred pending Will's decision.

The edition and automatic-migration amendments (decisions 42–67) were made to these drafts in the same way. They touch the Phase A, B and C skills (automatic dispatch of the Migration Assistant, the `Cascade` namespace, the transition gate), `GUIDANCE/PHASE_C.md` (the comparison against the last edition), the migration runbook (the comparison engine, Routines 8 and 9) and the Migration Assistant's definition (ASSESS and EDITION). CE-39 activates the dispatch arrangements only after demonstrating them, and CE-41 activates the edition routines when Will activates the edition arrangements. Decisions 68–74 then routed residual questions by kind: the Lexicographer, Formalizer, Critic and Architect definitions take routed questions, and the Migration Assistant's definition was repaired (description, tools, authority before and after activation, per-request returns).

Decisions 75–80 refine recovery, attribution, restricted readings and delivery. CE-39 verifies the staged assumptions against the implemented tools and removes superseded procedures. Automatic routes require a producer. The Architect remains available directly. Deferral cannot block a turn.

## Activation

At the switch, copy each staged file to its live path (table below), reconcile it with any later change to the live file, check links, and remove this directory. The account-level phase A and B skills are stubs that read the repository copies (Owner, 19 Dec 2026), so nothing outside the repository changes at the switch.

| Live path | Staged as |
|---|---|
| `.claude/agents/cascade-architect.md` | `dot-claude/agents/cascade-architect.md` |
| `.claude/agents/cascade-archivist.md` | `dot-claude/agents/cascade-archivist.md` |
| `.claude/agents/cascade-banker.md` | `dot-claude/agents/cascade-banker.md` |
| `.claude/agents/cascade-critic.md` | `dot-claude/agents/cascade-critic.md` |
| `.claude/agents/cascade-formalizer.md` | `dot-claude/agents/cascade-formalizer.md` |
| `.claude/agents/cascade-lexicographer.md` | `dot-claude/agents/cascade-lexicographer.md` |
| `.claude/agents/cascade-librarian.md` | `dot-claude/agents/cascade-librarian.md` |
| `.claude/agents/cascade-migration-assistant.md` | `dot-claude/agents/cascade-migration-assistant.md` |
| `.claude/agents/cascade-teacher.md` | `dot-claude/agents/cascade-teacher.md` |
| `.claude/skills/phase-a-investigator/SKILL.md` | `dot-claude/skills/phase-a-investigator/SKILL.md` |
| `.claude/skills/phase-b-synthesizer/SKILL.md` | `dot-claude/skills/phase-b-synthesizer/SKILL.md` |
| `.claude/skills/phase-c-consolidator/SKILL.md` | `dot-claude/skills/phase-c-consolidator/SKILL.md` |
| `.claude/specialists/COLLABORATION.md` | `dot-claude/specialists/COLLABORATION.md` |
| `.claude/specialists/EXISTING_MATHEMATICS.md` | `dot-claude/specialists/EXISTING_MATHEMATICS.md` |
| `.claude/specialists/MIGRATION_RUNBOOK.md` | `dot-claude/specialists/MIGRATION_RUNBOOK.md` |
| `.claude/specialists/README.md` | `dot-claude/specialists/README.md` |
| `.claude/specialists/RESEARCH_MEMORY.md` | `dot-claude/specialists/RESEARCH_MEMORY.md` |
| `.claude/specialists/RETURN_CONTRACT.md` | `dot-claude/specialists/RETURN_CONTRACT.md` |
| `.claude/specialists/ROUTINES.md` | `dot-claude/specialists/ROUTINES.md` |
| `.claude/specialists/SUBJECTS.md` | `dot-claude/specialists/SUBJECTS.md` |
| `AGENTS.md` | `AGENTS.staged.md` |
| `CLAUDE.md` | `CLAUDE.staged.md` |
| `CascadeMemory/README.md` | `CascadeMemory/README.md` |
| `GUIDANCE/CHATGPT.md` | `GUIDANCE/CHATGPT.md` |
| `GUIDANCE/PHASE_A.md` | `GUIDANCE/PHASE_A.md` |
| `GUIDANCE/PHASE_B.md` | `GUIDANCE/PHASE_B.md` |
| `GUIDANCE/PHASE_C.md` | `GUIDANCE/PHASE_C.md` |
| `GUIDANCE/PHASE_D.md` | `GUIDANCE/PHASE_D.md` |
| `GUIDANCE/README.md` | `GUIDANCE/README.md` |
| `README.md` | `README.staged.md` |

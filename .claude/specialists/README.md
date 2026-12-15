# Specialists

Specialists are subagents a lead investigator can call for focused work that would otherwise flood the lead's context. Each runs in its own context, uses the research server's tools, and returns a compact report shaped by the [return contract](RETURN_CONTRACT.md). The lead keeps the judgment that *is* the work: framing the question, weighing rivals, and saying what results mean together.

| Agent | Use it for |
|---|---|
| [`cascade-critic`](../agents/cascade-critic.md) | Independent review of a claim, docstring, bridge or finding. Give it the claim, not your argument. |
| [`cascade-formalizer`](../agents/cascade-formalizer.md) | Lean development: an idea, an outside theory, a counterexample, a rival or a separation. |
| [`cascade-banker`](../agents/cascade-banker.md) | Sealed, blind tests of a claim against independent families; cases to think with; growing the living bank. |
| [`cascade-librarian`](../agents/cascade-librarian.md) | Learning an outside theory and proposing bridges to Cascade through CascadeLibrary. |
| [`cascade-archivist`](../agents/cascade-archivist.md) | Recording findings in, and recalling them from, the CascadeResearch memory. When two subjects seem connected, a card keeps turning up near another, or you want to know how an area changed: it traces the recorded links and shows the cards that explain the connection (a quick consult). |
| [`cascade-architect`](../agents/cascade-architect.md) | How the mathematics is built: what a result or operation is made of and what rests on it (TRACE); where constructions do the same work, and the first inference that does not transfer (COMPARE); unnecessary hypotheses, duplication, coupling, missing intermediate results and profitable reversals (CRITIQUE); the smallest sound entry for an application (APPLY). It writes a reproducible structural file and gives directions a formalizer, archivist, lexicographer, critic or teacher can act on. It advises; it never develops, reorganizes the memory, settles or adopts. |
| [`cascade-lexicographer`](../agents/cascade-lexicographer.md) | What a word meant where it was used, what was proved under it, and whether that proof applies to today's question (RESOLVE); passages that admit two readings, with the inference that separates them (DETECT); a step that slides between readings or across a settled distinction (GUARD, on request). It never decides a name or asks for a ruling. |

Two more agents live beside them but are not research specialists. [`cascade-teacher`](../agents/cascade-teacher.md) revises a lesson in `Lessons/` when the Owner runs it, after a version adoption or on request ([Lessons](../../Lessons/README.md)). [`cascade-migration-assistant`](../agents/cascade-migration-assistant.md) does the work around a release that isn't an ordinary pull request: new Lean and Mathlib releases, Cascade repairs and candidates, pointer changes after the Owner adopts, server deploys, and reconciling registry, server and branches ([runbook](MIGRATION_RUNBOOK.md)). It prepares and deploys; it never adopts, tags or merges.

None of them is a standing position or a required step. [Phase A](../../GUIDANCE/PHASE_A.md#use-tools-and-independent-perspectives-where-they-help) still encourages leads and contributors to draw their own families, and to commission one-off subagents with their own briefs when a question calls for it.

Specialists review; they never resolve or adopt. A critic's "stands" plus a banker's tally can be the independent review and independent draws that [Conclusions and resolution](../../GUIDANCE/README.md#conclusions-and-resolution) requires, but only when they examined the conclusion at its stated scope. Settling the question is still a deliberate decision.

[First trials, 3 December 2026](TRIALS_2026-12-03.md).

**Depth.** Not every question needs an investigation. The lead asks for one of three depths, and each brief says what it means for that specialist:
- `consult`: a quick answer. Does this implication hold? Where is the earlier objection? Is this case a good example? A few tool calls, a short reply.
- `focused`: one question examined properly (the default).
- `full`: substantial independent research or development.

A specialist that finds the question bigger than its depth says so and returns what it has, rather than escalating on its own. The tokens and tool calls a run used are in the lead's Agent result; the lead's context only pays for the return. Compare them when choosing a depth.

**Where specialists run.** Specialists are Claude Code subagents: they run in Claude Code sessions (CLI or cloud), not in a claude.ai chat or ChatGPT. There, the same depths are reached directly: `research_on` (orientation, then `depth="dossier"`), `research_get(id, section=…)`, and `library_query` (brief listings, full records by id). A synthesis across the memory is a Claude Code archivist run (`SYNTHESIZE`), or a commission.

Before dispatching a specialist, the lead issues it a participant ID with `participant_issue` (for example `critic-2`). The lead then gives the specialist that ID and the commission number. The specialist files its report with `return_file` before its final message, so the report survives even if the lead has stopped, and a later lead finds it in `commission_status`. Only specialists file returns: in Phase A and B the lead's own work goes into the cards, not into a report or handoff; a lead's questions it could not put into cards go to the archivist as an openings return. Questions a specialist's work opens go under OPENINGS in its return, and an archivist's PRESERVE pass gives them homes in the cards, including for specialists that finish after the lead stopped.

**After a migration.** Workspaces keep their build, so after an adoption an old workspace still checks against the old build. Tool results from such a workspace carry `build_currency`, and `workspace_list` marks it with `current_build: false`. Specialists don't port anything. They work on the current build and report stale files to the lead (return contract). The lead sends those files to `cascade-migration-assistant`, which also sweeps the research Lean after every adoption ([runbook](MIGRATION_RUNBOOK.md), Routine 3).

Tool names use the one server name `Cascade_Lab` (`mcp__Cascade_Lab__…`) everywhere: the claude.ai connector "Cascade Lab" produces it, and `.mcp.json` registers the server under the same name for sessions that use `CASCADE_LAB_URL` and `CASCADE_LAB_TOKEN`. Do not introduce another spelling. A specialist whose tool is missing says so and stops at that step.

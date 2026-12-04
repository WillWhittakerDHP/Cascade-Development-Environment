# Specialists

Specialists are subagents a lead investigator can call for focused work that would otherwise flood the lead's context. Each runs in its own context, uses the research server's tools, and returns a compact report shaped by the [return contract](RETURN_CONTRACT.md). The lead keeps the judgment that *is* the work: framing the question, weighing rivals, and saying what results mean together.

| Agent | Use it for |
|---|---|
| [`cascade-critic`](../agents/cascade-critic.md) | Independent review of a claim, docstring, bridge or finding. Give it the claim, not your argument. |
| [`cascade-formalizer`](../agents/cascade-formalizer.md) | Lean development: an idea, an outside theory, a counterexample, a rival or a separation. |
| [`cascade-banker`](../agents/cascade-banker.md) | Sealed, blind tests of a claim against independent families; cases to think with; growing the living bank. |
| [`cascade-librarian`](../agents/cascade-librarian.md) | Learning an outside theory and proposing bridges to Cascade through CascadeLibrary. |
| [`cascade-archivist`](../agents/cascade-archivist.md) | Recording findings in, and recalling them from, the CascadeResearch memory. |

None of them is a standing position or a required step. [Phase A](../../GUIDANCE/PHASE_A.md#use-tools-and-independent-perspectives-where-they-help) still encourages leads and contributors to draw their own families, and to commission one-off subagents with their own briefs when a question calls for it.

Specialists review; they never resolve or adopt. A critic's "stands" plus a banker's tally can be the independent review and independent draws that [Conclusions and resolution](../../GUIDANCE/README.md#conclusions-and-resolution) requires, but only when they examined the conclusion at its stated scope. Settling the question is still a deliberate decision.

[First trials, 3 December 2026](TRIALS_2026-12-03.md).

Before dispatching a specialist, the lead issues it a participant ID with `participant_issue` (for example `critic-2`). The lead then gives the specialist that ID and the commission number. The specialist files its report with `return_file` before its final message, so the report survives even if the lead has stopped.

Tool names assume the research server is configured as `cascade-lab` in `.mcp.json`, which needs `CASCADE_LAB_URL` and `CASCADE_LAB_TOKEN` set in the environment. A session that reaches the server only through the claude.ai connector (`Cascade_Lab`) gives specialists no server tools (design note C-8). A specialist whose tool is missing says so and stops at that step.

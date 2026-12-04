# Claude entry point

Start with [README.md](README.md), the advice for the phase, and the particular commission supplied in the launch prompt. Follow the sources and tools that help the investigation. Phase advice supports independent mathematical judgment; the commission contains the questions.

The guides are advice, not procedure. Their one firm rule is [conclusions and resolution](GUIDANCE/README.md#conclusions-and-resolution): a conclusion is accepted only after independent case-bank draws and substantive independent review have examined it at its stated scope. Everything else is a default you can depart from with a stated reason, and exploration can proceed freely while conclusions remain provisional.

The continuing Book III workspace and current shared register are on `research/book-iii`; the README links that workspace.

**Lead investigators.** A lead investigator runs as a persona in `.claude/agents/`: `phase-a-investigator` or `phase-b-investigator`. The branch's `.claude/settings.json` `"agent"` key selects it, or `claude --agent <name>` does locally. If your launch prompt makes you the lead investigator of a commission and your own instructions do not already open by naming you the lead investigator of a Phase A or Phase B commission, read the matching persona file in full before anything else, follow it as your standing brief, and tell Will that the persona was not loaded automatically.

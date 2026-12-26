# Cascade Development Environment

A working home for Cascade's mathematics: exploration, the maintained Lean corpus and the tools. It makes it easier to find what is established, try ideas, develop Lean mathematics, learn from mistakes and understand what the work reveals.

Start with the commission you were given and the advice for its phase. Follow the resources that help with that question. The guides are there for reference throughout the work.

Read the brief with `commission_status`. See the mathematics with `landscape`, `development` and `search_theorems`. If the commission already has workspaces, `workspace_list(commission=…)` finds them: resume them before creating another. New research workspaces start from `main`. Lean, Mathlib and the adopted build are ready on the research server.

## Find what you need

| Resource | Start here |
| --- | --- |
| Expansive investigation, competing interpretations and mathematical discovery | [Phase A · Accumulation](GUIDANCE/PHASE_A.md) |
| Refinement, reconciliation and composition into coherent theory | [Phase B · Batching](GUIDANCE/PHASE_B.md) |
| Maintaining and compressing the corpus | [Phase C · Consolidating](GUIDANCE/PHASE_C.md) |
| Worked inquiry into an actual situation | [Phase D · Deploying](GUIDANCE/PHASE_D.md) |
| The maintained mathematics: corpus and foundation, searched together, and the views generated from them | `landscape`, `development`, `search_theorems` and `trace_dependencies` on the [research server](CascadeServer/README.md) · [the corpus](CascadeMemory/README.md) · [where the work lives](GUIDANCE/README.md#where-a-phase-a-b-or-c-commissions-work-lives) |
| Adopted releases and their exact source identities | [Sources and evidence](GUIDANCE/SOURCE_AND_EVIDENCE.md) · [VERSIONS.json](VERSIONS.json) |
| The Laboratory: research instruments and what they can do | [CascadeLab](CascadeLab/START_HERE.md) · [capability directory](CascadeLab/CAPABILITIES.md) |
| A ready place to work: workspaces, Lean, Beam, the Laboratory and case draws over MCP | [Research server](CascadeServer/README.md) |
| Adopted mathematics, releases and computational builds | [Cascade](https://github.com/WillWhittakerDHP/Cascade) · [environment guide](GUIDANCE/ENVIRONMENT.md) |
| Session readiness, Lean, Mathlib, setup and verification | [Environment guide](GUIDANCE/ENVIRONMENT.md) · [CascadeRuntime](CascadeRuntime/START_HERE.md) |
| The case bank and its casebooks: reading cases to think with, and independent draws | [Case-draw advice](GUIDANCE/PHASE_A.md#explore-with-independent-case-bank-draws) · [bank and ledger](ledger/README.md) |
| Colleagues to ask | [Specialists](.claude/specialists/README.md) |
| Mathematical discussion and commissioning with ChatGPT | [ChatGPT companion](GUIDANCE/CHATGPT.md) |
| Explaining results and reviews | [Response advice](GUIDANCE/README.md#explaining-results) |
| Commissions | `commission_status` on the research server (`commission_status("list")` for the open ones and the next free numbers) |

The commission holds the question. The corpus holds the mathematics we establish or state precisely. Every reading of the corpus is generated from it, and none is edited or cited as warrant. An ordinary commission does not require rewriting these guides.

The adopted source is a dependable foundation for comparison. Research can propose consequential changes to its mathematics, interpretation or organization. Keep the adopted bytes intact, and keep proposals distinct from adoption.

This repository is public. The bank's store, reader packets and real ledger state belong in the [protected store](ledger/README.md); quoting a case elsewhere is fine. [VERSIONS.json](VERSIONS.json) names the adopted release, **Cascade <!-- pointer:active_release -->1.0.1<!-- /pointer -->** (ordinary build `<!-- pointer:ordinary_build -->1.0.1+lean4.36.0<!-- /pointer -->`). Use the server's reported build for a check and the workspace's pin for continued work. Every registered foundation can still be selected for reproduction ([environment guide](GUIDANCE/ENVIRONMENT.md)).

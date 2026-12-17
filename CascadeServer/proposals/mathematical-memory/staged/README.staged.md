# Cascade Development Environment

A working home for Cascade's mathematical exploration, its maintained Lean corpus and tools. The environment makes it easier to find the sources, try ideas, develop Lean mathematics, learn from mistakes and understand what the work reveals.

Start with the commission you were given and the advice for its phase. Follow the resources that help with that question; the guides are available for reference throughout the work.

Read the registered brief with `commission_status`. For a continuation, recover the commission's existing revision, workspaces and returns before creating anything. New research workspaces start from `main` by default. Lean, Mathlib and the adopted build are ready on the research server. The branch [research/book-iii](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/research/book-iii) keeps earlier research sources and the earlier register as history; cited Lean there stays readable through `source_read`.

## Find what you need

| Resource | Start here |
| --- | --- |
| Expansive investigation, competing interpretations and mathematical discovery | [Phase A · Accumulation](GUIDANCE/PHASE_A.md) |
| Refinement, reconciliation and composition into coherent theory | [Phase B · Batching](GUIDANCE/PHASE_B.md) |
| Maintaining and compressing the corpus | [Phase C · Consolidating](GUIDANCE/PHASE_C.md) |
| Worked inquiry into an actual situation | [Phase D · Deploying](GUIDANCE/PHASE_D.md) |
| The maintained mathematics: corpus and foundation, searched together; generated views of them | `search_theorems`, `trace_dependencies` and the generated views on the [research server](CascadeServer/README.md) · [CascadeMemory](CascadeMemory/README.md) · [where the work lives](GUIDANCE/README.md#where-a-phase-a-b-or-c-commissions-work-lives) |
| Earlier thinking: arguments, failed approaches, questions not yet statable | Returns and commission materials, found by a historical search when you ask for one and read as history |
| Earlier register (kept unchanged as history) | [Book I](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/research/book-iii/RESEARCH/BOOK_I.md) · [Book II](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/research/book-iii/RESEARCH/BOOK_II.md) · [Book III](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/research/book-iii/RESEARCH/BOOK_III.md) |
| Earlier research sources: Lean, explanations and critics (history) | [Research sources](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/research/book-iii/RESEARCH/SOURCES.md) |
| Adopted releases and their exact source identities | [Sources and evidence](GUIDANCE/SOURCE_AND_EVIDENCE.md) · [VERSIONS.json](VERSIONS.json) |
| Reusable research instruments and their actual capabilities | [CascadeLab](CascadeLab/START_HERE.md) · [capability directory](CascadeLab/CAPABILITIES.md) |
| A ready laboratory: workspaces, Lean, Beam, Lab and case draws over MCP | [Research server](CascadeServer/README.md) |
| Adopted mathematics, releases and computational builds | [Cascade](https://github.com/WillWhittakerDHP/Cascade) · [environment guide](GUIDANCE/ENVIRONMENT.md) |
| Session readiness, Lean, Mathlib, setup and verification | [Environment guide](GUIDANCE/ENVIRONMENT.md) · [CascadeRuntime](CascadeRuntime/START_HERE.md) |
| The case bank and its casebooks: reading cases to think with, and independent draws | [Case-draw advice](GUIDANCE/PHASE_A.md#explore-with-independent-case-bank-draws) · [bank and ledger](ledger/README.md) |
| Mathematical discussion and commissioning with ChatGPT | [ChatGPT companion](GUIDANCE/CHATGPT.md) |
| Explaining returns and reviews | [Response advice](GUIDANCE/README.md#explaining-results) |
| Commissions | `commission_status` on the research server (`commission_status("list")` for every number) · [historical commissions and receipts](COMMISSIONS/README.md) |

The commission holds the particular mathematical questions, motivation, context and sources. The corpus keeps the mathematics we establish or state precisely; returns may keep thinking someone wants kept. Every reading of the corpus is generated from it, and none is edited or cited as warrant. These stable guides describe useful ways to work; an ordinary commission does not require rewriting them.

The adopted source remains a dependable comparison foundation. Research can propose consequential changes to its mathematics, interpretation or organization while preserving the adopted bytes and distinguishing proposals from adoption.

This repository is public. The bank's store, reader packets and real ledger state belong in the [protected store](ledger/README.md); quoting a case elsewhere is fine. [VERSIONS.json](VERSIONS.json) names the adopted release, **Cascade <!-- pointer:active_release -->1.0.1<!-- /pointer -->** (ordinary build `<!-- pointer:ordinary_build -->1.0.1+lean4.36.0<!-- /pointer -->`). Use the server's reported build for a check and the workspace's pin for continued work. Earlier foundations remain available for explicit reproduction ([environment guide](GUIDANCE/ENVIRONMENT.md)).

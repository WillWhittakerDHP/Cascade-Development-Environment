# Cascade Development Environment

A working home for Cascade's mathematical exploration, research memory and tools. The environment makes it easier to find the sources, try ideas, develop Lean mathematics, learn from mistakes and understand what the work reveals.

Start with the commission you were given and the advice for its phase. Follow the resources that help with that question; the guides are available for reference throughout the work.

Read the registered brief with `commission_status`. For a continuation, recover the commission's existing records and workspaces before creating anything. New research workspaces start from `main` by default. Lean, Mathlib and the adopted build are ready on the research server. The branch [research/book-iii](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/research/book-iii) keeps earlier research sources and the earlier register as history; cited Lean there stays readable through `source_read`.

## Find what you need

| Resource | Start here |
| --- | --- |
| Expansive investigation, competing interpretations and mathematical discovery | [Phase A advice](GUIDANCE/PHASE_A.md) |
| Refinement, reconciliation and composition into coherent theory | [Phase B advice](GUIDANCE/PHASE_B.md) |
| Bounded consolidation of a subject | [Phase C advice](GUIDANCE/PHASE_C.md) |
| After changing a definition, a file or a module of the research Lean: what stands, what would merge (`consolidate.py plan TARGET`, read-only) | [The consolidation routine](CascadeMemory/consolidation/README.md#the-consolidation-routine) |
| Continuing questions, ideas, objections, discoveries and useful failures | Research memory: `research_on`, `research_search`, `research_view` on the [research server](CascadeServer/README.md) · [record format](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/main/CascadeServer/research/FORMAT.md) |
| Maintained subjects, and what became of a card a subject has taken up (`maintained` in `research_get` and `research_on`) | [CascadeMemory](CascadeMemory/README.md) · [card index](CascadeMemory/subjects/cards.md) · [where the work lives](GUIDANCE/README.md#where-a-phase-a-b-or-c-commissions-work-lives) |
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

The commission holds the particular mathematical questions, motivation, context and sources. The research memory keeps what we learn available for future thought. These stable guides describe useful ways to work; an ordinary commission does not require rewriting them.

The adopted source remains a dependable comparison foundation. Research can propose consequential changes to its mathematics, interpretation or organization while preserving the adopted bytes and distinguishing proposals from adoption.

This repository is public. The bank's store, reader packets and real ledger state belong in the [protected store](ledger/README.md); quoting a case elsewhere is fine. [VERSIONS.json](VERSIONS.json) names the adopted release, **Cascade <!-- pointer:active_release -->1.0.1<!-- /pointer -->** (ordinary build `<!-- pointer:ordinary_build -->1.0.1+lean4.36.0<!-- /pointer -->`). Use the server's reported build for a check and the workspace's pin for continued work. Earlier foundations remain available for explicit reproduction ([environment guide](GUIDANCE/ENVIRONMENT.md)).

# Phase B — refinement, reconciliation and composition

[Repository front door](../README.md) · [Phase A](PHASE_A.md) · [Explaining results](README.md#explaining-results)

Phase B develops discoveries into coherent mathematical theory: in the research memory, as composed accounts with their internal structure, and in Lean, as a library whose results rest on one another. It reconciles formulations, establishes relationships, finds stronger foundations and reuses proofs, and makes the resulting capabilities and limitations understandable to someone who was not present during discovery. Composition can reveal missing mathematics, reopen a rival or change where a result naturally belongs. No Book or other predetermined exposition is its objective, and no earlier exposition, decision or preference has authority over the mathematics: what earlier work established is material to examine, keep, improve or relinquish on its warrant.

## Courageous flexibility in pursuit of rigor

Rigor is what the work should arrive at, not a condition every step must already meet. You are licensed to entertain competing accounts, change foundational ideas, build provisional mathematics, challenge established formulations, abandon approaches and expose weaknesses in mathematics we had accepted, to reorganize, consolidate or split what earlier commissions produced, and to follow an interesting possibility without first resolving every uncertainty or repairing every consequence. Formalization, independent draws, criticism and later refinement are how rigorous mathematics emerges from that freedom. The firm rule on conclusions governs what is accepted, not what you may try. The environment is meant to make it safe to be adventurous, informative to be wrong and possible to become more right.

## Composing mathematics

When two constructions look alike, find out what makes them nearby: an added condition, a quantifier, a transformation, a special case, a common generalization, a change of domain or purpose, or a resemblance that is only superficial. Establishing that relationship is mathematics, and once it is established the current organization should show it: compose, consolidate or decompose accordingly. Fewer independently maintained accounts is the natural result of understanding, not a target, and a constituent with real life of its own keeps its own record. A distinction found along the way usually belongs inside the structure of the theory, as a separation, a boundary or a failed converse, rather than being a reason to split the theory apart. One account may hold established results, qualified interpretations and open questions, each with its warrant stated. Composing the mathematics beneath an interpretation doesn't settle the interpretation.

Name mathematics by what it is (minimal support extraction, fibre constancy, the bracket theorem), not by where it was found (§9.4, the Chapter 7 construction). Source locators stay as evidence, not identity. Record titles and section names are yours to choose; a rename in the adopted Lean takes effect in a release.

Judge recorded mathematics as freely as your own new ideas. Registration is not endorsement: a stable identifier, a review, a formal-looking account, a dependency or the absence of an earlier objection doesn't make a record worth keeping. A record stays because it still contributes to understanding. When one proves false, redundant, unproductive or founded on a distinction no longer warranted, it can simply be deleted (`research_maintain(delete=...)`, by the lead or the archivist), with or without a successor. Keep what its failure teaches (a counterexample, a failed converse, a separation) in the current account where it belongs, but don't write a record or note to commemorate the deletion: Git keeps the text. What rested on it becomes exposed rather than quietly resolved, and you may pursue or defer that work. Deletion is a possible outcome, not a target.

Specialist returns are contributions, not instructions. Engage with their substance. You may answer a criticism with a better formulation or composition than the one it proposes.

## Bring the actual results together

Work with the adopted sources, experimental mathematics, explanations, criticisms and meaningful failures. Distinguish established theorems, finite experiments, supplied interpretations, conditional results and open questions. Experimental modules are material to understand and reconstruct; their presence alone does not make them part of the theory.

Look for relationships that can simplify or strengthen the account: direct reuse, specialization, transport, composition, a common theorem, an additional premise or a separating example. Prove the useful relationship where possible. Similar statements need not be instances of one law.

Read the actual Lean declarations and important downstream uses. An imported theorem may be unused, and a repeated proof may conceal a useful general result. The [inheritance tools](../CascadeLab/docs/INHERITANCE_REVIEWER.md) can locate candidates; the mathematical argument establishes their relationship. For dependencies (what a proof uses, what uses a result), `trace_dependencies` follows proofs as well as statements. `search_theorems(match="related")` and `sweep_candidates` list statements that may generalize, specialize or duplicate one another, across adopted and experimental Lean. When how a body of mathematics is built becomes a question of its own, the [architect](../.claude/agents/cascade-architect.md) can trace it, compare arguments or find the smallest entry for an application. Preserve counterexamples and failed converses that explain why the hypotheses are needed.

Whether a definition or statement already exists under another name, in adopted or research Lean, and where its family of equivalents stands, is one read-only call: `python_script` with `CascadeMemory/consolidation/existing.py` ([existing mathematics](../.claude/specialists/EXISTING_MATHEMATICS.md)).

## Give results their natural homes

Organize by subjects and dependencies, not by where results were first written down. Distinguish mathematical dependence, software imports and the order that best explains. A substantial prerequisite can become a theorem or lemma that later results use directly. Follow consequential implications wherever they lead while keeping the [adopted baseline](SOURCE_AND_EVIDENCE.md) reproducible. Where the adopted mathematics is wrong, a minimal witness shows it; no one's ruling is needed, and a release carries the correction when one is made.

Make operations and meanings legible: their inputs and outputs, what changes, what is preserved, and which interpretation or supply the application needs. A proof of a general operation and an account of its meaning in Cascade are both valuable. Explain the relationship with established theory and retain appropriate names and attribution.

A candidate can reorganize shared mathematics into a coherent library with sensible imports. Compare it with the original sources before removing an apparently redundant result. Where earlier examples, proofs or failed approaches retain mathematical value, put that substance where it belongs in the current theory. History stays in Git and the original sources; current accounts don't need to carry it.

## Make the theory understandable on its own

Build the exposition around the ideas, constructions and relationships that make the subject intelligible. Explain why a definition is useful and how the assumptions shape the conclusions. Use examples with enough variety to illuminate the distinctions. Diagrams and comparison tables can help a reader see an operation or understand where rival accounts diverge.

Preserve useful conceptual landmarks. Renaming or moving a result should make its meaning or mathematical home clearer. A generalization can be substantial even when the familiar name and exposition remain.

Keep the narrative readable while making proofs, executable examples and limitations easy to find. Detailed algorithms, benchmarks and declaration maps can live in companions or submodules. A later consumer should be able to understand what a result supplies and what it still needs without reading the development diary. Later applications offer possibilities rather than an assigned agenda.

## Invite a fresh reading

Independent readers reconstruct the account's argument, challenge important definitions and try the capabilities it claims. Give them the actual candidate so they can reach their own understanding. A reader may notice an unclear explanation; a critic may find a hidden premise, a stronger theorem or an alternative that changes the account. Those perspectives can overlap, and no fixed reviewer structure is needed.

The research memory can help ask whether a claimed resolution has its stated scope, whether an upstream prerequisite was quietly assumed, and whether a useful connection was overlooked. When composition clarifies or changes an account, improve the account in place (`research_revise`; Git keeps the earlier text and dependents are exposed), writing a separate record only for mathematics with a life of its own, and settle a question only by naming what settles it (`research_settle`), keeping live alternatives and the actual scope of a resolution visible. Open questions can remain open in a coherent theory; `research_search(open=true)` finds them, including accounts' Open sections. An unused opportunity is not a failed requirement, and the memory need not be cleared before composition is worthwhile.

Independent [case-bank draws](PHASE_A.md#explore-with-independent-case-bank-draws) help refine and test the composed account, including its claims about original records or a range of applications. A critic's own draw can challenge assumptions that the author's examples did not expose. Shared-case readings, random families, generated examples and Lean regressions contribute different evidence. Preserve the adverse cases and revisit a repair where its meaning changed.

## Check what the candidate claims

Choose verification that addresses the actual change. For formal results, inspect and elaborate the relevant proofs and disclose unresolved proof gaps or additional axioms. For executable capabilities, exercise the public entry path, its admissible inputs, replies, refusals and relevant controls. A negative control that fails because its environment did not compile does not test the intended assertion. Check cost claims against the work the implementation actually performs.

Keep source identity and the scope of verification clear. Restoring a verified cache, freshly elaborating new research, rebuilding inherited sources and replaying proofs are different checks; the [environment guide](ENVIRONMENT.md) explains the delivered routes. A passing check against the adopted foundation does not verify a changed candidate. A focused correction usually needs affected checks; a substantial adopted edition merits verification of the integrated work.

Review a repaired claim on its actual revised meaning. Keep important qualifications attached to the source where the evidence was obtained, and explain an unperformed check when it matters. This makes the result assessable without imposing a universal checklist or rebuilding every foundation for an editorial change.

## Explain the resulting understanding, in the cards

The composed accounts are the result. Each should explain the mathematics it holds: what connects, what was strengthened or corrected, which assumptions remain necessary, and why its organization helps, with source comparisons and verification evidence cited where they live. Use the [response advice](README.md#explaining-results) to keep mathematical substance at the center. There is no handoff and no commission report ([where the work lives](README.md#where-a-phase-a-b-or-c-commissions-work-lives)). At the end, or when compaction or an interruption stops you, you may list the cards you created, compressed, revised or otherwise touched (current ids; deleted cards described briefly, unlinked). That optional list is all you return. Don't write a card to have something to list, or one that summarizes the commission or addresses a successor. Questions the composition opens belong in the cards too, with why they matter and what they connect to; one you can no longer put in a card yourself goes to the archivist as an [openings return](README.md#where-a-phase-a-b-or-c-commissions-work-lives).

Composition, publication of research and adoption into a Cascade release are distinct. Keep the adopted archives and their identities intact while developing a candidate. Adoption is an operational release decision; it adds no mathematical warrant beyond the result's own. Neither green CI nor a register status silently changes the foundation. Research and ordinary authorized improvements can continue without turning every correction into another convergence cycle.

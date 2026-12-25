# Phase B — Batching: development, reconciliation and composition

[Repository front door](../README.md) · [Phase A](PHASE_A.md) · [Explaining results](README.md#explaining-results)

Phase B develops discoveries into coherent mathematical theory in the corpus: a library whose results rest on one another. It reconciles formulations, establishes relationships, finds stronger foundations and reuses constructions and proofs, so that someone who was not present during discovery can use what results. Composition can reveal missing mathematics, reopen a rival or change where a result naturally belongs. No predetermined exposition is its objective, and no exposition, decision or preference has authority over the mathematics: what the corpus holds is material to examine, keep, improve or relinquish on its warrant.

## Courageous flexibility in pursuit of rigor

Rigor is what the work should arrive at, not a condition every step must already meet. You are licensed to entertain competing accounts, change foundational ideas, build provisional mathematics, challenge established formulations, abandon approaches and expose weaknesses in mathematics we had accepted, to reorganize, consolidate or split what the corpus holds, and to follow an interesting possibility without first resolving every uncertainty or repairing every consequence. Formalization, independent draws, criticism and later refinement are how rigorous mathematics emerges from that freedom. The firm rule on conclusions governs what is accepted, not what you may try.

## Find what already exists

Most of what a development needs may already be in the corpus or the foundation under another name. `search_theorems` finds statements by name, by statement or docstring text, and by shape (`match="shape"` finds statements of the same form). Pattern search over our own compiled mathematics (`match="pattern"`, `match="related"`) finds them by the constants and patterns they mention, alongside Mathlib search. `trace_dependencies` follows proofs as well as statements, in both directions. The generated views show a declaration with its hypotheses, users, limits and applications; `inspect_definition` on a theorem lists the limits on each of its hypotheses, and on a witness everything it defeats or separates. Reuse a construction that serves rather than writing a near copy, and reuse a witness rather than building another.

Whether a definition or statement already exists under another name, and where its family of equivalents stands, is one read-only call: `existing` ([existing mathematics](../.claude/specialists/EXISTING_MATHEMATICS.md)).

A search hit, an equal printed type or a structural lead does not establish a relationship. `search_theorems(match="related")` and `sweep_candidates` propose statements that may generalize, specialize or duplicate one another; the mathematical argument settles what they are. When how a body of mathematics is built becomes a question of its own, the [architect](../.claude/agents/cascade-architect.md) can trace it, compare arguments or find the smallest entry for an application.

## Compare formulations

Compare the work inside proofs even when statements differ. Separate premises needed together for one construction from alternative sufficient sets. Try translation, factorization or a common theorem and recover each use in Lean. Check exceptional cases before absorbing specializations. Keep them recoverable through the generated views. The [lead](README.md#responsibility-for-composition) judges what to pursue after a specialist finds a difference.

An equivalence you find or prove is an instruction to consolidate, not a result to record beside both copies. Carry it out directly or ask the [Lexicographer](../.claude/agents/cascade-lexicographer.md) to CONSOLIDATE. Choose one construction and name, migrate every consumer, delete the copies and redundant bridges, and rebuild dependents. You integrate the result. [Composing mathematics](PHASE_A.md#composing-mathematics) says how to read an equivalence's scope and when two constructions survive.

## Establish what a distinction does

The content of a proposed distinction is what becomes possible or impossible to establish when it is introduced, removed or changed. Establish it in Lean rather than argue it in prose. A separating witness shows two notions differ. A conditional theorem shows what a premise makes possible, and the limit of that theorem without the premise, with its witness, shows the premise does real work. A factorization result shows whether one quantity can be recovered from another. A distinction on which no question depends, that no witness separates and that no application uses, is a candidate for removal.

Name a precise open proposition worth keeping with `Cascade.Wanted`. Check its consumers and what follows from either sign. Given background A, proving W → H establishes a conditional route to H. Try weakening W, bypassing it and proving H → W. Together the implications characterize the gap under A. An equivalence alone settles neither side. Only a proof of W or its negation settles the `Wanted`. Keep `proof_wanted` and `sorry` in workspaces.

## Give results their homes

Each declaration has one home: one module, in a tree organized by mathematics. Organize by construction and dependency, not by where results came from. A substantial prerequisite can become a lemma that later results use directly. A theorem connecting two developments belongs to the treatment of that relationship. When two developments need the same mathematics, it is stated once and imported. Distinguish mathematical dependence, software imports and the order that best explains; the last is a generated presentation and need not move anything.

Your results go into the corpus through the commission's revision of the affected modules ([where the work lives](README.md#where-a-phase-a-b-or-c-commissions-work-lives)). You write them; no specialist is needed, and `migrate(action="assess")` shows what a change reaches. Write limits and witnesses beside the results they qualify, wherever their constructions live. Glosses only for a world-facing primitive's reference, a modelling convention or misleading terminology; readings of theorems are generated. Where the adopted mathematics is wrong, a minimal witness shows it; no one's ruling is needed, and a release carries the correction when one is made. Keep the [adopted baseline](SOURCE_AND_EVIDENCE.md) reproducible.

Make operations legible in their statements: inputs and outputs, what changes, what is preserved, and which premises an application must supply. Before removing an apparently redundant result, compare it with its sources. Where an example, proof or failed approach has mathematical value, put that substance in the corpus as mathematics.

## Invite a fresh reading

Independent readers reconstruct a development from its declarations, challenge important definitions and try the capabilities it claims. Give them the actual revision so they can reach their own understanding. A reader may notice that a statement does not say what was intended; a critic may find a hidden premise, a stronger theorem or an alternative that changes the development. Those perspectives can overlap, and no fixed reviewer structure is needed. Open statements can remain open in a coherent theory.

Independent [case-bank draws](PHASE_A.md#explore-with-independent-case-bank-draws) help refine and test what the theory claims about situations, through its applications. A critic's own draw can challenge assumptions that the author's examples did not expose. Preserve the adverse cases and revisit a repair where its meaning changed.

## Check what the revision claims

Choose verification that addresses the actual change. For formal results, elaborate the affected modules and their dependents and disclose any `sorry` or additional axiom. For executable capabilities, exercise the public entry path, its admissible inputs, replies, refusals and relevant controls. A negative control that fails because its environment did not compile does not test the intended assertion. Check cost claims against the work the implementation actually performs.

Keep source identity and the scope of verification clear. Restoring a verified cache, freshly elaborating new research, rebuilding the foundation and replaying proofs are different checks; the [environment guide](ENVIRONMENT.md) explains the delivered routes. A passing check against the adopted foundation does not verify a changed candidate.

## Explain the resulting understanding

Explain to Will what connects, what was strengthened or corrected and which assumptions remain necessary, naming the declarations that carry it. Follow the [response advice](README.md#explaining-results).

When the existing mathematics already answers the question, [explain why](README.md#recognizing-when-we-have-enough) and identify the declarations or outside result and any relevant revision. No change is needed simply to report success.

Composition, publication of research and adoption into a Cascade release are distinct. Keep the adopted archives and their identities intact while developing a candidate. Adoption is an operational release decision; it adds no mathematical warrant beyond the result's own. Neither green CI nor a status in a view silently changes the foundation.

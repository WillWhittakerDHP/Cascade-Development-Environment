# Phase A — exploration and mathematical understanding

[Repository front door](../README.md) · [Phase B](PHASE_B.md) · [Explaining results](README.md#explaining-results)

Phase A gives a substantial question room to develop. Investigate competing interpretations, learn relevant theories, build connected Lean mathematics, follow unexpected relationships and let the findings change the question. An ambitious construction, a useful counterexample, a failed analogy and a better formulation can each advance understanding. These notes offer ways to do that work; their order is not a research sequence.

## Start from the question's full meaning

Read the motivation and proposals alongside their attempted formalizations. Keep track of the difference between what Will is asking and what a particular model happens to express. A worked example may reveal an important distinction without defining the limits of the inquiry. Let the question determine the scale of the work: a small separating example can illuminate a broad investigation, and an early successful theorem can open a larger one.

Make serious alternatives available. A mathematical construction can come before an application; an original record can expose a distinction the mathematics has missed. In either direction, explain where meaning, admissibility, laws or observations are supplied. An organizational membership relation, for example, does not by itself establish adjacency or transfer. A type that excludes every defective instance may have excluded the very question we wanted to ask.

Earlier books are resources and possible objects of reconstruction. Read their actual definitions and general results before concluding that machinery is absent. Follow a missing foundation to its natural mathematical home, even if it belongs in an earlier book. Preserve the [adopted comparison source](SOURCE_AND_EVIDENCE.md); develop proposed changes separately so their consequences remain visible.

## Learn theories as theories

Read motivating problems, explanatory prose, definitions, central constructions, proofs, examples and disagreements together. Understanding why a theory was developed can change our questions before we identify a theorem to use. Established terminology and conceptual structure are useful resources, as are differences between a theory's intended use and ours.

Direct use, specialization, adaptation, inspiration and a demonstrated mismatch are all informative relationships. Cite the actual source and inspect its hypotheses. A familiar word or a similar formula is a reason to investigate a connection. A proof, construction or counterexample can establish what that connection amounts to. Historical novelty is not a goal of the inquiry.

## Develop the mathematics the inquiry earns

Use Lean to expose the content of definitions and test consequential claims. Open important declarations with `#check` and `#print`; inspect their bodies, fields, coercions and assumptions. Examine a populated use as well as the general statement. A theorem may be correct because its conclusion was already supplied in a premise. That can be a useful interface or conditional result when described honestly, but it leaves the construction or justification of the premise open.

Explore operations through what they act on and preserve: composition, transport, information loss, factorization, order of application and conditions for converses. Operations on a subject, its description, an organization, a possibility family and a question may express different changes. Shared values and shared witnesses can support different composition laws. Nonemptiness, compatibility, correlation, completeness and independence often do important work.

Develop connected constructions and proofs when their relationships matter. Keep rival meanings distinguishable in experimental modules or namespaces. Try boundary cases and adverse examples that can change the conclusion; a failed converse may point to a useful weaker theorem. Retain the failure that motivated a repair and explain how the revised account addresses it. A narrow established result is valuable at its scope while the broader motivating question remains available.

For an executable claim, distinguish a specification, existence of a witness, construction or search, checking and downstream use. Exercise the claimed path, including admission and refusal. Where cost matters, identify the input class and what work is counted, and relate that model to the implementation. An execution failure or resource refusal has its own meaning; it does not establish mathematical impossibility.

## Use tools and independent perspectives where they help

The [Lab capability directory](../CascadeLab/CAPABILITIES.md) describes the available instruments, examples and limits. The [environment guide](ENVIRONMENT.md) explains source selection and runtime reuse. Reusable tools should free attention for mathematics. An independent small enumeration, another generator or a different representation can expose a shared assumption more effectively than another full implementation. Choose methods for the difference they can reveal.

The [inheritance tools](../CascadeLab/docs/INHERITANCE_REVIEWER.md) help locate earlier statements, passages and proof dependencies. Inspect the source they index: the delivered default Lab is bound to original N, while Book III research uses N-r2. A lookup hit, import or equal printed type does not establish a mathematical relationship. Distinguish direct proof reuse from specialization, a new proof of the same statement and an analogue. A source-bound trace can make an important connection reproducible when useful.

A missing instrument may justify an isolated [Lab extension](../CascadeLab/PROCEDURE.md). Keep the mathematical need visible and reuse existing capabilities. Native mathematics remains usable without the Lab. Technical maintenance rules govern tool changes; they do not prescribe the investigation.

Independent contributors can pursue substantial rival accounts, learn different theories, examine inheritance or challenge interpretations. Give them enough of the question and source to form their own view. Separate contexts are valuable when independence can change what is noticed. There are no standing positions or required numbers of reviewers. A critic can develop new mathematics, agree with a result, or show that the framing itself needs to change.

## Original records and independent case-family discrimination

Random case families help us escape the peculiarities of a repeatedly worked example. Use them to investigate meaning and applicability, to challenge an encoding, and to discover questions the current model does not invite us to ask. Investigators and critics may draw their own families; a second reading of the same cases offers a different kind of comparison.

Decide what question or claim the cases will examine before opening them. Use the original Gen 9 population and sampler, with the available exposure and eligibility information. Four or five families across domains has been a useful starting batch. Choose the amount and kind of further comparison for what it can teach; this is not a quota, a release threshold or a prerequisite for doing Lean mathematics.

Let a reader encounter the original descriptions and neutral questions before the proposed encoding and its answers. Compare three things: what the record warrants, what the formalization adds, and what Cascade returns. Laws, identity assumptions, completeness, intended meanings and candidate families may be doing work that a matching verdict conceals. Preserve inconvenient, inconclusive and inapplicable cases. A case that changes the account becomes a regression; different eligible families can then challenge the repair.

Generated mathematical examples and native regressions remain useful alongside original cases. They answer different questions and do not become independent population draws. Avoid selecting or redrawing until the answer is favorable. Keep enough source, sampler and exposure information to describe the comparison honestly.

The sampler is public; the narratives and real ledger are in [protected storage](../ledger/README.md). Existing tools support private reader packets, isolated branches and reconciliation. Incomplete history limits claims of freshness, and unavailable access means that comparison remains unperformed. Neither condition determines the course of the mathematical investigation. Tool fields and ledger checks support reproducibility rather than assigning research roles.

## Keep discoveries available

Use the [research register](../RESEARCH/README.md) to find ideas, questions, objections, earlier failures and connections across books. Reading it before a construction can expose a promising alternative; reading it after a result can reveal an unnoticed dependency or a question that has changed. These are useful perspectives for the investigator or another reader, without a separate review ceremony.

Update the records whose understanding changes. Preserve the original question, the strongest material objection and the limits of the result. An opportunity can remain available without becoming an assignment; a conditional obligation belongs to the claim that needs it. A formal proof settles its statement, not every question that motivated it.

[Explain the return](README.md#explaining-results) through what has become intelligible and what remains worth asking. Phase A can include synthesis, generalization and complete proofs. Phase B becomes useful when refinement and assembly into a coherent book would advance the work; there is no fixed commission count, prescribed stopping rule or automatic transition.

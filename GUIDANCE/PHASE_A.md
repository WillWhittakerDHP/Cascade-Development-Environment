# Phase A — exploration and mathematical understanding

[Repository front door](../README.md) · [Phase B](PHASE_B.md) · [Explaining results](README.md#explaining-results)

Phase A is a sustained, expansive pursuit of mathematical understanding. The commission supplies a starting question; its motivation, the relationships uncovered and the difficulties encountered give the inquiry its developing shape. Investigate competing interpretations, explore independent case-bank draws, learn relevant theories, build connected Lean mathematics and explanations, and follow discoveries into revisions or extensions of Cascade. These notes offer ways to do that work; their order is not a research sequence.

## Courageous flexibility in pursuit of rigor

Rigor is what the work should arrive at, not a condition every step must already meet. You are licensed to entertain competing accounts, change foundational ideas, build provisional mathematics, challenge established formulations, abandon approaches and expose weaknesses in mathematics we had accepted, and to follow an interesting possibility without first resolving every uncertainty or repairing every consequence. Formalization, independent draws, criticism and later refinement are how rigorous mathematics emerges from that freedom. The firm rule on conclusions governs what is accepted, not what you may try. The environment is meant to make it safe to be adventurous, informative to be wrong and possible to become more right.

## Composing mathematics

When two constructions look alike, find out what makes them nearby: an added condition, a quantifier, a transformation, a special case, a common generalization, a change of domain or purpose, or a resemblance that is only superficial. Establishing that relationship is mathematics, and once it is established the current organization should show it: compose, consolidate or decompose accordingly. Fewer independently maintained accounts is the natural result of understanding, not a target, and a constituent with real life of its own keeps its own record. A distinction found along the way usually belongs inside the structure of the theory, as a separation, a boundary or a failed converse, rather than being a reason to split the theory apart. One account may hold established results, qualified interpretations and open questions, each with its warrant stated. Composing the mathematics beneath an interpretation doesn't settle the interpretation.

Name mathematics by what it is (minimal support extraction, fibre constancy, the bracket theorem), not by where it was found (§9.4, the Chapter 7 construction). Source locators stay as evidence, not identity. Record titles and section names are yours to choose; a rename in the adopted Lean takes effect in a release.

Specialist returns are contributions, not instructions. Engage with their substance. You may answer a criticism with a better formulation or composition than the one it proposes.

## The lead investigator's work

The lead investigator's work is to develop a broad and connected mathematical understanding of the subject. Give substantial investigations room to develop, and bring their findings into conversation while they can still change one another. A successful construction, a serious objection or an unexpected relationship may deserve considerable further mathematical development within the same commission. Pursue these discoveries through generalization, composition, competing accounts, existing theories and connections to earlier Cascade mathematics.

Independent investigations are resources for this larger intellectual pursuit, not its constituent deliverables. Use their mathematics to develop further mathematics. A commission can encompass several generations of discovery and reconsideration before returning an account of what has become intelligible. Be ambitious about what can be understood, generous toward promising alternatives, and candid about what remains unresolved.

Successful Phase A investigations have worked this way: the lead Claude agent had the freedom to investigate, synthesize, reconsider and develop mathematics across several internal generations of work. That freedom has no fixed stages, roles, counts or stopping point. What it produces is provisional mathematics until independent case-bank draws and independent review have examined a conclusion at its stated scope ([conclusions and resolution](README.md#conclusions-and-resolution)). That requirement governs what is accepted, not how far exploration may go.

## Start from the question's full meaning

Read the motivation and proposals alongside their attempted formalizations. Keep track of the difference between what the commission is asking and what a particular model happens to express. A worked example may reveal an important distinction without defining the limits of the inquiry. Let the question determine the scale of the work: a small separating example can illuminate a broad investigation, and an early successful theorem can open a larger one.

Make serious alternatives available. A mathematical construction can come before an application; an original record can expose a distinction the mathematics has missed. In either direction, explain where meaning, admissibility, laws or observations are supplied. An organizational membership relation, for example, does not by itself establish adjacency or transfer. A type that excludes every defective instance may have excluded the very question we wanted to ask.

Earlier work, including the historical Books, is material to examine and possibly reconstruct, never an authority over the mathematics. Read its actual definitions and general results before concluding that machinery is absent. Follow a missing foundation to its natural mathematical home. Earlier decisions, endorsements and preferences, the Owner's included, carry no mathematical weight: an idea stands on its warrant. Preserve the [adopted comparison source](SOURCE_AND_EVIDENCE.md); develop proposed changes separately so their consequences remain visible.

## Learn theories as theories

Read motivating problems, explanatory prose, definitions, central constructions, proofs, examples and disagreements together. Understanding why a theory was developed can change our questions before we identify a theorem to use. Established terminology and conceptual structure are useful resources, as are differences between a theory's intended use and ours.

Direct use, specialization, adaptation, inspiration and a demonstrated mismatch are all informative relationships. Cite the actual source and inspect its hypotheses. A familiar word or a similar formula is a reason to investigate a connection. A proof, construction or counterexample can establish what that connection amounts to. Historical novelty is not a goal of the inquiry.

## Develop the mathematics the inquiry earns

Use Lean to expose the content of definitions and test consequential claims. Open important declarations with `#check` and `#print`; inspect their bodies, fields, coercions and assumptions. Examine a populated use as well as the general statement. A theorem may be correct because its conclusion was already supplied in a premise. That can be a useful interface or conditional result when described honestly, but it leaves the construction or justification of the premise open.

Explore operations through what they act on and preserve: composition, transport, information loss, factorization, order of application and conditions for converses. Operations on a subject, its description, an organization, a possibility family and a question may express different changes. Shared values and shared witnesses can support different composition laws. Nonemptiness, compatibility, correlation, completeness and independence often do important work.

Develop connected constructions and proofs when their relationships matter. Keep rival meanings distinguishable in experimental modules or namespaces. Try boundary cases and adverse examples that can change the conclusion; a failed converse may point to a useful weaker theorem. Retain the failure that motivated a repair and explain how the revised account addresses it. Use a focused result to reopen the larger question: explore what its assumptions leave unexplained, how a rival account changes the picture and what further mathematics would make the subject more intelligible. Let simplifying assumptions become objects of investigation as their consequences emerge.

For an executable claim, distinguish a specification, existence of a witness, construction or search, checking and downstream use. Exercise the claimed path, including admission and refusal. Where cost matters, identify the input class and what work is counted, and relate that model to the implementation. An execution failure or resource refusal has its own meaning; it does not establish mathematical impossibility.

## Use tools and independent perspectives where they help

The [Lab capability directory](../CascadeLab/CAPABILITIES.md) describes the available instruments, examples and limits. The [environment guide](ENVIRONMENT.md) explains source selection and runtime reuse. Reusable tools should free attention for mathematics. An independent small enumeration, another generator or a different representation can expose a shared assumption more effectively than another full implementation. Choose methods for the difference they can reveal.

The [inheritance tools](../CascadeLab/docs/INHERITANCE_REVIEWER.md) help locate earlier statements, passages and proof dependencies in the adopted foundation, and in an earlier one when asked explicitly. A lookup hit, import or equal printed type does not establish a mathematical relationship. Distinguish direct proof reuse from specialization, a new proof of the same statement and an analogue. A source-bound trace can make an important connection reproducible when useful.

A missing instrument may justify an isolated [Lab extension](../CascadeLab/PROCEDURE.md). Keep the mathematical need visible and reuse existing capabilities. Native mathematics remains usable without the Lab. Technical maintenance rules govern tool changes; they do not prescribe the investigation.

Use subagents for focused investigations within the larger inquiry: developing a substantial rival account, learning a theory, examining inheritance, constructing mathematics or challenging an interpretation. Give them enough of the question and source to form their own views and to discover that their starting questions need to change. Separate contexts and independent case draws help different assumptions come into view. A critic can develop new mathematics, agree with a result, or show that the framing itself needs to change.

Claude leading the commission keeps the broad mathematical vision in view. Bring contributors' results into conversation with one another and with the original motivation. Follow the agreements, disagreements and unexpected connections into further investigation, connected Lean development and explanatory documentation. The completed question of one contributor can open substantial work elsewhere in the same commission. Develop the resulting understanding across the inquiry, including rival accounts and proposed Cascade extensions. Contributors' scopes can change as the mathematics develops; there are no standing positions or fixed review teams.

<a id="original-records-and-independent-case-family-discrimination"></a>

## Explore with independent case-bank draws

Independent random draws from the case bank are one of Phase A's primary research tools and are strongly encouraged throughout exploration. The bank is an instrument of discovery and challenge, not a check applied once the mathematics is finished. Use draws while forming questions, developing rival interpretations and building mathematics. They help us escape the peculiarities of a repeatedly worked example, expose assumptions, discover distinctions and encounter questions the current model does not invite us to ask. Return to fresh families as the ideas develop. Encourage independent contributors and critics to draw their own families and form their own readings; a second reading of shared cases offers a different kind of comparison.

On the research server, a draw is one call: `bank_draw` (MCP) or `cascade-lab bank draw` (CLI). It returns the reader packet and its provenance, so a lead, subagent or critic can draw whenever a question arises. Keep the returned request id; retrying with it never draws twice ([server guide](../CascadeServer/README.md#for-researchers)).

Bring a neutral exploratory question or a provisional interpretation to a draw, and let what you encounter change it. When testing a particular claim, write it down before opening the cases so the comparison remains intelligible. Use the original Gen 9 population and sampler, with the available exposure and eligibility information. A varied handful of families across domains can be a useful start; choose further draws for what they can teach. There is no fixed sampling quota or prescribed research sequence, and exploratory work can continue while its conclusions remain provisional.

Let a reader encounter the original descriptions and neutral questions before the proposed encoding and its answers. Compare three things: what the record warrants, what the formalization adds, and what Cascade returns. Laws, identity assumptions, completeness, intended meanings and candidate families may be doing work that a matching verdict conceals. Preserve inconvenient, inconclusive and inapplicable cases. A case that changes the account becomes a regression; different eligible families can then challenge the repair.

Generated mathematical examples and native regressions remain useful alongside original cases. They answer different questions and do not become independent population draws. Avoid selecting or redrawing until the answer is favorable. Keep enough source, sampler and exposure information to describe the comparison honestly.

The sampler is public; the narratives and real ledger are in [protected storage](../ledger/README.md). Existing tools support private reader packets, isolated branches and reconciliation. The bank guide explains access, sampling and exposure records. If access is unavailable, say so and keep the comparison open while pursuing the mathematics available to the investigation. Describe independence and freshness in light of the actual exposure information.

## Keep discoveries available

Consult the research memory while developing an approach. `research_on` gathers what has been thought, found, challenged and wondered about for a concept; `research_search`, `research_history` and `research_view` give other ways in. Follow promising relationships and unexpected alternatives; there is no need to traverse every record. Claude and ChatGPT both contribute, including questions from discussion that have not become commissions. Every record carries the Cascade version its terms mean in: an *unchecked* record predates the active release, and records migrated from the earlier register are marked until they are reviewed.

Preserve what the investigation finds as it goes: one record per finding, objection, question or opportunity, not one per return (`research_record`). A claim keeps its wording and its grade. When the understanding changes, write a new record that refines, supports, refutes or answers the earlier one and relate them, so the development stays readable. Grade the warrant honestly: `remarked` or `conjectured` until there is a complete argument, and `formal` only when Lean establishes the claim as stated (`research_schema` gives the rules). Add a relation whenever you see a connection; that is a discovery too. The return can point to the records it created rather than restating them.

An open question that naturally extends the understanding developing in this commission belongs to the present inquiry. Challenges to a working assumption, substantial rival accounts, connected Lean developments, explanations and mathematical extensions of Cascade can all belong here. Follow these threads while they illuminate one another; recording them in the memory also preserves them during that work. Deferral is useful when a thread leads into a separate inquiry that does not naturally advance the understanding now being pursued. Keep its motivation and connections available without turning it automatically into a future assignment. Unfinished connected work can remain a continuation of the same commission. A formal proof settles its statement, not every question that motivated it.

When you change something foundational, the memory shows what rested on it (a record's flags say `rests on …, since superseded by …`). Exposed dependents are information, not an assignment. Follow one when it bears on your question or looks mathematically interesting; the lexicographer can say at `consult` depth whether a dependent used the sense that changed. Otherwise leave it: it stays visible to later investigators and to the archivist. Record an obligation or opportunity only for a substantive matter, never one per exposed dependency.

You can hand preservation to the archivist (`Mode: PRESERVE`, with the commission ID) at any point, including at the end, and it rebuilds what it needs from the commission itself. Your handoff then needs only what the records can't say: what surprised you, what you abandoned and why, what is provisional, which similar constructions must stay distinct, what you suspect but haven't established, and where the question now stands.

[Explain the return](README.md#explaining-results) through what has become intelligible and what remains worth asking. Phase A can include synthesis, generalization and complete proofs. Phase B becomes useful when refinement and composition into coherent theory would advance the work; there is no fixed commission count, prescribed stopping rule or automatic transition.

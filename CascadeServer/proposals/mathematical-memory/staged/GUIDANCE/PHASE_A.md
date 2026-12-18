# Phase A — Accumulation: exploration and mathematical understanding

[Repository front door](../README.md) · [Phase B](PHASE_B.md) · [Explaining results](README.md#explaining-results)

Phase A is a sustained, expansive pursuit of mathematical understanding. The commission supplies a starting question; its motivation, the relationships uncovered and the difficulties encountered give the inquiry its developing shape. Investigate competing interpretations, explore independent case-bank draws, learn relevant theories, build connected Lean mathematics, and follow discoveries into revisions or extensions of Cascade. These notes offer ways to do that work; their order is not a research sequence.

## Courageous flexibility in pursuit of rigor

Rigor is what the work should arrive at, not a condition every step must already meet. You are licensed to entertain competing accounts, change foundational ideas, build provisional mathematics, challenge established formulations, abandon approaches and expose weaknesses in mathematics we had accepted, and to follow an interesting possibility without first resolving every uncertainty or repairing every consequence. Formalization, independent draws, criticism and later refinement are how rigorous mathematics emerges from that freedom. The firm rule on conclusions governs what is accepted, not what you may try. The environment is meant to make it safe to be adventurous, informative to be wrong and possible to become more right.

## Composing mathematics

When two constructions look alike, find out what makes them nearby: an added condition, a quantifier, a transformation, a special case, a common generalization, a change of domain or purpose, or a resemblance that is only superficial. Establishing that relationship is mathematics, and once it is established the corpus should show it: compose, consolidate or decompose accordingly. A distinction found along the way usually belongs inside the structure of the theory, as a separation, a boundary or a failed converse, rather than being a reason to split the theory apart. Its significance is what becomes possible or impossible to establish when it is introduced, removed or changed. Composing the mathematics beneath an interpretation doesn't settle the interpretation.

Name mathematics by what it is (minimal support extraction, fibre constancy, the bracket theorem), not by where it was found (§9.4, the Chapter 7 construction). Source locators stay as evidence, not identity. Choose and apply routine mathematical names yourself or with the [Lexicographer](../.claude/agents/cascade-lexicographer.md). Migrate every use and leave no alias. A name in the adopted Lean changes in a release candidate, and adoption is Will's. Names of the environment and its components stay Will's.

An equivalence you find or prove is an instruction to consolidate, not a result to record beside both copies. Carry it out directly or ask the Lexicographer to CONSOLIDATE. Choose one construction and name, migrate every consumer, delete the copies and redundant bridges, and rebuild dependents. You integrate the result. Two definitions that differ only in a technical case become one definition with explicit cases under one name, and a difference only in a theorem's hypotheses goes in the theorem. A failed unconditional substitution alone does not justify two definitions. Read the scope exactly: a conditional equivalence licenses only the uses that satisfy its condition, an isomorphism between representations with different computational uses may leave both, and a separate construction needs a concrete distinguishing condition, computation or consumer that you state. Keep useful characterizations and different proofs, restated against the surviving construction.

Judge the corpus as freely as your own new ideas. A stable name, a review, a dependency or the absence of an earlier objection doesn't make a declaration worth keeping. When one proves redundant, unproductive or founded on a distinction no longer warranted, your revision can remove it, with or without a successor. Keep what its failure teaches (a counterexample, a failed converse, a separation) as mathematics where it belongs. What rested on it breaks visibly rather than being quietly resolved, and you may pursue or defer that work. Deletion is a possible outcome, not a target.

Specialist returns are contributions, not instructions. Engage with their substance. You may answer a criticism with a better formulation or composition than the one it proposes.

## The lead investigator's work

The lead investigator's work is to develop a broad and connected mathematical understanding of the subject. Give substantial investigations room to develop, and bring their findings into conversation while they can still change one another. A successful construction, a serious objection or an unexpected relationship may deserve considerable further mathematical development within the same commission. Pursue these discoveries through generalization, composition, competing accounts, existing theories and connections to earlier Cascade mathematics.

Independent investigations are resources for this larger intellectual pursuit, not its constituent deliverables. Use their mathematics where it advances understanding. A commission can encompass several generations of discovery and reconsideration. Be ambitious about what can be understood, generous toward promising alternatives, and candid about what remains unresolved.

Successful Phase A investigations have worked this way: the lead Claude agent had the freedom to investigate, synthesize, reconsider and develop mathematics across several internal generations of work. That freedom has no fixed stages, roles or counts. A checked proof establishes its formal statement under its hypotheses. A mathematical question is settled mathematically. Evidence for a particular premise comes from the situation. Model adequacy across a class requires independent draws and substantive independent review ([conclusions and resolution](README.md#conclusions-and-resolution)). That requirement governs what is accepted, not how far exploration may go.

Exercise the same mathematical judgment in deciding whether to continue as in deciding what to pursue. Follow promising discoveries wherever they lead when you have good reason to expect a consequential gain in understanding. An available extension creates no obligation to pursue it. An investigation may reach its most valuable conclusion almost immediately or develop through several generations of mathematics. Compaction limits the session. It says nothing about how much mathematics the inquiry deserves.

## Start from the question's full meaning

Find out early whether the question is already answered. [Recovering, explaining and defending that answer](README.md#recognizing-when-we-have-enough) may be the whole commission.

Read the motivation and proposals alongside their attempted formalizations. Keep track of the difference between what the commission is asking and what a particular model happens to express. A worked example may reveal an important distinction without defining the limits of the inquiry. Let the question determine the scale of the work: a small separating example can illuminate a broad investigation, and an early successful theorem can open a larger one.

Make serious alternatives available. A mathematical construction can come before an application; an original record can expose a distinction the mathematics has missed. In either direction, explain where meaning, admissibility, laws or observations are supplied. An organizational membership relation, for example, does not by itself establish adjacency or transfer. A type that excludes every defective instance may have excluded the very question we wanted to ask.

Earlier work, including the historical Books, is material to examine and possibly reconstruct, never an authority over the mathematics. Read its actual definitions and general results before concluding that machinery is absent. Follow a missing foundation to its natural mathematical home. Earlier decisions, endorsements and preferences, the Owner's included, carry no mathematical weight: an idea stands on its warrant. Preserve the [adopted comparison source](SOURCE_AND_EVIDENCE.md); develop proposed changes separately so their consequences remain visible. When the adopted Lean is wrong, a minimal witness shows it, stated as a limit in the corpus. No one's ruling is needed, the Owner's included. A release carries the correction when one is made.

## Learn theories as theories

Read motivating problems, explanatory prose, definitions, central constructions, proofs, examples and disagreements together. Understanding why a theory was developed can change our questions before we identify a theorem to use. Established terminology and conceptual structure are useful resources, as are differences between a theory's intended use and ours.

Direct use, specialization, adaptation, inspiration and a demonstrated mismatch are all informative relationships. Cite the actual source and inspect its hypotheses. A familiar word or a similar formula is a reason to investigate a connection. A proof, construction or counterexample can establish what that connection amounts to. Historical novelty is not a goal of the inquiry.

## Develop the mathematics the inquiry earns

Use Lean to expose the content of definitions and test consequential claims. Open important declarations with `#check` and `#print`; inspect their bodies, fields, coercions and assumptions. Examine a populated use as well as the general statement. A theorem may be correct because its conclusion was already supplied in a premise. That can be a useful interface or conditional result when described honestly, but it leaves the construction or justification of the premise open.

Explore operations through what they act on and preserve: composition, transport, information loss, factorization, order of application and conditions for converses. Operations on a subject, its description, an organization, a possibility family and a question may express different changes. Shared values and shared witnesses can support different composition laws. Nonemptiness, compatibility, correlation, completeness and independence often do important work.

Develop connected constructions and proofs when their relationships matter. Keep rival meanings distinguishable in experimental modules or namespaces. Try boundary cases and adverse examples that can change the conclusion; a failed converse may point to a useful weaker theorem. Use a focused result to reopen the larger question: explore what its assumptions leave unexplained, how a rival account changes the picture and what further mathematics would make the subject more intelligible. Let simplifying assumptions become objects of investigation as their consequences emerge.

For an executable claim, distinguish a specification, existence of a witness, construction or search, checking and downstream use. Exercise the claimed path, including admission and refusal. Where cost matters, identify the input class and what work is counted, and relate that model to the implementation. An execution failure or resource refusal has its own meaning; it does not establish mathematical impossibility.

## Use tools and independent perspectives where they help

The [Lab capability directory](../CascadeLab/CAPABILITIES.md) describes the available instruments, examples and limits. The [environment guide](ENVIRONMENT.md) explains source selection and runtime reuse. Reusable tools should free attention for mathematics. An independent small enumeration, another generator or a different representation can expose a shared assumption more effectively than another full implementation. Choose methods for the difference they can reveal.

The corpus and the foundation are searched together. `search_theorems` finds declarations by name, by statement or docstring, and by shape; `trace_dependencies` shows what a result rests on and where it is used; generated views show a declaration with its hypotheses, limits, users and applications. A lookup hit, import or equal printed type does not establish a mathematical relationship. The [inheritance tools](../CascadeLab/docs/INHERITANCE_REVIEWER.md) help locate earlier statements and proof dependencies in the adopted foundation, and in an earlier one when asked explicitly. Distinguish direct proof reuse from specialization, a new proof of the same statement and an analogue.

Before introducing a definition, you can ask whether the foundation or corpus already has it under another name: `existing` with `["name", …]` or `["file", …]`, read-only ([existing mathematics](../.claude/specialists/EXISTING_MATHEMATICS.md)).

A missing instrument may justify an isolated [Lab extension](../CascadeLab/PROCEDURE.md). Keep the mathematical need visible and reuse existing capabilities. Native mathematics remains usable without the Lab. Technical maintenance rules govern tool changes; they do not prescribe the investigation.

Use subagents for focused investigations within the larger inquiry: developing a substantial rival account, learning a theory, examining inheritance, constructing mathematics or challenging an interpretation. Give them enough of the question and source to form their own views and to discover that their starting questions need to change. Separate contexts and independent case draws help different assumptions come into view. A critic can develop new mathematics, agree with a result, or show that the framing itself needs to change.

Claude leading the commission keeps the broad mathematical vision in view. Bring contributors' results into conversation with one another and with the original motivation. Follow the agreements, disagreements and unexpected connections into further investigation and connected Lean development. The completed question of one contributor can open substantial work elsewhere in the same commission. Contributors' scopes can change as the mathematics develops; there are no standing positions or fixed review teams.

<a id="original-records-and-independent-case-family-discrimination"></a>

## Explore with independent case-bank draws

Independent random draws from the case bank are one of Phase A's primary research tools and are strongly encouraged throughout exploration. The bank is an instrument of discovery and challenge, not a check applied once the mathematics is finished. Use draws while forming questions, developing rival interpretations and building mathematics. They help us escape the peculiarities of a repeatedly worked example, expose assumptions, discover distinctions and encounter questions the current model does not invite us to ask. Return to fresh families as the ideas develop. Encourage independent contributors and critics to draw their own families and form their own readings; a second reading of shared cases offers a different kind of comparison.

On the research server, a draw is one call: `bank_draw` (MCP) or `cascade-lab bank draw` (CLI). It returns the reader packet and its provenance, so a lead, subagent or critic can draw whenever a question arises. Keep the returned request id; retrying with it never draws twice ([server guide](../CascadeServer/README.md#for-researchers)).

The bank is organized into casebooks as well as the whole: collections gathered by intellectual concern, such as measurement and inquiry, with situations from houses and from laboratories, surveys, archives and history. `bank_catalogue` describes them. Reading is different from drawing. A few cases read at random from a casebook (`bank_find` with `casebook`), or found by topic, are material to think with: the reading is recorded so you won't later count those families as unseen evidence, and it spends nothing for anyone else. A draw (`bank_draw`, from the whole bank or with `casebook`) uses independent families to examine a claim. They are then excluded from later draws in your line of work and for that claim, and other commissions can draw them again. When a concrete situation sharpens a question during your work, it can become a case (`bank_add`, or the banker's CURATE mode), kept to the situation and its questions so it can still teach something you did not anticipate.

Bring a neutral exploratory question or a provisional interpretation to a draw, and let what you encounter change it. When testing a particular claim, write it down before opening the cases so the comparison remains intelligible. Draws use the Gen 9 population and its sampler (a casebook draw records its exact population), with the available exposure and eligibility information. A varied handful of families from the whole bank, or from a casebook close to the question, can be a useful start; choose further draws for what they can teach. There is no fixed sampling quota or prescribed research sequence, and exploratory work can continue while its conclusions remain provisional.

Let a reader encounter the original descriptions and neutral questions before the proposed encoding and its answers. Compare three things: what the record warrants, what the formalization adds, and what Cascade returns. Laws, identity assumptions, completeness, intended meanings and candidate families may be doing work that a matching verdict conceals. Preserve inconvenient, inconclusive and inapplicable cases. A case that changes the account becomes a regression; different eligible families can then challenge the repair.

A case is a situation in the world, and a witness is a Lean construction. A case that suggests a counterexample can lead you to build a witness; the case is then exposed for that witness and is never independent evidence for it. Generated mathematical examples and native regressions remain useful alongside original cases. They answer different questions and do not become independent population draws. Avoid selecting or redrawing until the answer is favorable. Keep enough source, sampler and exposure information to describe the comparison honestly.

The sampler is public; the narratives and real ledger are in [protected storage](../ledger/README.md). Existing tools support private reader packets, isolated branches and reconciliation. The bank guide explains access, sampling and exposure records. If access is unavailable, say so and keep the comparison open while pursuing the mathematics available to the investigation. Describe independence and freshness in light of the actual exposure information.

## Where the work goes

Think, speculate and write freely. Nothing obliges you to record as you go, and no record has to exist for the thinking to count.

Mathematics you establish or state precisely has a route into the corpus: a definition, a theorem, a conditional result with the unsettled statement as a hypothesis, a limit with its witness, or an open statement as a `Cascade.Wanted` constant. Write it at its home in the commission's revision yourself; no specialist is needed. The Formalizer can develop it, and the Archivist can find its home or tell you the corpus already holds it, or a more general form of it. `proof_wanted` and `sorry` are free in your workspaces and are not maintained. <!-- needs: recording into corpus revisions of modules, Cascade.Wanted, and generated declaration, scope and open-statement views (DESIGN §§4, 5, 9, 10) -->

"Not yet recordable" is a successful result. A return may keep a question that cannot yet be stated, an argument without a formal counterpart, an analogy or an abandoned approach and what its failure teaches, if you want them kept. It need not be complete. A precise obstruction to a formulation is itself a finding.

When you change something foundational, the revision machinery and the dependency views show what rested on it. Exposed dependents are information, not an assignment. Follow one when it bears on your question or looks mathematically interesting; the lexicographer can say whether a dependent used the sense that changed, and the architect what the dependent actually rests on.

Leave a thread open when following it would add little or take the work into a separate inquiry. A formal proof settles its statement, not every question that motivated it.

## Ending a run

Any new mathematics belongs in the commission's revision. The lead's openings return is optional: thinking only, no account of the run, and never shown to a successor. [Explain](README.md#explaining-results) the outcome to Will in the conversation, naming the existing or changed declarations, any relevant revision or the outside result that answers the question. Phase A can include synthesis, generalization and complete proofs. Start Phase B when development against the corpus and composition into coherent theory would advance the work.

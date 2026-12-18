# Decisions: Lean as the sole maintained mathematical source

This file records what Will has settled, what remains for implementation, and what still needs his authorization. It accompanies [DESIGN.md](DESIGN.md), [IMPLEMENTATION.md](IMPLEMENTATION.md) and [INVENTORY.md](INVENTORY.md). The design was developed with Claude and reviewed with ChatGPT over 17 December 2026. On that day Will approved the destination architecture, the implementation sequence and the ten decisions below, together with the final corrections listed after them.

**Principle.** The environment bears the cost of maintaining mathematical coherence so that investigators are free to investigate.

## Settled decisions

| # | Decision | Settled |
|---|---|---|
| 1 | Separate the commission registry from the card store | Yes. Choose the simplest architecture that establishes operational independence and recoverability; a separate service is not required (DESIGN §7). |
| 2 | Open mathematics | `Cascade.Wanted` is the maintained representation of open mathematical statements. `proof_wanted` stays available as development scaffolding and is not tracked (DESIGN §9). |
| 3 | Corpus | One coherent research corpus in `CascadeMemory/`, organized by mathematics, with mathematical module names, keeping the distinction between adopted foundation and corpus (DESIGN §3) |
| 4 | Historical search | Deliberate, and separate from mathematical retrieval. A successor investigation cannot retrieve its own predecessors' lead openings, including through a specialist. Will, the commissioning companion where relevant, and authorized recovery and preservation work keep access. Unrelated inquiries follow the existing access, independence and exposure rules. Returns carry no archive or maintenance obligation (DESIGN §4, §5). |
| 5 | Authored theorem readings | Eliminated. Authored text is limited to the necessary interpretation of primitives, modelling conventions and clarification of terminology. Ordinary proof comments stay (DESIGN §3). |
| 6 | Revised guidance | Adopted after reconciliation with the mechanisms actually built. Until then it stays staged, not live. |
| 7 | Freeze | The readiness conditions are approved. The switch and the freeze happen together once the conditions are demonstrated (DESIGN §7). |
| 8 | Conversion spending | The mechanical conversion runs first, and representative families are measured, before Will is asked to authorize the full conversion spend (IMPLEMENTATION). |
| 9 | Losses | Genuinely consequential losses come to Will as grouped decisions. Dispositions account for each part of a mixed record (DESIGN §12). |
| 10 | The inherited store | Removed from the live environment after successful conversion and verification. Old public links resolve to a static archive that keeps the original access boundaries (DESIGN §7). |

## Final corrections, settled with the decisions

- **`Wanted` and discharge.** A proof of P discharges a hypothesis P. A proof of ¬P discharges a hypothesis ¬P. A refutation of P leaves theorems conditional on P valid: it establishes neither their conclusions nor the negations, and those results are kept for what they show would have followed. A proof under extra conditions is a conditional result. An equivalence between open statements answers neither. Structural matches are leads, and views assert only what the mathematics establishes (DESIGN §9).
- **Evidential rule, deliberately refined.** A mathematical implication, an equivalence of definitions, or an impossibility or separation is established by proof, or by theorem and witness. Fidelity of a statement to the intended claim is a question of fidelity. Adequacy of a model to a class of situations needs independent case-bank draws and substantive independent review under the existing standard; a concluded sealed examination supplies the draws. That a situation satisfies the premises rests on evidence about that situation. Implementation needs implementation verification. Draws are not a prerequisite for purely mathematical questions. Mixed questions are resolved part by part. There is no new classification exercise or approval ceremony (DESIGN §9; staged `GUIDANCE/README.md#conclusions-and-resolution`).
- **Specialists.** Ordinary contributions need no specialist. Consultations are optional, including the Migration Assistant for porting. Juries are available for consequential replacement in Phase C where wanted. ENACT keeps its established scope. Equivalence consolidation is required, and either the Lexicographer or an investigator able to do it may carry it out. The compaction stop with Archivist preservation remains an operational safeguard (DESIGN §5).
- **Explanation.** Reference material is exact. Generated teaching material is traceable, with interpretation and assumptions distinguishable. Ordinary conversation is free. There is no sentence-level citation requirement. The requirement for mathematical representation concerns the maintained corpus (DESIGN §6).

## Continuous consolidation, settled later on 17 December

Will accepted the assessment of the proposal *Continuous Mathematical Consolidation*, with the clarifications below and decision 21 that followed. The work goes into CE-38 and CE-39. There is no separate commission ([IMPLEMENTATION.md](IMPLEMENTATION.md#continuous-consolidation-amendments-to-ce-38-and-ce-39)).

| # | Decision | Settled |
|---|---|---|
| 11 | Rename and relocation | Permanent capabilities to rename declarations and namespaces and to relocate modules are built **before** CE-38 reorganizes the corpus by mathematics, so the reorganization exercises the mechanisms that stay (DESIGN §12, permanent mechanisms). |
| 12 | Preservation under renaming | Verification establishes that a rename preserved the mathematics *under the intended renaming*, including every reference in dependent declarations. A name-blind digest comparison isn't enough on its own (DESIGN §12). |
| 13 | One population | Canonical searches of the corpus read one current mathematical population: the adopted foundation and the corpus at its current revision. Coverage limits are stated in every answer. Mathematics under active investigation stays reachable on deliberate request, and historical copies never re-enter ordinary results (DESIGN §4). |
| 14 | Currency | Refreshing the indexes and showing whether an answer is current are infrastructure responsibilities, not specialist procedures (DESIGN §6). |
| 15 | Sweep | The sweep drops generated declarations and noise-prone matches as recommended. CE-38 investigates whether extending the existing pattern search makes a separate Loogle self-index unnecessary, and builds the self-index only if it doesn't (DESIGN §12, stage 3). |
| 16 | Callable tools | `existing` and the other reusable consolidation capabilities become first-class Lab tools where that fits their use (DESIGN §12). |
| 17 | Opening leads | The Architect and the Lexicographer start work with a concise, current, mechanically generated set of leads relevant to their assignment. How they investigate those leads is their call. Nothing is required of them about the leads: no marking, reporting or coverage obligation (DESIGN §5). |
| 18 | Archivist | The Archivist uses the same tools for its particular assignments and acquires no general consolidation remit. |
| 19 | Lexicographer | The Lexicographer's charter widens to the vocabulary of formalized mathematics: names of declarations, namespaces and modules, and the glosses, kept to one current vocabulary, mechanically discoverable and repairable. It does not extend to stabilizing every interpretation during investigation. |
| 20 | Where it lives | The permanent mechanisms and specialist responsibilities are written into the guidance and tool documentation that outlive the commissions, not only into commission briefs. |
| 21 | Commission labels | Once CE-38 has completed the reorganization, the corpus integrity check refuses a commission label in any module path or namespace of the canonical corpus. Labels are the registered commission IDs in any spelling, not broad naming heuristics. Commission workspaces and revisions are not checked. Commission numbers identify episodes in the development of the mathematics, not elements of its structure, so there is no reason to permit their reintroduction (DESIGN §6). |

Implementation stays proportionate. It reuses the CE-36 machinery, and testing and expense stay reasonable.

## Mechanical infrastructure and mathematical orientation

Will accepted the assessment of *Mathematical Orientation and Progressive Disclosure* on 17 December, with the decisions below (29–33 settled after review). The work stays within CE-39 ([IMPLEMENTATION.md](IMPLEMENTATION.md#mathematical-orientation-amendments-to-ce-39)).

| # | Decision | Settled |
|---|---|---|
| 22 | Mechanical infrastructure | The infrastructure that organizes, examines and exposes the mathematics is mechanical wherever possible. That covers vocabulary inventories, structural analysis and opening leads, the landscape and development views, statement extraction, classification, dependency analysis, ranking and navigation, and search indexes, refresh, currency and invalidation. It makes no model calls and keeps no separately maintained description of the mathematics. Its contents are generated from the Lean, the primitive glosses, the corpus's mathematical organization and mechanically extracted relationships. Mathematical judgment stays with the agents doing the investigation (DESIGN, opening). |
| 23 | Orientation | A compact and an extended landscape, a budgeted development view, and read-only `landscape` and `development` tools, available to investigators, specialists and the commissioning companion (DESIGN §4, orientation). |
| 24 | Search | Ranked word search over names, glosses, docstrings and statement constants. Model-written readings and embeddings are removed from the authorized scope. A shortfall in mechanical orientation or retrieval is reported as a specific deficiency for a separate decision, after better organization, ranking, terminology or navigation have been investigated. |
| 25 | Sizes | The actual sizes are measured after CE-38, and the delivery budgets are set from the measurements. |
| 26 | No repetition | Automatic delivery doesn't repeat large orientations. The general landscape isn't repeated across a participant's follow-up assignments, and isn't delivered to dispatched workers (see 31 for opening leads). |
| 27 | Case-bank protections | Orientation and every retrieval path preserve existing protections. Under decision 33 this needs no filtering of the corpus, because the corpus refers to no case. A declaration's applications are read by an access-controlled bank query, withheld where the bank's rules withhold them, and recorded as exposure when shown. The landscape and development views carry at most counts (DESIGN §4). |
| 28 | Acceptance | Measured sizes, five ordinary-language questions answered by a fresh agent with the compact landscape and read-only tools, a non-repetition check and a synthetic-bank protection check. No harness. |
| 29 | Invalidation | A change to any generator, extraction tool or configuration they read invalidates and regenerates the artifacts that depended on it. `current` reflects code and configuration as well as the corpus revision and foundation build (DESIGN §6). |
| 30 | Named populations | Naming a workspace or revision confers no access to it. It is read only where the caller could already read it, under the existing commission, participant, exposure and case-bank rules (DESIGN §4). |
| 31 | Opening leads for dispatched specialists | Withholding the general landscape from dispatched workers doesn't remove the Architect's or Lexicographer's role-specific opening leads. They are delivered for each genuinely new assignment scope, keyed to commission, participant, scope and index revision, so a repeated scope gets only what changed (DESIGN §§4, 5). |
| 32 | Evidence | The case bank is the only maintained source of empirical evidence. Corpus declarations state mathematical premises and consequences. They never restate case facts, say whether a premise holds, or refer to a case (DESIGN §3). |
| 33 | Direction of reference | The case bank refers to the Lean, never the reverse. The corpus contains the mathematics. The bank contains empirical evidence, modelling correspondence, assessments of premises, applications and conclusions about the world, citing declarations by name and digest through its existing `claim_record`. An application to another case is not new mathematics because the case differs. New Lean is warranted only by distinct mathematical content, written with no reference to a case. Views show the relationship in either direction through access-controlled retrieval, with no duplicate references. Renames resolve through the survivor mapping at read time. There are no application declarations or application modules, and no separate conclusion store (DESIGN §§3, 4, 9). |

## Relationships recorded once

Will settled these on 17 December, generalizing decision 33. They reduce CE-38 and CE-39 rather than adding to them ([IMPLEMENTATION.md](IMPLEMENTATION.md#relationships-recorded-once-what-this-removes)).

| # | Decision | Settled |
|---|---|---|
| 34 | Principle | No declaration is created merely to record a relationship to existing mathematics. A **mathematical** relationship with distinct content is established in Lean. An **evidential or referential** relationship is recorded in its external store (case bank, Library, review store, Laboratory, conversion records), citing declarations by name and digest. A **mechanically derivable** relationship is generated when needed, never maintained. External stores reference and contextualize mathematics, and generated views expose relationships without creating maintained material. Useful corollaries and specialized formulations remain legitimate where they give real mathematical utility (DESIGN, opening). |
| 35 | Library | Where outside mathematics is already expressed in Cascade, the Library cites the existing declaration. A bibliographic correspondence needs no Lean. A formal bridge is warranted only when it establishes a substantive mathematical relationship between genuinely distinct formulations. |
| 36 | Specializations and settled `Wanted` | Maintained theorems are not manufactured to expose consequences mechanically obtainable from existing declarations. Settling a `Wanted` doesn't call for specialized copies of conditional theorems. Where a hypothesis has become unnecessary, the theorem is consolidated, the hypothesis discharged and its consumers migrated, rather than keeping both formulations (DESIGN §9). |
| 37 | Provenance across change | For a case-derived construction, the case's identity and empirical details stay in the bank, and Lean keeps only the necessary abstraction. Provenance and exposure follow renames and consolidation through the survivor mapping. Changed mathematics never inherits earlier validation: reviews, examinations and conclusions stand at the digest they examined. |

## Preservation and use

The coherence review clarified how the existing decisions apply during implementation. These checks belong to the four commissions below.

| # | Decision | Settled |
|---|---|---|
| 38 | Recover the original use | Carry verified renames, translations and instantiations through one resolver. A survivor name alone cannot establish identity. Preserve exposure across changes and keep validation at the evidence it examined. |
| 39 | Preserve reasoning | Account for every deletion. Use different proof dependencies as leads to valuable independent arguments. Losing one proof route does not establish loss of the conclusion. |
| 40 | Recover mixed material | Apply the per-part dispositions to subject accounts, objections and inherited Lean commentary as well as cards. Recover substantive arguments and open questions before removing their old homes. |
| 41 | Demonstrate usefulness | Use the existing ordinary-language questions to demonstrate discovery of adjacent mathematics. Use the existing fresh-reader checks to vary the question, observation, grounds and possibilities. An accurately identified limit of the model is a meaningful result. |

The [implementation plan](IMPLEMENTATION.md) assigns these checks. Consolidation tools generate the migration evidence. Specialists supply judgment where it matters. No new reporting or testing programme follows.

## Approved engineering plan

The four commissions in [IMPLEMENTATION.md](IMPLEMENTATION.md#the-four-commissions) are approved as the engineering plan, subject to the actual commission numbering and CE-36's final integrated state:

- **CE-37:** commission registry;
- **CE-38:** coherent corpus;
- **CE-39:** permanent mechanisms and instruction revision;
- **CE-40:** transition.

**No commission has been issued.**

## Still to be authorized by Will

| When | What |
|---|---|
| Opening each commission | Its issue and brief |
| During CE-37, CE-38 and CE-39 | Merging guidance, specialist definitions and infrastructure changes under ENGINEERING.md §5. Any proposed foundation change, and any adoption. |
| Before the switch | Confirmation that readiness has been demonstrated. Activation of the staged instructions, including the account copies of the phase skills. The freeze. |
| After the mechanical conversion and representative families | The full conversion spend |
| During conversion | Grouped decisions on consequential losses |
| After verification | Removal of the inherited store from the live environment |

## Not decided here

- The environment renames in DESIGN §13 remain open and are not part of this work.
- Phase D has entry instructions in the staged guidance, borrowing the Phase A skill's start and stop arrangements until it has a skill of its own. Registration and opening Phase D remain deferred until separately authorized. Removing the card editions must leave ordinary Phase C work and trial isolation operable.

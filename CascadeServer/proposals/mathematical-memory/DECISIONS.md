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

## Backup and recovery (Owner decision, 19 December 2026)

| Decision | Settled |
|---|---|
| The Owner's recovery-key drill is removed as a condition of CE-37, of host moves and of every migration. It supersedes the earlier requirement in DESIGN §7, the CE-37 brief and guidance. Cutover conditions that remain are the server's own: the latest scheduled backup succeeded, the off-server copy is current and byte-identical, the automated restore drill passed, and restoration and reversal are rehearsed. | Will, 19 Dec 2026 |
| Backup and recovery are automatic and need no Owner participation when they work; Git history is used wherever it recovers adequately; encryption remains only for material with a confidentiality reason (bank, secrets, restricted texts, readers' data). Plan: [IMPLEMENTATION](IMPLEMENTATION.md#backup-and-recovery-simplification-owner-decision-19-december-2026). | Will, 19 Dec 2026 |
| No private GitHub mirror of Commissions unless a recovery requirement the existing arrangement cannot satisfy is found. None is found. | Will, 19 Dec 2026 |
| Exposure of the preservation routes and participant attribution fields (`issuer_participant`, `requested_by`) through the gateway stands as approved. | Will, 19 Dec 2026 |

## Administration (Owner decision, 19 December 2026)

Will approved the administrative reassessment of 18–19 December with these decisions, as standing authorization. [ENGINEERING.md](../../../ENGINEERING.md) §§2, 5, 6, 8 and 9 carry them for engineers.

| Decision | Settled |
|---|---|
| Principle | Will directs the research and decides what Cascade asserts. The agents administer the environment and complete the ordinary consequences of approved decisions. Approval of an outcome authorizes its implementation, verification and ordinary follow-through. Agents finish their own administration and leave unfinished work discoverable; Will never relays, remembers outstanding tasks or ratifies an implementation choice an approved decision determines. The relay test and the encounter rule apply. |
| Engineering authority | Implement approved designs, make ordinary engineering decisions, amend investigator-facing tools, maintain instructions, repair defects, merge verified PRs after CI and deploy merged commits through Cascade Ops, including inherited work and other agents' work. |
| Spending | No spending threshold, no routine cost estimates, no expenditure checkpoints for ordinary commissions. Server plan, provider and other new financial commitments stay Will's. |
| Publication | Public is the default for all Cascade material that is Will's to publish, including workspaces, returns, experimental inputs, the 46 files of #473 §3, CE-36's raw inputs and the pre-Lab archives. Safeguards remain only for credentials and secrets, third-party rights, and blinded experiments or protected evaluations, for as long as they need it. Never ask Will again whether he is comfortable with his own work being public. |
| Commission lifecycle | `stopped` is the ordinary final state; `closed` stays for historical compatibility and exceptional immutable records. No routine closure, no Owner-only gate: leads and successors administer states. Engineering commissions owe no preservation of mathematics. The historical backlog is cleared after checking what is finished, without Will reviewing dispositions. |
| Workspaces | Specialists and leads retire their own workspaces when finished. Engineering and successors retire inherited ones once required material is recoverable; a citation alone is not recovery. Recovery and replay workspaces stay while conversion may need them. |
| Preservation and conversion | No retrospective mass Archivist passes into the outgoing card store. CE-40 inventories historical A/B/RR returns mechanically, including those before `UNCOVERED_SINCE`, and accounts for substantive losses through the grouped conversion-loss process. Historical preservation obligations are not carried into the destination. Freeze readiness, reversal and mathematical acceptance safeguards stay. |
| Operations | The four Cascade Ops tools move to Always allow once their safeguards are verified. The deploy guard comes first: no interference with active research or concurrent deploys; overriding it is break-glass. Failed or stale backups and other failed scheduled operations become GitHub issues labelled `alert`, deduplicated and closed on recovery. The backup simplification is completed. |
| Instructions and commissioning | One authoritative source for instructions: the Phase A and B skills live in the repository, and the account-level skills become stable stubs that point to them. The registered brief is canonical: no duplicated GitHub brief, no repeated verification, no routine Owner lists. The engineering launch template carries standing merge and deployment authority. |
| Historical archives | The six pre-Lab archives' absence is a recorded coverage limitation unless they are readily obtainable. Nothing waits for them. |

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

## Editions, the mathematical namespace and automatic migration

Will accepted these on 17 December, after two consultations with Claude and a review with ChatGPT. They began with a missed version number and ended with a single capability: calculating, examining and, in important cases, formally verifying the relationship between any two revisions of the mathematics (DESIGN §§13, 14). The work is spread across CE-37 to CE-41 ([IMPLEMENTATION.md](IMPLEMENTATION.md#editions-and-automatic-migration-amendments-to-ce-37-to-ce-41)). No new consultation is needed.

| # | Decision | Settled |
|---|---|---|
| 42 | One source tree | The destination is one mathematical source tree in `WillWhittakerDHP/Cascade`: one Lake package holding mathematics only. CascadeDev remains the development environment (DESIGN §14). |
| 43 | Namespace | `Cascade` is the common mathematical namespace, regardless of adoption status. This includes the mathematics inherited from the adopted releases, whose other top-level namespaces move under `Cascade` in the unifying edition (DESIGN §13). |
| 44 | Names and module paths | Declaration names express mathematical identity, so adoption never renames a declaration. Module paths are locations, relocatable by verified migration, with no compatibility promise. This replaces the former DESIGN §13 provision that a corpus module path is a public name (DESIGN §13). |
| 45 | Temporary module root | Lean 4.36.0 resolves an import by its first component, in the first search-path entry that has it. This was verified in `src/Lean/Util/Path.lean` and by experiment. So, until the unifying edition: corpus declarations take their final `Cascade` names in CE-38; corpus modules keep the root `CascadeMemory`, with paths that differ from their final ones only in that component; and a final-name disjointness check refuses collisions with the foundation's planned final names. The unifying edition applies the prefix substitution as a verified migration. The mathematics is organized once (DESIGN §14). |
| 46 | The whole body | CE-38 designs the organization of all of Cascade. The foundation's planned final organization is recorded as a migration plan and checked against 1.0.1 without editing it. The Architect's structural tools can display the prospective organization, with planned final names (DESIGN §14). |
| 47 | Editions | An edition is an immutable, reproducible revision of the mathematics: a tag, its runtime bundle and its version-registry entry. An ordinary edition is the whole of `main` at the selected revision. An exceptional exclusion is permissible where it is mathematically justified, provided the edition's dependency closure is checked mechanically. The edition manifest of library roots is the only authored release artifact (DESIGN §14). |
| 48 | Engineering components | Mathematical releases are separated from the Audit, executables, benchmarks, controls, clients, tests and other engineering components. Those keep their own versions and never produce an edition (DESIGN §14). |
| 49 | Authority | Changes to mathematics in earlier editions eventually become ordinary changes to the current mathematics, subject to the ordinary integration arrangements. Will retains exclusive authority over edition adoption. The entire existing Owner authority boundary stays in effect until Will expressly activates the replacement arrangements. Until then the integration gate refuses M2 or M3 changes to adopted declarations outside a candidate. The gate enforces that boundary and does not replace it (DESIGN §14). This amends decision 3's "keeping the distinction between adopted foundation and corpus" for the period after activation. |
| 50 | Foundation and corpus | They stop naming separate mathematical bodies at the unifying edition. The relevant distinctions are then an edition and the current mathematics (DESIGN §§3, 13). |
| 51 | Commissions | **Commissions** is the name of the operational facility (commissions, participants, returns, operational records), not Registry. The coordinated environment renaming follows CE-41 (DESIGN §13, IMPLEMENTATION step 17). |
| 52 | One comparison engine | One mechanical function compares two revisions, given their facts and the migration evidence between them. Relocation verification, integration assessment, workspace synchronization, the edition comparison and toolchain compatibility all use it. It makes no model calls (DESIGN §14). |
| 53 | Compatibility classes | M0 identical, M1 verified migration, M2 checked restatement or strengthening (75–76), M3 changed or removed. M3 means a demonstrated formal difference without evidence of preservation, not a demonstrated change of meaning. **Unresolved** is a separate status with recorded reasons. It never becomes demonstrated preservation or loss, and the coverage statement reports it (DESIGN §14). |
| 54 | Axioms, computability, attributes | Non-standard axioms stay refused. A newly required permitted axiom raises a comparison to at least minor. Lost computability is M3 unless Will rules an exception. Attribute changes that affect consumers' proofs are reported, and make an M1 change minor (DESIGN §14). |
| 55 | Endpoints decide | The class comes only from comparing the endpoint revisions. Migration history supplies evidence for relating the endpoints, never a class (DESIGN §14). |
| 56 | Matching digests | A structural match between a removed declaration and a new one is a lead. It proposes a mapping, which is verified like an intentional rename before it counts (DESIGN §§12, 14). |
| 57 | Migration composition | Every integration writes a ledger entry, with directional M2 recovery witnesses pinned at their revision. Entries compose between editions. Deliberate reuse of a name is permitted. Automatic migration never crosses an incompatible reuse. An edition promises consumers what DESIGN §14 lists, and nothing about their proofs beyond M1 (DESIGN §14). |
| 58 | Version number | Three digits are retained, and the proposed number is calculated. Patch preserves the prior body with no additions. Minor covers additions, verified migrations, newly required permitted axioms and attribute changes. Major covers consequential restatements, changes or removals of previously adopted mathematics. While anything is unresolved, no number is calculated, only a lower bound. Changes made and undone between editions have no effect. The first post-conversion edition's number is established by the comparison, not assumed (DESIGN §14). |
| 59 | First comparison | The first comparison's population is 1.0.1's mathematics, excluding the `Audit`, `tests`, `controls`, `bench` and `clients` components and including `Cascade.Cases`. Inclusion obliges the comparison to account for what happens to a declaration, not to retain it (DESIGN §14). |
| 60 | Events | Changes to mathematical content are assessed whatever kind of commission made them. A required check runs on pull requests into `main` before integration. The server's refresh runs after any integration, edition or build change, toolchain change, or tool or configuration change. Ordinary additions and changes whose preservation is mechanically established need no model (DESIGN §14). |
| 61 | Automatic dispatch (amended by decision 68) | When an eligible residual question arises, the existing session machinery requests a fresh specialist of the appropriate kind automatically, as it does the Archivist for preservation. It is bounded by the commission's authority: one dispatch per question per session, with an evidence packet of bounded size. Two routes: the active commission, and the engineering session for questions with no commission. Scheduled invocation is left for future consideration. There is no hosted or paid automatic invocation. Where dispatch is unavailable, the question survives for the next eligible session. CE-39 establishes that the existing mechanisms produce this reliably before anything more elaborate is considered (DESIGN §14). |
| 62 | Blocking and visible | Integration is refused for incoherence or lost evidence: the corpus checks, broken callers in `main`, cited declarations vanishing with no ledger entry, a change whose own comparison is unresolved, and the transition gate of decision 49. Everything else is made visible for later examination (DESIGN §14). |
| 63 | Synchronization | Workspaces stay pinned until their investigator synchronizes. Synchronization presents a verified migration plan and applies it only when the investigator does. Active work is never rewritten silently (DESIGN §14). |
| 64 | Toolchains | Lean and Mathlib releases use the same engine and events: a trial build, a comparison expected to be all M0, and residual questions dispatched to the engineering session. This is not a separate monitoring project (DESIGN §14). |
| 65 | Self-report | The machinery reports, automatically, how much work was completed mechanically, how much required a model, and what prevented the remainder from being mechanical, with how each case was resolved. Only recurring settled deterministic remedies suggest operations (decision 85). The report counts items, not tokens, workers or cost. The environment should get cheaper to operate as its mathematics is better understood (DESIGN §14). |
| 66 | Edition preparation | Phase C judges whether to recommend an edition and what it includes. Once authorized, the Migration Assistant, invoked through the edition machinery, prepares and checks the candidate, builds the migration package and computes the proposed number. Will adopts (DESIGN §14). |
| 67 | Commissions sequence | CE-37: revision identity independent of repository location. CE-38: comparison engine, permanent mathematical organization, migration evidence and verification. CE-39: event integration, automatic assessment and dispatch, synchronization, the generated edition comparison and the self-report. CE-40: complete accounting against 1.0.1. CE-41: unified mathematical source, edition production and activation machinery. Phase C judges the first post-conversion edition. Reassess the working environment after CE-41 before scheduling coordinated renaming (decision 87). |

## Specialist routing and callable operations

Will accepted these on 17 December, after an assessment of the Migration Assistant and a review with ChatGPT. What began as automatic invocation of one specialist turned out to be a general capability: directing each eligible unresolved question to the specialist suited to it. The Migration Assistant is the first deliberate example of separating what a specialist calculates through reasoning from what ought to be a program ([IMPLEMENTATION.md](IMPLEMENTATION.md#the-operations-commission)).

| # | Decision | Settled |
|---|---|---|
| 68 | Routing by kind | Decision 61 is amended. An eligible residual question goes automatically to the specialist suited to its kind. Names and intended successors go to the Lexicographer. Equivalence of formulations goes to the Formalizer. Preservation of what was needed goes to the Critic. The Architect is available for dependency reasoning. That automatic route stays dormant until a producer supplies such a requirement. Why something no longer compiles or executes, and whether it can be carried into the next edition, go to the Migration Assistant. The kind is the one the self-report records. A specialist given a question of another kind returns it as a referral. Everything else in decision 61 stands (DESIGN §14). |
| 69 | Expertise and authority | Routing identifies expertise and never grants operational authority. A dispatched specialist inherits the dispatcher's commission and authority ceiling. Issue a fresh participant ID with the question key as purpose. Attribute returns, contributions and exposure separately. Defer if identity cannot be issued. A fresh identity cannot remove prior exposure. A mathematical investigation that meets an engineering problem acquires no engineering privileges: engineering operations are returned as warranted actions (DESIGN §14). |
| 70 | A general mechanism | The routing is not designed exclusively around migration. Any mechanical operation producing residual questions with a kind, key and evidence packet can use it. No such extension is commissioned now (DESIGN §14). |
| 71 | Callable operations · deferred | Retain the proposals for reconciliation, deploy planning, upstream and pin checks and candidate evidence assembly for the [post-CE-41 examination](IMPLEMENTATION.md#workspace-reassessment). Decide what still merits a separate operation then. |
| 72 | Result shape | Every operation's result separates three questions: whether it ran, what it established, and what action is warranted under whose authority. An examination that finds a discrepancy, or a trial that establishes incompatibility, succeeded. Show inputs, coverage, exclusions and a way to inspect the evidence. Separate refusal, interruption, execution failure and a negative finding. Retry only recoverable execution failures. Release rule 1 is unchanged (DESIGN §14). |
| 73 | The operations commission · deferred | The proposed inventory, common operations and shorter runbook await reassessment. The Migration Assistant retains DEPLOY and RECONCILE. CE-38 applies decision 72 directly. CE-39 owns the toolchain event source. Neither requires CE-42. |
| 74 | Other specialists | The examination covered all nine specialists. Retain all nine, simplify the procedures as their replacements become available, and assess actual use after transition. No separate modernization commission. |

## Specialist review and mathematical preservation

Approved by Will following the independent consultation. These amend the preceding decisions within the existing sequence.

| # | Subject | Decision |
|---|---|---|
| 75 | Recovery under M2 | Pin the checked transformation and its direction. For theorems start with instantiation and explicit premise transformations recovering the old use from the new. For constructions check bodies and operations at aligned scope. Mutual provability of closed theorems alone warrants neither M2 nor consolidation. Preserve all binder constraints, including instances. Only a verified two-way relationship supports interchangeability (§§12, 14). |
| 76 | Context and accounting | M0/M1 require the definition closure under the applicable mapping. Expose local identity with upstream changes and distinguish proof grounding. Account for every source declaration, losses and gaps included. A changed digest alone does not establish semantic loss. |
| 77 | Delivery | Compute completely where practical. Return the smallest sufficient answer, offer relevant detail and keep full evidence inspectable. Deliver bounded, nonrepeating matches and leads at the point of use. Delivery, examination and disposition differ. Exposure never assigns work. |
| 78 | Eligible dispatch | Route only unresolved requirements of authorized work by actual reason and kind. Test emitted routes. The hook automatically defers outstanding questions without blocking the lead, including at compaction. Keep once-per-session bounds, handoff, isolation and existing integration gates. |
| 79 | Independence | Restrict first views before delivery. Pin verdicts to examined digests. Protect blind case exclusions through migrations. Give jurors admissible integration facts while leaving independent reconstruction to them. |
| 80 | Common machinery | Evidence belongs in operation results and existing records of judgment. Keep Lean authoritative, generate structural exhibits, preserve actor attribution and remove superseded procedures. Measure reading and verification alongside mathematical understanding. No additional evidence store or background model execution. |

## Consolidation after CE-36 · 18 December

| # | Subject | Decision |
|---|---|---|
| 81 | Ownership and preservation | No unintended loss, duplication or substitution. Use Lean metadata and source ownership. Account for every affected authored declaration, including retained contributions. Verify surviving names and references under the intended mapping for merges too. |
| 82 | Withdrawals | Keep trial diagnostics and attribution in generated evidence. Record withdrawals from every round and reconsider by relevant declaration, resolution and build inputs. Route confirmed content discrepancies by kind. |
| 83 | Partial success | Report completed passes with blocked work as `blocked`, refresh the verified results and distinguish interruptions and missing coverage. |
| 84 | Independent transfer | Pin experiment inputs and restrictions before removing copies. Check dependency boundaries explicitly. Reconstruct experiments from one source as needed. |

CE-38 owns migration repairs before corpus compression. CE-39 owns persistent presentation and boundary checks. CE-37 retains its scope.

## Specialist consultation and engineering roadmap · 18 December

| # | Subject | Decision |
|---|---|---|
| 85 | Judgment and discovery | CE-39 separates question disposition, specialist-labelled response and independent discovery. Only recurring settled deterministic remedies suggest automation. Disputes and reframings leave the requirement open until settled or shown inapplicable. Challenges to the machinery go to its owner without repeat specialist routing on unchanged evidence. Counts are leads, never scores (DESIGN §14, decisions 65 and 78). |
| 86 | Specialist consultation | Retain all nine. After the first post-conversion Phase C return and an ordinary post-transition A or B return, compare traceable discoveries and costs, including independence, narrower or combined roles and missing capabilities. Protect bank access, sealing and blindness even for leads. Exposure alone creates no assignment. See [DESIGN §5](DESIGN.md#specialist-goals-and-deferred-work). |
| 87 | Workspace reassessment | After CE-41 examine the working environment and settle what survives before scheduling operations work or environmental renaming. Renaming may precede step 16. Preserve the tool-name mapping and identify breaks in comparability. |
| 88 | Provisional work | CE-42 through CE-45 are provisional planning labels. CE-44 depends on the consultation. CE-45 depends on the Phase D inventory after the first edition review. Either may be unnecessary. CE-46 onward remains unallocated. The [roadmap](IMPLEMENTATION.md#ce-42-roadmap) authorizes no issuance, restructuring, added automation or Phase D opening. |

## Approved engineering plan

The commissions in [IMPLEMENTATION.md](IMPLEMENTATION.md#the-four-commissions), with the amendments under decisions 67–88, are approved as the engineering plan, subject to the actual commission numbering and CE-36's final integrated state:

- **CE-37:** commission registry (Commissions), and revision identity independent of repository location;
- **CE-38:** coherent corpus, with the comparison engine, final namespaces under the temporary module root, and the organization of the whole body;
- **CE-39:** permanent mechanisms and instruction revision, with event integration, automatic migration assessment and dispatch, synchronization, the generated edition comparison and the self-report;
- **CE-40:** transition, with complete accounting against 1.0.1;
- **CE-41:** unified mathematical source, edition production and activation machinery.

Phase C judges the first post-conversion edition. CE-37 is open under [#489](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/489). Roadmap entries do not issue commissions.

## Still to be authorized by Will

| When | What |
|---|---|
| Opening each commission | Its issue and brief |
| During CE-37, CE-38 and CE-39 | Merging guidance, specialist definitions and infrastructure changes under ENGINEERING.md §5. Any proposed foundation change, and any adoption. |
| During CE-41 | Moving the mathematics into `Cascade`. Activating the edition arrangements (decision 49), which ends the transition gate. |
| After the first post-conversion comparison | Any exception to the calculated classification (for example, lost computability). Adoption of the first edition. |
| Before the switch | Confirmation that readiness has been demonstrated. Activation of the staged instructions, including the account copies of the phase skills. The freeze. |
| After the mechanical conversion and representative families | The full conversion spend |
| During conversion | Grouped decisions on consequential losses |
| After verification | Removal of the inherited store from the live environment |

## Not decided here

- Which [operations proposals](DESIGN.md#operations-proposals) survive the [workspace reassessment](IMPLEMENTATION.md#workspace-reassessment).
- Whether the [consultation](IMPLEMENTATION.md#deferred-specialist-review) warrants CE-44 and which Phase D gaps, if any, warrant CE-45.
- Which stable identifiers need to change during the coordinated renaming after CE-41, including whether any CascadeDev repository or path should change. The Laboratory assignments are settled in DESIGN §13. Track 1 is ToolBox and Track 2 is Bench.
- Scheduled invocation of the Migration Assistant (decision 61) is left for future consideration.
- Phase D has entry instructions in the staged guidance, borrowing the Phase A skill's start and stop arrangements until it has a skill of its own. Registration and opening Phase D remain deferred until separately authorized. Removing the card editions must leave ordinary Phase C work and trial isolation operable.

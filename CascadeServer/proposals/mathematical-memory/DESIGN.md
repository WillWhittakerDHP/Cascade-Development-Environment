# Cascade · Destination for mathematical memory and research

**Shared design for Will, Claude and ChatGPT · 17 December 2026 · Working proposal · Three separately authorized stages**

This is the working master for the reconstruction. Revise this file in place. The earlier master and mathematical memory notes in Will’s Library are reference copies. Use the draft pull request for disagreements and proposed changes. Once merged, follow this path on `main`. Keep one live specification.

**Design only.** This document grants no engineering authority. Each stage requires its own commission. Existing operating rules remain in force.

**Resume at [§12, population-wide consolidation](#12-population-wide-consolidation).** Consolidate the formal mathematics first. Every equivalence proof found or written triggers work on unification, migration and deletion. Keep prose recoverable for later reconciliation. Hold subject investigations. [§13](#13-naming-and-versioning) governs component names and adoption separately. The design branch remains the working master.

## 1. The decision in brief

Will wants a working reasoning system. An investigator should be able to take an actual situation, identify what the evidence warrants, discover what remains open, choose a useful next inquiry and revise an answer when its grounds change. A later investigator should be able to repeat that reasoning and explain its limits.

**Rebuild the mathematical memory alongside the existing deck. Adapt the surrounding environment.** Retain the working server, Lean tooling, structural instruments, case bank, Laboratory, Library, workspaces, history and recovery facilities wherever they serve. Change the representation, retrieval and editing of mathematics. Adapt the Atlas, investigator guidance and deployment work to that representation. Avoid paying for an interim renovation of the old card format if the replacement is proceeding.

| Will’s direction | Consequence |
| --- | --- |
| Keep close to reality | Judge the result by a worked inquiry, including what a mistaken answer would cost. |
| The cards should be mathematics | Established assertions need precise Lean grounds. Preserve unfinished inquiry without presenting it as established. |
| Reduce what must be independently maintained | Incorporate discoveries into coherent treatments. Generate lists and views. Remove obsolete documents from current use. |
| Minimize LLM work on the first pass | Inspect the formal population before imposing the old deck’s boundaries. Spend judgment where the machinery cannot decide. |
| Keep it reversible and affordable | Maintain a verified recovery copy on Will’s Mac, protect subsequent work, use bounded checks and learn from ordinary research. |

**Proposed defaults, open to challenge.** A maintained research corpus, identify the objects before assigning principal homes to declarations, shared provisional editing and three separately authorized stages. Claude has discretion over storage, packaging, APIs, indexes and algorithms. Explain material changes in cost, recoverability, mathematical meaning or everyday use before committing to them.

**Unsettled.** How much organization can be discovered automatically, which edits need independent scrutiny, and where human judgment remains essential. We can proceed with structural discovery while these questions remain open. No automatic composition of finished accounts is assumed.

[Worked inquiry](#2-a-worked-inquiry) · [Mathematical memory](#3-the-maintained-mathematics) · [Collaboration](#5-how-an-investigation-should-feel) · [Reconstruction](#6-reconstruct-from-the-mathematics) · [Recovery](#7-recovery-and-transition) · [Cost and testing](#8-cost-and-testing-limits) · [Commission roadmap](#9-commission-roadmap) · [What was demonstrated](#10-what-the-two-reconstructions-establish) · [Phase C](#11-phase-c-takes-up-a-subject) · [Next work](#12-population-wide-consolidation)

## 2. A worked inquiry

A buyer asks whether a shower can be ruled out as the source of a ceiling stain. It ran briefly with no one standing in it. The observer reported no fresh moisture below. The buyer is deciding whether it is worth arranging a follow-up.

> We saw no fresh moisture in the area we watched during the brief unloaded test. If we watched throughout and would have detected fresh moisture, we can rule out an explanation that requires us to see fresh moisture there during that test. A leak that needs weight on the base or takes longer to show up remains possible. A comparison under ordinary use could help decide what to investigate next. It would take further evidence to attribute the old stain to a particular source.

For the strict exclusion, the model must actually guarantee detection under the stated conditions. If detection is merely likely, a categorical exclusion is unwarranted. Preserve the observed report separately from the stronger claims about visibility, the presence of water and its cause.

### Six questions for a useful answer

1. What decision does the answer serve, and what are the consequences of being wrong?
2. What precisely are we asking, about which thing and at what time?
3. What was given or observed, by what means and under which conditions?
4. What connects that evidence to the proposed conclusion? Which premises have independent grounds?
5. What still fits, and which further observation could discriminate between the remaining possibilities?
6. Which conclusions must change if a ground disappears, and which remain supported independently?

These questions guide reasoning. They need no separate cards or compulsory form. The decision influences what information is sufficient for action. With unchanged evidence, question and model, a more expensive decision cannot change the logical truth of the answer.

### The practical check for Phase D and worked inquiries

Vary one thing at a time from a stated starting point. Check what moves, what survives and what becomes undecidable. Use these variations where they discriminate. Skip irrelevant or redundant runs. They can be a few rows in one example.

| Variation | Expected change | What survives |
| --- | --- | --- |
| Ask about the observation instead of the old stain | The observer can answer the narrower question. | The old cause remains unsettled. |
| Add fresh moisture during a comparable loaded test | A wholly inactive explanation cannot by itself account for the new moisture. | The first report stands. Neither the failed component nor the old cause follows. |
| Withdraw visibility during the first test | Reopen any exclusion that has lost its last sufficient support. | The report of seeing nothing remains. An independently grounded conclusion can stand. |
| Admit another possible source or simultaneous sources | Revisit uniqueness and any inference requiring an exhaustive list. | A valid local exclusion need not change. |
| Change the interpretation of the reading | If the instrument responds only above a threshold, a negative reading may permit smaller quantities. | Preserve the raw reading and recompute its implications. |
| Change the decision from arranging a follow-up to removing tile | Reassess whether the available localization is adequate and what error would cost. | The same evidence still warrants the same factual conclusions. |

Keep time explicit. The original stain, initial test, later moisture and arrival of a report may belong to different times. Examine existing support and withdrawal work, including `a27vemxb` and `pmhb26r4`, as leads. Verify scope before relying on either.

### Three distinct failures

- **Inference.** Check in Lean that a conclusion follows under its actual assumptions. Preserve counterexamples and the boundary of applicability.
- **Interpretation.** Identify the premises connecting the formal objects to the situation. In this example they include visibility, duration, detection, loading and any assumption of a single source. Seek field judgment on consequential or uncertain premises, using Will’s experience where relevant. Keep unsupported applications conditional. A disputed premise can itself become the next inquiry.
- **Implementation.** Exercise the operation in the Laboratory. Compare the result against a small case with a known answer. A correct theorem and a faithful reading can still be implemented incorrectly.

## 3. The maintained mathematics

### Three statuses

| Status | Treatment |
| --- | --- |
| Experiment | Competing constructions, temporary checks, pinned research files and unfinished work can coexist. Preserve the exact context of a result. |
| Corpus | Selected research Lean maintained in a coherent build against the adopted foundation. Available to use before adoption. Check affected material when dependencies change. |
| Foundation | Will’s deliberately adopted, versioned mathematics. Moving a result into the corpus confers no adoption. |

The maintained subjects live in [CascadeMemory](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/main/CascadeMemory) in the development repository. Git holds the written accounts, corpus Lean, inherited evidence, dispositions and generated readings together. The working edition isolates research records. Its protections do not automatically extend to a Git checkout. Keep provisional subject edits isolated and recoverable as described in §11.

Seed the candidate corpus from the selected subject’s cited experimental mathematics and necessary dependencies. Look in workspaces and archived sources as well as published commits. Preserve exact evidence pins. Resolve a conflicting version where it matters. Avoid a general revision-sorting project. Recovery from a backup, visibility to an index and successful elaboration in the maintained build are three different facts.

### Identify the objects before assigning homes

What construction is each investigator using? Determine whether two local definitions are copies, equivalent under an explicit translation, specializations, generalizations or genuinely distinct. Prefer the shared construction when warranted. Check the relevant hypotheses and users. Where the mathematics cannot yet decide, expose the question and keep the distinction. A theorem relating multiple objects can belong to the treatment of their relationship.

Let declarations inherit their principal homes from the resulting developments. Giving each independently named copy its own explanation would preserve the fragmentation.

Require exactly one principal explanatory home for each substantive public corpus declaration and every declaration embedded in the maintained accounts, including embedded foundation results. Show other foundation declarations in a generated coverage view. Missing exposition for those declarations does not block migration. Secondary uses refer to the primary home. Classify helpers, generated declarations, imported results, temporary verification and implementation infrastructure separately. Expose unowned and disputed declarations in the working edition. Never publish two competing primary homes. Transfer ownership and affected references in a single coherent change.

A result can be rendered or applied in many places. One home gives no individual exclusive authority over it. Two declarations can express the same mathematics, so statement comparisons and substantive examination still matter. Check definitions, hypotheses and callers before eliminating either.

**A home is a development.** Begin with the objects and question. Develop the construction, results, applications and demonstrated limits together. Keep a useful characterization, necessary substitution, witness, counterexample or alternative proof beside the result it clarifies. A general theorem can replace many special cases when their recovery remains clear. Remove accidental duplication, expired verification lemmas and obsolete wrappers after relevant uses are repaired.

An independent account earns its place through a distinct construction, method, coherent family or consequential mathematical distinction. A new declaration alone cannot justify creating a card. If a reader needs five accounts to work through one ordinary inference, examine whether to combine them. If a large treatment contributes no useful joint reasoning and obstructs retrieval, examine whether to split it. Neither length nor a numerical quota decides.

### Warrant and readings

Resolve formal references against the exact build, declaration, statement and relevant dependencies. Render actual Lean statements on demand. Compute formal status from checked evidence at the point of use. Allow adopted and maintained research declarations to appear together with their respective status. Avoid a single immutable grade or build for a whole document.

A changed definition can alter the meaning of an unchanged statement. Expose affected readings, results, reviews and uses. Retain the last coherent edition. Provide a route to repair or remove unsupported current claims without erasing their history.

An explanatory reading interprets its grounds and carries no automatic proof badge. The interpretation of a theorem and the warrant for applying it to a house are both examinable. When a proof covers only part of a proposed claim, incorporate that part and keep the precise residue visible. Do not give every sentence an independent identity. Use local anchors and revision information where evidence, review or a dependency requires precision.

### Example of incorporation

The existing lifts treatment `t28hjgfy`, the argument `dc49m9zp`, the formal matching work `rdkntp38` and the wording defect `sh79jsfg` illustrate different reasons material scattered. For finite selections, Hall’s condition characterizes an injection respecting the relation. A bijection also requires equal sizes. One source and two permitted targets separate them. Put the distinction, actual statements and witness together. Correct the reading that confused the two.

The test for a possible pair removes its endpoints and checks the remainder. The nonvacuous necessity test requires at least one matching and asks whether removing the edge destroys them all. Preserve any restrictions on allowed families. Check separately whether these tests have been formalized. The existence criterion alone does not certify their exposition. Keep unfinished arguments close to their subject in the investigative view. A defect in locked release prose follows its release process.

## 4. What users retrieve

| View | What belongs there |
| --- | --- |
| Mathematics | A readable development with grounded interpretations, actual results, useful examples and limits. No procedural history. |
| Investigation | The same passages with local open questions, arguments awaiting formalization, alternatives, missing premises and affected uses. A precise new problem can survive before it has a natural home. |
| Evidence and recovery | Source pins, proof checks, reviews tied to the version examined, disagreements, changes and deleted material searchable by text or declaration. |
| Generated lists | Open problems, pending formalization, uncovered declarations, changed grounds, results available for adoption and structural leads. Edit the underlying material once. |

A resolved question disappears from the live list to the extent answered. Preserve open residue. Avoid standalone summaries, tombstones, manual redirects, commissioning narratives and repeated registers. Prior art belongs in the Library, reusable cases in the case bank, instruments and implementation evidence in the Laboratory. Return mathematical discoveries to the account.

Distinguish logical dependencies, conceptual membership and reading order. Subjects may overlap. Generate the Atlas and longer readings from these structures. Add deliberate ordering or teaching where it helps. Aggregating Lean dependencies can create cycles between accounts even if declarations are acyclic. Inspect sections before inferring a circular argument. A unifying theorem deserves exposition of its own. A navigation page can be generated.

## 5. How an investigation should feel

Will chooses the phenomenon, intended use, resource limits and consequential tradeoffs. The lead keeps the original question alive, follows productive surprises and decides when more effort is worthwhile. Anyone may discover the decisive result. A specialist’s remit says what to look for, while leaving room to pursue a discovery beyond the initial assignment.

**Ordinary interaction.** Ask a question. Retrieve the relevant development at the needed resolution, its grounds and outstanding difficulties. Search by subject, declaration, statement or application. Offer a change at the passage where it belongs. Make improvement cheaper than starting another record. Show likely homes before creating a new account. For a free inquiry, show the nearest candidate homes automatically. Default to a local open item when an existing treatment suffices. Refuse an exact duplicate open item and return its location. Allow a distinct problem spanning established results even when all the declarations it mentions already have homes. Preserve the reason for a separate inquiry without requiring a survey of rejected destinations. Allow competing experiments and reviewed transfers of ownership.

| Phase | What should be easy |
| --- | --- |
| A · Accumulation | Preserve a revealing observation, new distinction or precise problem before there is any Lean or obvious home. |
| B · Batching | Work through related questions across developments, incorporate answers locally and retain meaningful rivals. |
| C · Consolidating | Begin a bounded proposed treatment empty, with full access to inherited mathematics. Reconstruct economically. Examine loss and unnecessary residue before replacing the inherited treatment. |
| D · Deploying | Use verified results and explicit interpretive premises in a concrete operation. Exercise relevant changes and withdrawals. Return newly discovered mathematical boundaries to their home. |

### Collaboration without routine transcription

Try direct contributions in a shared provisional treatment. A Critic can propose a repair and a witness. A Formalizer can generalize a construction. A Teacher can discover a simpler proof. An Architect can identify a common construction or a lost dependency. A Lexicographer can distinguish “not observed” from “absent.” The Banker and Librarian supply discriminating cases and external knowledge. The Archivist can recognize earlier mathematics that changes the answer. Invite only the perspectives a particular problem needs.

Separate contribution, judgment and enactment. Preserve independent dissent tied to what was examined. A critic who authors a repair cannot also supply its independent review where that is required. Routine editorial disagreements default to the lead. Keep the last coherent version current and the alternative recoverable. Bring Will decisions about purpose, costs, acceptable limitations and adoption. Mathematical disagreements stay explicit until the evidence resolves them.

Keep ordinary edits lightweight. Preserve the current distinction between Archivist RECORD, PRESERVE, DIGEST and ENACT while adapting their objects. At compaction, detect missing discoveries, dissent and unfinished work. For a reviewed C change, apply only the portions C settled, reconcile concurrent edits and return new conflicts for judgment. Verify the resulting destinations and uses. Ask whether any passage can disappear without loss before adding a permanent Redactor role. No standing new role is assumed.

Use the common specialist guidance when revising instructions. Keep invitations short, expose procedures only when needed and automate bookkeeping. A contributor should be able to leave the actual improvement in place without writing a second account of the work.

## 6. Reconstruct from the mathematics

### What Stage I established

[CE-25 findings and method](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/1531b7e169a588c994e80cf051534c4d1475774c/CascadeServer/proposals/mathematical-memory/stage-i/FINDINGS.md) describe memory `601ef8fe` and Cascade 1.0.1. These figures concern the survey’s cited research mathematics. They do not estimate redundancy across all indexed Lean.

| Observation | Consequence for reconstruction |
| --- | --- |
| 2,565 of 4,178 cited research declarations used only commission-local definitions in their statements. Only 291 used adopted objects alone. | Look first for shared constructions and independent re-derivations. Local vocabulary alone is no evidence of error. |
| Only 11 of 600 cited files and 16 declaration names appeared at multiple revisions. Three pairs of cards cited identical sets of declarations. | Retain provenance. Spend the effort comparing mathematical content instead of matching whole cards or sorting revisions. |
| Observability and compound guard largely followed formal groups. One large neighborhood distributed 183 formal cards across 61 groups. Two thirds of formal-card `relates` links shared neither a resolved statement object nor a declaration. | Use links, clusters and neighborhoods as discovery leads. Follow the mathematics across their boundaries. |
| The text-based survey left 424 cited declarations without a resolved object and omitted 467 cards without Lean. The index refused 58 cited files, frequently for path reasons. | Seek relevant questions, arguments, witnesses and missing evidence outside the grouping. Index rejection does not establish a failed proof. |
| Nine files elaborated separately. A combined import encountered duplicate `B3A13.Replacement`. | Check coexistence in the actual selected development. No inference about a full corpus build follows. |

Recovery through an observation is scattered across general, linear and restricted treatments. Viability illustrates the converse problem. Similar names conceal several independent definitions whose relationship needs mathematical examination. Neither subject is an additional assignment in the first reconstruction.

### Reusable approach

Reuse the survey and existing structural tools. Mechanically assemble provisional treatments from checked statements and links wherever possible. Keep statement objects distinct from proof conveniences. Examine consequential ambiguities selectively. Recover arguments, applications and unanswered questions from the inherited material before judging coverage. Avoid model calls per card or declaration. Show the new account by default within the successor and retain explicit legacy lookup. No new survey or prescribed grouping algorithm is required.

Distinguish exact transformations from constrained candidates, heuristic groupings and genuine mathematical decisions. A shared citation, identical statement, unused declaration, carry flag or failed build cannot alone justify deletion. A record may contain several contributions with different destinations.

Check coverage mechanically where cheap. Track unresolved interpretation, unsupported conclusions, live questions and intentional losses separately. A deletion explanation is no proof of preservation. A reader must be able to recover distinctions and use the result, including across developments. Count maintained accounts, free inquiries and duplicate material together so clutter cannot disappear merely by changing its name.

## 7. Recovery and transition

**Preferred recovery.** Keep the existing production system usable while its successor is built beside it. Use isolated editions where they suffice. Check boundaries for code, databases, jobs, indexes, tools, published views and credentials. An isolated memory branch alone does not isolate the server.

[CE-26’s recovery check](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/433#issuecomment-7777428729) verified the off-site snapshot `4625e6627616`, including workspace recovery. Will’s 16 December Mac check passed against that snapshot. The older [historical archives](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/435) were absent from that check. Treat any needed archive-only evidence as unresolved until recovered. This is a bounded exception, not grounds to discard the corresponding work. No need to repeat the drill for isolated work.

**Before risking production data**, use [the Owner’s copy and key drill](../../RECOVERY.md#the-owners-copy-and-key-drill) and the [existing Mac script](../../../scripts/owner-recovery-check.sh) on an encrypted volume. Require a `RESULT ok` within the preceding week with the expected research HEAD, atlas and retired entries. Check archive timestamps and intervening writes against the intended recovery point. Review the latest inventory and seal uncovered unique work or obtain Will’s explicit acceptance of any loss. Preserve the relevant archive stamps, refs and check output for the baseline. Avoid separate ZIP engineering.

The Mac copy accumulates archives, refreshes Git mirrors and verifies the latest archives with Will’s offline key. It holds data, not a running server. Refreshing it needs private GitHub access. Keep the offline key separate. Restoring service requires a compatible Linux host, currently Ubuntu 24.04, and the rebuild steps in the recovery guide. A successful drill only covers the material actually checked.

- Identify what changed after the snapshot. Before cutover, preserve and reconcile the intervening work, including any new work in the successor. Keep one clear destination for live edits. Avoid unnecessary dual writing.
- If the trial fails, keep using the untouched original. After cutover, preserve intervening writes before switching back or restoring affected data. Document the compatible code and data versions. Reverting a software commit alone cannot undo every migration. No destructive cleanup or retirement of production follows automatically from a successful trial.

## 8. Cost and testing limits

**Will pays for time and model use. Treat both as scarce.** The goal is a working improvement with enough evidence to use it. These limits apply to the feedback round and to future work if commissioned.

- For feedback, read this proposal and inspect only the existing facts that materially affect a recommendation. Give one concise reply. No engineering, new agents, paid investigations, test runs or elaborate estimates.
- Before a future stage, estimate the range of model effort and server work. Identify the expensive uncertainty, the cheapest useful route and any added recurring resource costs. Give dollars only when the assumptions support them. No budget has been granted here. Agree a practical spending boundary with Will when the stage is commissioned. Flag an expected overrun or major expansion **before** incurring it.
- Prefer deterministic scripts, incremental builds, existing instruments and concise exception lists. Reuse verified results. Avoid repeated context loading and unnecessary parallel sessions. No automatic per-item LLM reviews, standing panels for routine work, new test framework, double-blind pilots or comparisons of several complete implementations.
- Run cheap invariants across the whole affected population where practical. Exercise changed behavior directly. Follow applicable repository checks for actual deployments. Expand testing only for a concrete failure, uncovered high-consequence risk or explicit requirement. A failed check warrants a focused repair and recheck.
- Use the first ordinary research commissions to discover friction. Additional formal experiments need a specific decision they can change. Stop once the mechanism works at the claimed scope, material exceptions are visible and the next decision can be made. No separate retrospective report or summary cards.

| Mechanism | Sufficient initial evidence |
| --- | --- |
| Recovery | Stage I reviews available evidence. Before production risk, verify coverage and the Mac copy under §7. |
| Inventory | Reconciled counts, visible exclusions and a bounded joint-build check |
| Accounts and views | One representative edit that changes what a reader sees, a partial answer, and a check that withdrawal reaches the right dependent material |
| Migration | Cheap coverage checks plus direct inspection of consequential exceptions. Use matching for mixed evidence and relevance closure (`dkff8c3t`) for harder interpretation if useful. |
| Shared editing | An ordinary contribution and a real or small representative conflict without lost work |
| Practical use | A worked inquiry with the relevant variations from §2. Use existing cases where they suffice. |

## 9. Commission roadmap

**The destination is a reasoning system that can use and revise what Cascade establishes.** Each commission should leave Will able to make one decision about getting there. The questions below set the bounds of the work. Claude chooses the engineering and may simplify, combine or omit proposed mechanisms when a better route serves the same purpose. Sections 2–8 explain the intended behavior and the reasons behind it. They are not a backlog to clear on every commission.

| Stage and approximate commission goal | What Will should be able to see | Decision that ends the stage | Leave for later |
| --- | --- | --- | --- |
| **I · Discover the shape of the mathematics** | An affordable view from the whole population down to actual results. Where do formal relationships support or contradict the deck’s organization? How much is revision noise? What recovery and build uncertainties matter? | Will chooses whether and where to start reconstruction, or concludes the proposed organization is unhelpful. | Repairs, account generation, migration, production changes and Atlas development |
| **II · Build a usable successor alongside the deck** | Follow a worked subject from declarations to a coherent treatment, retrieve and revise it, see its questions and boundaries, and identify any loss or unresolved coverage. Inspect how far the approved scope has transferred. | Will decides whether the successor is useful enough for ordinary research, needs a specific correction or should be set aside. | Switching live work, retiring the old environment, wholesale changes to investigative practice |
| **III · Put the successor to work** | A real inquiry can be pursued, continued by someone else and revised when a ground changes. Investigator guidance, specialist contributions and Laboratory use agree with the mathematics. Concurrent work and a way back are accounted for. | Will decides whether to switch. After an authorized transition, return to ordinary research and judge further changes by actual use. | Unplanned renames outside §13, general theory cleanup, a full deployed reasoning product and speculative research infrastructure |

### How to use the roadmap

- **Before issuing a commission**, choose the stage and the decision it serves. Use the next available CE number. Put the purpose, relevant context, useful outcome and genuine limits in the GitHub engineering issue. Register the same assignment in Cascade. The launch message points Claude to those two places and `ENGINEERING.md`. Link the shared design instead of copying its procedures.
- **During the work**, ask whether an unexpected task is needed to make that decision responsibly. Claude may handle it within the agreed cost, authority and production boundaries. If it can wait without affecting the decision, leave it out. Raise a material change in cost, risk or purpose with Will before expanding the assignment.
- **At the return**, use the issue to show the result, what remains uncertain and the decision it supports. A negative finding can finish a stage. Extra work needs a fresh reason. No automatic follow-up commission, deployment or adoption.

The three stages are a forecast. Will can stop, narrow or redirect the next one. Keep the actual commission status on its issue and in Cascade. If the destination changes, revise this roadmap before issuing work against the changed goal.

## 10. What the two reconstructions establish

**Stage II has demonstrated enough to try a bounded reconstruction by a Phase C investigator.** The continuation trial in §11 demonstrated that ability on one example. Broad migration, changing where ordinary research writes and adopting foundation changes remain separate decisions for Will.

[Withdrawal](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/main/CascadeMemory/subjects/withdrawal/views/mathematics.md) distinguishes preserving a particular answer from retaining the ability to give some answer. In the stain inquiry, change one premise and identify both the ground lost and any independent ground that remains. In the infinite case, ask whether every sufficient set under consideration contains a minimal one before reasoning from minimal grounds.

[Matching](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/main/CascadeMemory/subjects/matching/views/mathematics.md) distinguishes assigning each source a distinct target from using every target too. For finite selections Hall’s condition decides assignment. Equal size supplies the rest. A further law on whole matchings can defeat a positive test that removes both endpoints of a proposed pair.

The subjects share a result with practical consequences. The graphs of admitted matchings are precisely the minimal sets of pairs that carry one. With at least one admitted allowed matching, a pair is necessary exactly when withdrawing it destroys all such matchings. Keep any further law in force. This uses withdrawal’s general criterion without requiring finiteness. In turn, matching improved withdrawal’s account of completeness. For a family generated by witnesses, every sufficient set contains a ground exactly when each witness’s requirements contain a minimal set of witness requirements.

**Working convention.** Maintain a shared statement in one subject and show it wherever it does work. Follow its uses across subjects when changing it. A mathematical improvement may belong in the subject supplying a result. Identify any consequential change beyond the commission’s remit for a separate decision. Keep limitations, witnesses and open questions beside their grounds. The [manual](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/main/CascadeMemory/README.md) gives the current operations.

The checks distinguish elaboration, agreement with generated facts, recovery of an inherited statement and review of its interpretation. An independent reading found consequential errors in prose even where embedded statements checked. A correction can leave a review attached to an earlier version. Show that honestly. Revisit a passage when the remaining uncertainty matters. Two subjects give little evidence about the cost of dense sharing.

## 11. Phase C takes up a subject

**The unit of work is a mathematical question with bounded commitments.** Give the investigator the question, access to the inherited material and latitude to choose the exposition. Keep the original deck available. An investigator can begin with a few relevant cards and follow the mathematics beyond them. Every assigned commitment deserves a disposition, including what remains uncovered. A neighboring card that was merely inspected has no claim to incorporation.

| Concern | What the next investigator needs |
| --- | --- |
| Find the work | Look across subjects and follow the [card index](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/main/CascadeMemory/subjects/cards.md). The intended convenience in [#444](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/444) exposes the same scope through both research tools without changing cards. The index works independently. |
| Know the source | Read inherited records under the commission’s edition and identify the actual store and revision. A failed read must be visible and must not silently remove an earlier commitment or its cited Lean. Keep a durable copy or pin for unique evidence. |
| Change the mathematics | Work in an isolated, recoverable revision of the subject. Edit its account, corpus Lean and dispositions. Generate the readings. Use a foundation probe when the proposed change actually reaches the adopted foundation. Keep the ordinary corpus usable against the adopted release. |
| Exercise judgment | Keep provisional work distinct from settled replacements. Give reviewers the affected passages, claims, evidence and downstream uses at a known revision. Preserve dissent. Let the Archivist apply only settled portions through a suitably scoped operation, checking for concurrent change. Publication and adoption remain separate. |
| Stop and continue | A fresh lead must find the exact subject revision, unfinished changes including new files, outstanding questions, broken uses and late returns without the transcript. Preserve before loss of write access. Keep unfinished material out of ordinary retrieval. An edition record alone cannot recover uncommitted files in another session. |
| Check the result | Use the existing checks of generated readings, affected Lean and importing subjects. Inspect the consequential mathematical differences and any loss. Explain what a reader can now reason through using §1. |

**What was demonstrated.** The [trial and verification](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/450#issuecomment-7794601664) exercised a Formalizer, Critic, fresh investigator and Archivist on composition through a middle selection. A successor recovered work, a settled passage survived an interrupted enactment and an unsettled question remained recoverable. [The trial branch](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/68206aee9659a7da43f36a8183fb9f6343769ddd) is evidence, separate from main. The Critic accepted on first reading. An objection followed by correction and re-examination remains untested. The [close safeguard](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/457) now requires a Git checkout with a matching published revision. Preserve the research branch. Older workspaces need the current tool.

## 12. Population-wide consolidation

**Will’s direction, 17 December 2026.** Begin with the entire recoverable Lean population. Execute consolidation now. Earlier proposals to wait for a decision view, a prose trial or approval of each mathematical name are superseded. The commission grants implementation authority. Scope and completion are defined below.

### Every equivalence proof triggers consolidation

Search for existing proofs throughout the population. Apply the same rule whenever anyone produces or encounters another. Follow both sides back to their definitions, parameters, assumptions and actual users. The question is what can now be maintained once. An equivalence already recorded in an old argument is still work to do if both copies survive.

1. **Find the whole family.** Include the foundation, maintained corpus, cited experimental revisions, recoverable workspaces and available archives. Distinguish historical copies from live consumers. Search elaborated propositions and dependencies, including equality, pointwise iff, extensional equality, mutual implication, equivalences under binders and translations. Include reducible copies that needed no theorem. Use Cascade’s structural search, Loogle-style patterns, the sweep, unfolded comparisons and Lean checks. Search beyond names and literal syntax. Report exclusions, failed elaborations and incomplete indexes.
2. **Choose one construction and one name.** The Lexicographer owns the vocabulary migration, with authority to choose and apply a stable mathematical name and edit the affected corpus. Prefer an adequate existing general construction and established terminology. Resolve routine choices directly with the lead. A more familiar local spelling, prior exposition or historic commission boundary never justifies a parallel definition.
3. **Migrate every use and delete the duplicate.** Rewrite definitions, statements, proofs, instances, imports, notation, executable consumers and current references. Rebuild affected dependents and generated indexes. Delete superseded declarations and needless equivalence bridges. Leave no permanent aliases, forwarding wrappers or old-name shims. Keep a useful characterization or different proof against the surviving construction. Preserve source pins and migration evidence outside current exposition.
4. **One definition with cases.** When two definitions differ only in a technical case, maintain one definition with explicit cases under one name. Identify the condition that selects each case, preserve the behavior of both and prove the original results against the shared definition. If the difference concerns only a theorem’s hypotheses, put the cases in the theorem. Migrate every use and delete the redundant definitions. A failed unconditional substitution alone does not justify keeping two definitions.

   **Check the exact scope.** An iff between predicates under an extra assumption may justify replacing local uses while a global replacement fails. An isomorphism may connect representations with different operations. Translate consumers where possible. Retain separate constructions only when a genuine distinction survives this treatment. Show the separating example, computation or consumer and explain why the shared construction cannot preserve it. If evidence is inaccessible or a migration fails, record the precise residual work separately from justified distinctions. Continue through the remaining families.
5. **Repeat to closure.** Work from shared definitions outward, including cycles together. Each replacement can expose further repeated definitions, statements and proofs. Rescan affected dependencies until no further supported consolidation remains. A successful batch has one maintained definition per interchangeable family, all uses migrated, zero obsolete references in the active scope and checked surviving results. Four copies becoming one means three deletions. Four copies linked by more proofs count as zero deletions.

Keep original pins and released builds immutable. Make actual edits in the recoverable successor sources and, where foundation changes are necessary, prepare the corresponding release candidate. Adoption remains Will’s. Count unresolved live users explicitly. Moving a copy out of an index, changing a display name or leaving an unconverted live workspace does not complete its migration.

### Sequence of recovery

Use the pinned inventory as input and the changed Lean as output. For this pass set inherited prose aside when identifying objects, choosing canonical definitions and ordering work. Preserve original wording, open arguments, counterexamples and provenance. Use locators to recover evidence and update current references as needed. Defer interpretation and rewriting of inherited prose until the formal structure is stable. Later recover the reasoning against the consolidated mathematics, including what the Lean leaves open. Do not make prose review a prerequisite for the formal pass.

### Starting point

- The Mac recovery baseline in §7 covers research memory `601ef8fe`. The original consultation counted 1,580 records. A later production read at `c09fa4a1` counted 1,583 records, including 203 questions and 101 obligations. These are total records, not a count of current mathematical accounts. Refresh the figures from the actual input to each run.
- [Stage I](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/main/CascadeServer/proposals/mathematical-memory/stage-i/FINDINGS.md) mapped much of the formal material mechanically. It did not migrate the population. Its 467 cards without Lean were outside that grouping. Recover their substance too.
- The [two treatments](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/main/CascadeMemory/subjects) have dispositions for 62 distinct records. Withdrawal has 8 incorporated, 23 partly incorporated, 6 referenced and 1 outside. Matching has 2, 4, 11 and 7 respectively. That leaves 1,521 records absent from that index at the measured snapshot. Neither a reference nor a complete disposition proves that a source can safely be deleted.
- Maintained subjects and retrieval are working alongside the deck. Phase C and eight research specialists have been adapted in part. The deck still receives ordinary work. There has been no population-wide consolidation, deletion or switch. The original proposal, “Mathematical memory architecture: an independent opinion” (15 December 2026), is in Will’s private files.

### Decisions and sequence agreed with Will, 17 December 2026

These decisions govern the destination. Existing production procedures remain in force until their replacements are authorized and available.

1. **One editable home.** A and B may contribute to maintained subjects through recoverable revisions. A can explore independent questions and B can reconcile rival constructions without first accepting an inherited interpretation. Place independent inquiries without a suitable home in free inquiry. C answers for coherence, economy, coverage and release recommendations. D returns mathematical consequences to the relevant account and keeps implementation evidence in the Laboratory. Avoid double entry.
2. **DIGEST and loss.** Withhold destructive DIGEST on covered material until it can account for the exact source revision, dispositions, claims and grounds, qualifications, counterexamples, useful proofs, dependencies, open arguments, release corrections and all remaining text of value. Keep uncertain material recoverable. A changed or unreadable source requires examination. Incorporation alone never authorizes deletion.
3. **Vocabulary.** The Lexicographer executes consolidation under the rule above. Update the specialist remit, edit permissions, dispatch instructions, verification and return contract together. The lead integrates changes. An advice-only return cannot discharge a migration.
4. **Measure first.** Establish the baseline and preservation checks below before choosing any reduction target.
5. **Combine related repairs economically.** Use existing facilities. Combine investigator and engineering adaptations with recovery where they share work. Defer independent conveniences. Dispatch subagents early on substantial separable engineering tasks. Claude chooses the split and retains integration, shared decisions and final verification. Keep contributions recoverable across interruption.

Run the formal pass while repairing the supporting tools. Keep measurements and decisions as generated evidence of work completed and remaining. Production cutover and release adoption are separate.

### Outstanding adaptations

1. **Commissioning companion.** Keep [GUIDANCE/CHATGPT.md](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/main/GUIDANCE/CHATGPT.md) and the project instructions aligned. Retrieve maintained passages, grounds and inherited residue. Preserve the original question and specify the loss to avoid. Verify what a successor can retrieve. Use the engineering issue and registered brief for CE work.
2. **Investigators.** Align entry points, phase plugins, hooks, specialist instructions, DIGEST and returns with the destination above. Distinguish available operations from proposed ones. Preserve the current operating route during transition.
3. **Reliability and access.** Reconcile the live issues before commissioning work. [#453](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/453) concerns false cross-subject changes. Use whole-memory comparisons and revision status until repaired. [#454](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/454) includes attribution, claims made for others, settlement authority, review visibility, publication and interruption. Item 4 was addressed in #457. Self-entered names do not establish independence. Passage review alone does not settle a conclusion. [#455](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/455) tracks retrieval, remaining phase guidance, reuse, Atlas, exposure, release changes and tests. Separate blockers to reliable recovery from later conveniences.
4. **Owner decisions.** Review [#456](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/456), [#374](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/374) and [#435](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/435) for remaining decisions on permissions, register closure, workspaces, trial evidence and legacy archives. Keep administration separate from mathematical judgments. Leave unique evidence and unfinished text recoverable. No automatic retirement.
5. **Naming and release decisions.** Include the Migration Assistant and its runbook in the guidance review. Establish the distinctions in §13 before generating the map. Collect candidate names, consumers and release consequences during the same inventory. Do not make implementation of renames a prerequisite for recovery.

### Regenerate the recovery map alongside consolidation

Keep the pinned inventory read-only. Execute changes in recoverable working revisions. Reuse Stage I, the declaration index, sweep, dependency tools and existing memory checks. Prefer deterministic operations. Rerun on changed inputs and affected dependencies. No standing model call per card. The prose tasks below belong to later reconciliation.

- **Account for every input.** Distinguish current records, historical records, revisions, unpublished evidence, missing sources and declarations outside the index. Inventory claims, interpretations, examples, objections, dependencies and unresolved work within each record. Keep exact pins, original wording where needed and the reason for uncertainty in recovery evidence.
- **Start with mathematical objects.** Surface definitions and their uses across namespaces, copied constructions, candidate equivalent statements, hypotheses that differ and potential bridges. Show which definitions and downstream results would be affected. Exact identity, equivalence under assumptions and similarity of wording are different findings. A similarity score never licenses a merger.
- **Generate provisional accounts.** Where justified, place checked declarations in dependency order with a proposed principal home, then attach inherited material at the relevant passages. Show other uses from the same source. Recover questions, pending arguments, limitations and counterexamples in place. Put an independent question without a suitable home in free inquiry. Send release corrections and engineering tasks to their appropriate destinations. Leave uncertain placements visible. Do not copy an old card into a new account by default.
- **Record the migration.** Show the names encountered, surviving definition and name, supporting proofs and conditions, users moved, deletions, remaining references and verified build. Link the evidence for any retained distinction or blocked consumer.
- **Remove historical scaffolding from current mathematics.** The 15 December “Historical Card References” examination found markers on at least 609 of 1,264 then-current cards, from titles and searchable excerpts. This is a lower bound with overlapping categories. Scan full bodies, titles, generated headings and displayed metadata for Books I–IV, B1–B4 commission codes including B3, RR, G9R, Gen 9, Version N, old register aliases, migration boilerplate, machine locations and similar remnants. Recheck examples `pbh57f6j`, `bt83khkp`, `z68empv6`, `tk4nzz6m`, `w3pd8x7r` and `ecd48k28`. Replace a historical reference doing mathematical work with the actual condition, result or example. Preserve precise source pins, formal identifiers, audit evidence and recoverable history outside the exposition. Never erase a mathematical distinction by string substitution.

### Bring the remaining decisions to us

Apply the standing unification rule first. Reserve this view for genuine residual judgments and later editorial work. Routine renames and deletions proceed without a vote.

Generate one navigable view, with the next small group of decisions ready to examine. Do not make Will search branches, issue threads or neighboring cards to reconstruct a question. Group repeated cases under the same decision. Order prerequisite decisions before their consequences, favoring the ones that unblock the most work or protect material at risk.

| Show together | What the reader should be able to decide |
| --- | --- |
| Plain-language question, competing readings, definitions and smallest distinguishing example | Same object, different object, conditional bridge or unresolved? |
| Names in use, proposed term and affected statements, accounts and callers | Which name should endure, and what would changing it require? |
| Proposed home, material retained, exact residue and any unsupported or historical text | Incorporate, keep separate, rewrite, redirect, remove or defer? |
| Evidence on both sides, recommendation, uncertainty, practical consequence and reversibility | Decide now, ask a specialist a bounded question or wait for a named missing fact? |

Show the proposed before-and-after treatment and links to exact evidence. Keep accepted choices with the affected sources or conversion evidence. Generate the queue from these facts. Preserve decisions across reruns and reopen only those whose grounds changed. Avoid a second hand-maintained register. Distinguish work a machine can finish, work a specialist can resolve, and choices Will needs to make. No question is settled by a missing citation or a failed read.

### Establish the baseline and measure actual compression

Pin the source population, treatment revisions, foundation, exclusions and counting rules. Compare the same inherited contributions on both sides. For each comparable measure report before, after, absolute change and, for a positive baseline, **1 − after / before**. Keep new discoveries separate. Show estimates, validated replacements and realized reductions separately. No credit for moving obligations into a backlog, hiding them in generated output or leaving them on inherited cards.

- Count independently maintained accounts, independent inquiries, authored words, definitions, theorem statements, proofs and repeated explanations separately. Include all still-needed inherited residue in the successor cost. Count shared material once across the population. Show generated views, recoverable history and temporary coexistence separately. A card-to-account ratio alone measures neither content nor savings.
- Reconcile source contributions with destinations. Distinguish fully recovered, partial, referenced, outside, unexamined and inaccessible evidence. Report missing or multiply explained declarations, unresolved placement decisions and outstanding mathematical questions separately. Show the fate of useful alternative proofs, distinctions, examples and objections. Report coverage for material without Lean separately. An unread source stays unknown.
- For representative old questions compare what a fresh reader can establish, the assumptions and limitations they can identify, and the independent sources needed. Vary question, observation, grounds and possibilities where relevant. A lost capability blocks acceptance of that replacement. Keep open mathematics open.
- Count mechanically completed work, candidates awaiting review, grouped decisions, specialist referrals and choices left to Will. Report what an unchanged rerun reuses and what a changed ground actually reopens. State uncertainty where the inventory cannot support an exact count.

### How we will know it worked

Measure independently maintained accounts and free inquiries, authored words, repeated definitions and proofs, unowned and multiply explained declarations, missing evidence, unresolved residues and what was recovered mechanically. Separate generated output from authored text. A successful rerun on unchanged inputs produces the same decisions and no duplicate work. A proposed consolidation must show what can disappear, what can still be reasoned through and what might be lost. Keep useful alternative proofs and separating cases. New mathematics is in scope only where needed to decide a specific equivalence, distinction or loss. Otherwise preserve the question and stop.

For later prose reconciliation use relevance closure (`dkff8c3t`, `js8kfkv6`, `s8pbt232`, `sm3sc7ns`, `y592rnxr`) alongside a formal example. Can a fresh reader answer representative old questions without hunting through predecessor cards? Keep the inherited evidence until its full mathematical contribution is accounted for. This safeguard on deleting source records is distinct from deleting replaced Lean declarations now.

## 13. Naming and versioning

**Decision from “Naming and Versioning” (15 December), carried into the consolidation plan.** Phase C takes responsibility for assessing when the mathematics warrants a release. Will decides adoption. Simplify the names people use for the environment and its parts. The names below record the direction of travel. No rename, deprecation, version bump or adoption is authorized here.

### Name the things before changing the names

| Referent | Working name | Decision or check still needed |
| --- | --- | --- |
| Mathematical system and its adopted Lean releases | **Cascade** | Keep release identity distinct from the environment and the evolving research corpus. |
| Development environment as a whole | **CascadeDev** | Decide whether the repository slug, public links and local paths need to change at all. |
| Research memory | **MemoryDeck** | Proposed when the subject was called CascadeResearch. The maintained accounts now live in CascadeMemory alongside the old deck. Decide what the name denotes after conversion, and distinguish the store, the maintained mathematics and the inherited deck during transition. |
| Experimental and implementation facilities | **Laboratory** | Current CascadeLab. **ToolBox** for track 1 (currently Toy Box) and **Bench** for track 2 (implementation trials). Preserve this spelling in the proposal. Check existing commands, package and receipt names separately. |
| External literature and its connections to Cascade | **Library** | Retain Library. Drop redundant Cascade prefixes in the proposed user-facing vocabulary. |
| Website, mathematical exploration, lessons, slides and book | **Atlas** or **Lessons** | Will left the umbrella name open. Decide which labels help readers navigate one site. Avoid a separate top-level identity for every presentation. |
| Runtime and server infrastructure | Descriptive technical names where needed | Runtime need not be a top-level destination. CascadeRuntime still has a registry entry and setup dependencies. Identify what actually runs, what the server provides and what can be retired before removing any name or code. |

Keep this list distinct from the mathematical vocabulary in §12. A title, a command, a package name, a repository path and a Lean declaration can refer to related things without needing the same spelling. For each proposed change show the purpose, current uses, dependencies, chosen scope, stable identity and cost of leaving it alone. Surface collisions such as one word naming different constructions. The Lexicographer supplies readings and separating examples. Will and the lead settle terminology. The Migration Assistant assesses compatibility and the engineering or mathematical lead arranges the authorized edits.

### Version policy to settle early

The [registry](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/main/VERSIONS.json) currently records Cascade 1.0.1, Lab 1.18.0 and runtime 1.1.3. Read it afresh for decisions. A large body of later research exists outside the adopted foundation. Identify the actual differences from the last adopted release before concluding that the version is stale. Never relabel an existing release to catch up with work elsewhere.

| What changed? | How to identify it |
| --- | --- |
| Experimental work, maintained Lean or a written account | Pin the source revision, grounds and foundation used. Preserve the distinction between research and adoption. A shared corpus edition, if needed, is a separate naming decision. |
| Lean or Mathlib changes while the foundation Lean tree stays identical | A build of the same release under the existing [migration runbook](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/main/.claude/specialists/MIGRATION_RUNBOOK.md). A port requiring a foundation Lean edit needs a new release candidate. |
| Foundation source, exported vocabulary, assumptions or meaning | Phase C presents the change against the adopted release, its effect on users and the release recommendation. The Migration Assistant prepares and checks an authorized candidate. Only Will moves the adoption pointer. |
| Laboratory, runtime, server, website or guidance | Use the component version or deployed commit as appropriate. Decide whether a coordinated CascadeDev edition would answer a real compatibility question before introducing another version counter. |

**Proposed decision rule for Will.** When consolidation reveals a material difference, Phase C should make it easy to decide whether to keep it in research, group it with other ready changes or propose a release now. Generate the comparison from the corpus and the adopted sources. Show what can be inferred or reused afterwards, any lost statement or changed hypothesis, affected callers and work needed to port them. A proof repair or source-changing compatibility port is ordinarily a patch candidate. A compatible addition suggests a minor release. A broken public name, contract or interpretation requires explicit assessment of a breaking release. Decide the supported public surface and bump rules before assigning a number. No release quota per commission and no automatic promotion from a verified corpus.

### Sequence and responsibility

1. **Now, before conversion.** Include the two naming questions and the release comparison in the commissioning companion’s instructions and the §12 decision view. Review the [Migration Assistant](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/main/.claude/agents/cascade-migration-assistant.md) and its runbook against the maintained corpus. Retain its existing build, candidate, adoption, port and recovery machinery. Identify missing support for a revision spanning releases, including unsettled passages, evidence and reviews. A read-only impact assessment can precede any implementation.
2. **During mechanical recovery.** Use stable identifiers and exact source pins so proposed names can change without redoing the inventory. Present the environment naming decisions together. Bring mathematical vocabulary decisions in dependency order, before generating or editing all the prose that would repeat them. Record accepted choices once and derive affected uses. Do not wait until every mathematical subject has been converted.
3. **After the affected boundaries are known and Will approves.** Carry each coherent rename through all current consumers in one coordinated change under [ENGINEERING.md](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/main/ENGINEERING.md). Cover code, imports, callers, scripts, CI, instructions, tools, generated views, deployment and recovery where affected. Keep historical commits, old release receipts and source citations resolvable. Check that the revised names work and the previous state remains recoverable. Treat a foundation rename that breaks callers as a release decision of its own.
4. **At adoption and thereafter.** Execute the existing release procedure, check corpus and workspace compatibility, re-evaluate affected reviews, regenerate dependent views and verify the live registry and deployment. The companion reports what changed in research, what was adopted and what is actually running separately.

The first deliverable is a small set of decisions backed by the inventory. In particular, settle what MemoryDeck will name, which name readers see for the site, what counts as a public mathematical interface, and how Phase C presents a release recommendation to Will. Leave implementation dates and version numbers open until the evidence is in.

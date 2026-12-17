# Cascade · Destination for mathematical memory and research

This is the working design for a research system that can use and revise what Cascade establishes. An investigator should be able to take an actual situation, identify what the evidence warrants, choose a useful next inquiry, and revise the answer when its grounds change. A successor should be able to repeat the reasoning and explain its limits.

Build the maintained mathematics alongside the existing deck. Reuse the server, Lean tooling, structural instruments, case bank, Laboratory, Library, workspaces and recovery facilities. Adapt retrieval, editing, the Atlas and investigator guidance to the maintained mathematics. The immediate priority is [population-wide consolidation](#12-population-wide-consolidation). Consolidate formal mathematics first, preserve the inherited prose for later reconciliation, and hold subject investigations during that pass. This design confers no operating authority. Will decides production cutover and foundation adoption separately.

## 1. What the environment must support

Maintain coherent developments that someone can use to answer a question. Give each construction one maintained definition where the mathematics permits it, each substantive declaration one principal explanatory home, and each claim grounds that can be checked at the point of use. Preserve unanswered questions, alternative arguments, counterexamples and interpretive limits alongside the results they qualify. Generate readings, coverage and work lists from the maintained sources.

Judge the design by what a reader can reason through, what can be withdrawn without losing independent grounds, and what can safely disappear from current use. Keep recovery verified and use bounded checks. Storage, packaging, APIs, indexes and algorithms are engineering choices within those requirements. The agent’s container is disposable. Computation on the mathematical corpus belongs on the server. A fresh agent must be able to find the exact inputs, resume a pending edit and check what another agent actually verified.

## 2. A worked inquiry

A buyer asks whether a shower can be ruled out as the source of a ceiling stain. It ran briefly with no one standing in it, and the observer saw no fresh moisture below. The buyer is deciding whether to arrange a follow-up.

> During the brief unloaded test we saw no fresh moisture in the area we watched. If observation was continuous and would have detected fresh moisture there, we can rule out an explanation that entails detectable moisture in that place during that test. A leak that needs weight on the base or takes longer to appear remains possible. A comparison under ordinary use could narrow the inquiry. Attributing the old stain to a particular source requires further evidence.

Strict exclusion requires a guarantee of detection under the stated conditions. If detection was merely likely, keep the inference qualified. Preserve the report separately from inferences about visibility, the presence of water and its cause. The stain, the first test, later moisture and the arrival of a report can belong to different times.

### Six questions for a useful answer

1. What decision does the answer serve, and what would an error cost?
2. What exactly are we asking, about which thing and at what time?
3. What was given or observed, by what means and under which conditions?
4. Which premises connect the evidence to the conclusion, and which have independent grounds?
5. What still fits, and which observation could distinguish the remaining possibilities?
6. If a ground disappears, which conclusions must change and which retain sufficient support?

<a name="the-practical-check-for-phase-d-and-worked-inquiries"></a>

Vary one factor at a time where it can change the reasoning.

| Variation | What to check |
| --- | --- |
| Ask only what the observer saw | The report answers the narrower question. The old stain's cause remains open. |
| Observe fresh moisture during a comparable loaded test | A wholly inactive explanation leaves the new moisture unexplained. The initial report stands. The component and old cause remain open. |
| Withdraw visibility during the first test | Reopen exclusions that lose their last sufficient ground. Preserve the report and independently supported conclusions. |
| Allow an additional or simultaneous source | Revisit uniqueness and arguments requiring an exhaustive list. Preserve any valid local exclusion. |
| Give the instrument a detection threshold | Preserve the raw reading. Recompute whether a negative reading allows smaller quantities. |
| Change the decision from a follow-up to removing tile | Reassess how much localization the action requires. The unchanged evidence and model warrant the same factual conclusions. |

### Three distinct failures

Check inference in Lean under the actual assumptions. Check interpretation by examining how visibility, duration, detection, loading and the possible sources connect the model to the house. Seek field judgment on consequential premises and keep applications conditional while those premises are open. Check implementation in the Laboratory against a small case with a known result. A checked inference and a faithful interpretation still leave room for an implementation error. Use reusable investigative instruments to examine the mathematics and separate implementation trials to compare ways to perform a computation. Both belong in the Laboratory.

## 3. The maintained mathematics

| Status | Treatment |
| --- | --- |
| Experiment | Preserve competing constructions, unfinished work and the exact context of each result. |
| Corpus | Maintain selected research Lean in a coherent build against the adopted foundation. Check affected material as dependencies change. Researchers may use it before adoption. |
| Foundation | Will deliberately adopts versioned mathematics. Adoption has its own release procedure. |

The maintained subjects live in [CascadeMemory](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/main/CascadeMemory/README.md). Git holds the accounts, corpus Lean, inherited evidence, dispositions and generated readings together. Seed a subject from cited experiments and necessary dependencies, including evidence in recoverable workspaces and archives. Preserve exact source pins. Recovery, index coverage and elaboration in the maintained build each require their own evidence.

### Identify the objects before assigning homes

Determine whether local constructions are copies, equivalent under a translation, specializations, generalizations or genuinely distinct. Determine the applicable hypotheses and actual users. Place each substantive public corpus declaration and each declaration embedded in an account, including embedded foundation results, in one principal explanatory home. Show other foundation declarations in generated coverage. Classify helpers, generated declarations, imports, temporary checks and infrastructure separately. Surface unowned and disputed items. Transfer the home and update affected references together.

An account develops a question, construction, results, applications and limits. Keep useful characterizations, substitutions, witnesses, counterexamples and alternative proofs near their results. An account earns its place through a distinct construction, method, family or consequential distinction. A theorem connecting subjects can belong to the treatment of that relationship. A general result can absorb special cases when readers can still recover them.

### Warrant and readings

Resolve formal references against the exact build, declaration, statement and relevant dependencies. Render actual Lean statements and report each result's status from checked evidence. A changed definition can change the meaning of an unchanged statement. Identify affected claims, readings, reviews and downstream uses, and retain the last coherent edition.

An explanation's warrant depends on its interpretation of the result and its premises for the application. Reviews attach to the version actually examined. Incorporate the established part of a mixed claim and keep the precise remainder open. Use passage anchors and revisions wherever evidence, review or dependencies require precision.

### Example of incorporation

In [matching](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/main/CascadeMemory/subjects/matching/views/mathematics.md), for finite selections, Hall's condition characterizes an injection respecting the allowed pairs. A bijection also requires equal sizes. One source with two permitted targets separates these claims. With the freedom to extend the pair by any matching of the remainder, test a possible pair by removing its endpoints and checking the remainder. A further law on whole matchings can invalidate that test.

The graphs of admitted matchings are the minimal sets of pairs that carry an admitted matching. Given at least one admitted matching, a pair is necessary exactly when withdrawing it destroys all admitted matchings. This consequence uses the withdrawal criterion without a finiteness assumption. [Withdrawal](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/main/CascadeMemory/subjects/withdrawal/views/mathematics.md) distinguishes preserving a particular answer from retaining the ability to give some answer. For a family generated by witnesses, every sufficient set contains a ground exactly when each witness's requirements contain a minimal set of witness requirements. Maintain shared results in one subject and follow their uses into the other when they change. Keep the hypotheses and formal status of each claim visible. A correction to locked release prose follows its release procedure.

## 4. What users retrieve

| View | What belongs there |
| --- | --- |
| Mathematics | The development, checked results, interpretations, examples and limits. |
| Investigation | Local questions, arguments awaiting formalization, competing constructions, missing premises and affected uses. |
| Evidence and recovery | Exact source and build pins, versioned reviews and dissent, changes and recoverable deletions. |
| Generated lists | Open problems, uncovered declarations, changed grounds, structural leads and results available for adoption. |

A partial answer clears only the resolved portion of a question. Search by subject, declaration, statement or application. Offer likely destinations when someone proposes a contribution. Reject exact duplicate open items and return their location. Preserve a distinct problem spanning existing results, with a place for independent inquiries that lack a suitable home.

The Atlas can derive navigation from conceptual membership, dependencies and reading order. Inspect the relevant declarations or passages when an account-level dependency graph appears cyclic. Keep literature in the Library, reusable cases in the case bank and implementation evidence in the Laboratory. Return mathematical discoveries to their development.

## 5. How an investigation should feel

Will chooses the phenomenon, intended use, resource limits and consequential tradeoffs. The lead keeps the question in view and decides how much investigation it warrants. Invite the specialist perspectives that the inquiry needs. Let specialists propose changes at the relevant passage, pursue discoveries and tie dissent to the revision they examined.

| Phase | Responsibility |
| --- | --- |
| A · Accumulation | Preserve an observation, distinction or precise problem. Contribute through recoverable subject revisions or use free inquiry where no home fits. |
| B · Batching | Work related questions across developments, compare rival constructions and incorporate answers locally. |
| C · Consolidating | Reconstruct a bounded treatment with access to its inherited mathematics. Answer for coherence, economy, coverage and release recommendations. |
| D · Deploying | Apply checked results under explicit premises, exercise relevant changes and withdrawals, and return mathematical consequences to their home. |

Apply the [standing resolution rule](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/main/GUIDANCE/README.md#conclusions-and-resolution) at the scope claimed. A review of one passage alone cannot establish a broader conclusion. Contribution, independent judgment and enactment are distinct responsibilities. An author cannot independently review their own repair. The lead settles routine editorial choices. Keep mathematical disagreements explicit and refer decisions about purpose, cost, acceptable loss and adoption to Will. Preserve RECORD, PRESERVE, DIGEST and ENACT as distinct operations. Check at compaction for missing discoveries, dissent and unfinished work.

<a name="11-phase-c-takes-up-a-subject"></a>

Use a recoverable, isolated provisional revision for substantive edits. Identify the actual inherited store and revision and expose failed reads. The Archivist enacts only settled portions, reconciles concurrent changes and sends new conflicts back for judgment. Verify the resulting destinations and uses. A successor must be able to recover the exact revision, unpublished changes including new files, open questions, broken uses and late returns from persistent sources. Checkpoint substantive engineering work on a verified remote and preserve mathematical work in persistent server workspaces. Verify the subject's published revision before closing its working context. An edition record covers its own store. A separate checkout needs its own recovery.

## 6. Reconstruct from the mathematics

Use structural search and checked statements to find relationships across the deck's boundaries. Reuse existing surveys, indexes and dependency tools. Distinguish mechanical transformations, candidates and decisions requiring mathematical judgment. Compare definitions, hypotheses and consumers. Shared citations, similar statements, index absence and build failures are leads to investigate. Preserve recoverable material without Lean and findings an inherited record contributes to several developments.

## 7. Recovery and transition

Keep production usable while developing the successor in isolation. Check the boundaries for code, databases, jobs, indexes, tools, published views and credentials. Keep private evidence in its protected store. A production decision needs the actual recovery point, intervening writes in both systems and a destination for live edits. Archive-only evidence remains unresolved until recovered.

Before risking production data, use [the Owner's copy and key drill](../../RECOVERY.md#the-owners-copy-and-key-drill) and the [existing Mac script](../../../scripts/owner-recovery-check.sh) on an encrypted volume. Require `RESULT ok` within the preceding week against the expected research HEAD, Atlas and retired entries. Verify archive dates and coverage. Preserve uncovered unique work or obtain Will's explicit acceptance of the loss. The Mac copy stores data. Service restoration also requires a compatible Linux host and the rebuild procedure. Preserve intervening writes and verify code and data compatibility before reversing an authorized transition.

## 8. Cost and testing limits

Prefer deterministic operations, incremental builds, existing instruments and focused exception lists. Run cheap invariants over the affected population. Exercise changed behavior with a representative edit, partial answer, dependency withdrawal or concurrent change as relevant. For a practical application, use discriminating variations from the worked inquiry. Expand testing for a specific failure, a material uncovered risk or an explicit requirement. Respect agreed spending limits and flag a material overrun before incurring it.

## 12. Population-wide consolidation

### Every equivalence proof triggers consolidation

Apply this rule across the recoverable Lean population, including foundation, corpus, pinned experiments, workspaces and available archives. Every established equivalence prompts an examination of what can be maintained once, including proofs already on record.

1. **Find the whole family.** Follow the definitions, parameters, assumptions and users on both sides. Search elaborated statements and dependencies for equality, pointwise iff, extensionality, mutual implication, equivalence under binders, translations and reducible copies. Distinguish historical copies from current users and record any gaps in search or elaboration.
2. **Choose one construction and one name.** Prefer an adequate existing general construction and established terminology. The Lexicographer leads mathematical vocabulary migration and executes authorized corpus edits. The lead integrates and checks the affected uses.
3. **Use one definition with explicit cases for technical differences.** State the condition selecting each case, preserve the behavior and prove the results against the shared definition. If the difference is in a theorem's hypotheses, put the cases there. Check the scope of every equivalence. A conditional iff may support local replacements, and an isomorphism may require translation of operations. A retained distinction needs a separating example, computation or consumer. Record inaccessible evidence and failed migrations as unresolved work and continue with other families.
4. **Migrate uses and delete duplicates.** Update statements, proofs, instances, imports, notation, executable consumers and current references. Delete superseded declarations, aliases, forwarding wrappers and needless equivalence bridges. Retain useful characterizations and alternative proofs against the survivor. Rebuild affected dependents and regenerate indexes. Keep source pins, released builds and migration evidence recoverable. Prepare a release candidate where changing adopted sources is necessary.
5. **Repeat to closure.** Work outward from the definitions and handle interdependent replacements together. Rescan after each supported replacement. Verify the surviving results, count unresolved live users and check for obsolete references in the active scope. Count actual deletions and maintained constructions.

### Sequence of recovery

The next commissions follow this order. Work population-wide, not subject by subject. Independent families may proceed concurrently; a later stage takes up mathematics whose prerequisites have reached a coherent, checked revision. Isolate unresolved cases and continue elsewhere rather than waiting for universal closure.

1. **Recover and assemble.** Pin the accessible Lean population and its baseline, reconcile versions into the successor tree, identify missing or failing units, and preserve unique work and its source pins. Establish a reproducible build and coverage report.
2. **Compress definitions and vocabulary.** Complete the equivalence-driven migrations above. Establish canonical constructions and names, migrate consumers, delete replaced declarations and verify affected uses. Review retained distinctions against their actual separating conditions. The formal work in subsequent stages uses this canonical population.
3. **Index and compress deductively.** Build and use a server-side Loogle index of our own compiled mathematics (the adopted foundation or pinned candidate, maintained corpus and successor research Lean), alongside the existing structural finder and Mathlib searches. Pin the index to its source revision and build, state its actual coverage and gaps, verify representative queries, and refresh it as the mathematics changes. Reuse existing server infrastructure and bound indexing and search costs; do not provision Lean or build indexes in disposable agent containers. Search the population for equivalent statements, unnecessary hypotheses, special cases, recurring arguments and results already supplied by Mathlib. Replace supported families with a common result, migrate uses, delete redundant names and preserve useful independent proofs and meaningful characterizations. Prove a common result only where it effects a supported replacement or resolves a distinction or possible loss; do not open new subject investigations. Let the existing mechanical finder handle exact matches and use Loogle for additional structural leads, with Lean checking proposed replacements.
4. **Identify coherent mathematical groups.** Derive candidate homes from the surviving declarations, distinctive shared constructions, common results, dependency relations and separating examples. Distinguish statement dependencies, proof-specific dependencies and mathematical boundaries. Shared generic prerequisites alone do not establish that two contributions belong in one home. Generate the candidate card/account mapping and expose disputed boundaries; do not use the inherited card divisions to determine the mathematical organization.
5. **Consolidate the inherited accounts.** Once a group has stable checked mathematics and an explicit destination, combine redundant accounts around it, incorporate consequential distinctions, results, counterexamples and useful proofs, and make prerequisites and downstream uses visible. Reconcile inherited prose against the surviving formal statements; move genuinely open inquiries to their appropriate home. Execute supported mergers and deletions rather than leaving an inventory or a set of recommendations. Do not retain an account solely because it existed before.
6. **Verify reasoning and compression.** At each stage, rebuild affected uses, validate migrations and rerun relevant searches; at the end, account for the actual reductions and residuals under the measurement rules below. Check that representative old questions can still be reasoned through, including changes in observations, questions, grounds and possibilities. Distinguish candidate, pushed, integrated and adopted results; adoption and production cutover remain separate decisions.

Use the pinned Lean inventory to order the formal work. Preserve original wording, arguments, examples, objections and provenance for later prose reconciliation against the stable constructions. Distinguish deletion of replaced Lean declarations from destructive DIGEST of inherited records. Deleting a source record requires accounting for its exact revision and its claims, grounds, qualifications, proofs, counterexamples, dependencies, unresolved arguments, release corrections and remaining valuable text. Preserve uncertain or unreadable sources. Incorporation is one disposition among several.

### Regenerate the recovery map alongside consolidation

Pin the input population, foundation, revisions, exclusions and counting rules. Record each surviving definition, the supporting proof and its scope, migrated consumers, actual deletions, remaining references and verified build. Map inherited contributions to their destinations, including material without Lean. Distinguish complete, partial, referenced, outside, unexamined and inaccessible contributions. Surface missing or multiply explained declarations and open questions. Replace historical references that carry mathematical meaning with the actual conditions, results or examples. Keep precise locators in the recovery evidence.

<a name="bring-the-remaining-decisions-to-us"></a>

Generate residual decisions from that evidence. Group repeated cases and order prerequisites first. Show the minimum distinguishing case, competing readings, proposed change, affected uses, uncertainty and consequence side by side. Record accepted choices once and reopen them only when their grounds change.

### Establish the baseline and measure actual compression

Compare the same contributions before and after. Count authored accounts, free inquiries, words, definitions, statements, proofs, repeated explanations and still-needed inherited residue separately. Report before and after counts, absolute changes and the reduction fraction (1 − after / before) where the baseline is positive. Report generated material, recoverable history, new discoveries, unverified candidates and realized changes separately. Count mechanical resolutions, grouped decisions, specialist referrals and choices for Will. An unchanged rerun should produce the same decisions without duplicating work. For representative old questions, have a fresh reader recover the reasoning, limits and independent grounds. A lost reasoning capability blocks the replacement.

## 13. Naming and versioning

These are proposed names for discussion. Will decides the outstanding names and public interface before authorizing changes. Keep mathematical vocabulary migration distinct from system naming.

| Referent | Working name or choice |
| --- | --- |
| Mathematical system and adopted Lean releases | **Cascade** |
| Development environment | **CascadeDev**. Decide whether any repository or path should change. |
| Research memory | **MemoryDeck** is proposed. Decide what it denotes when distinguishing the maintained corpus, store and inherited deck. |
| Experimental and implementation facilities | **Laboratory**, with **ToolBox** and **Bench** proposed for its two tracks. |
| External literature and connections | **Library** |
| Website and its readings | **Atlas** or **Lessons**. The umbrella name remains open. |
| Runtime and server infrastructure | Descriptive names tied to actual services and dependencies. |

Inventory stable identities and affected users before any rename. A title, command, package, path and Lean declaration can have different compatibility obligations. The Lexicographer supplies terminology and distinctions. The Migration Assistant assesses effects on consumers and keeps prior versions and source citations resolvable.

Pin research by revision, evidence and foundation. A Lean or Mathlib change with identical foundation Lean sources is a build of the same release. A source-changing port needs a candidate. Use component versions or deployed commits for Laboratory, runtime, server and site changes. A coordinated environment edition needs a concrete compatibility purpose.

Phase C compares changed foundation sources and public meanings with the adopted release, showing what becomes possible, changed hypotheses, lost results, affected callers and porting work. It recommends keeping the change in research, grouping it with other changes or preparing a release. Set the supported public surface and bump policy before assigning a number. Proof repairs and source-changing compatibility ports are patch candidates, compatible additions suggest a minor release, and breaking names or contracts require explicit assessment. The Migration Assistant prepares and checks authorized candidates under the [migration runbook](../../../.claude/specialists/MIGRATION_RUNBOOK.md). Will alone moves the adoption pointer. Component renames, release numbering and deployment each require separate authorization.

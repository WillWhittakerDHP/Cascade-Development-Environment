# Implementation order and conversion economics

Companion to [DESIGN.md](DESIGN.md) and [INVENTORY.md](INVENTORY.md). This starts from the state CE-36 leaves and sets out the approved sequence. Nothing here is authorized until Will issues the commissions.

## Where CE-36 leaves us

**Reconciled through the [closing account and return 038 follow-up](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/461).** The lead ended CE-36. Step 0 is complete for CE-37. Adoption, research merges and custody remain separate Owner decisions. The following pins supersede interim results through 036.

| Population | Revision and evidence | Standing |
|---|---|---|
| Live research and adopted foundation | [Development main at reconciliation](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/303dab647c51dd255edd1c6018de75f1d1c588ff/CascadeMemory), `1.0.1+lean4.36.0-1657eb89fad5eb75` | Cards and subject accounts still live. Maintained Lean remains in `Corpus/` (withdrawal and matching). No `Successor/` tree on main. The [reader index](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/303dab647c51dd255edd1c6018de75f1d1c588ff/CascadeMemory/consolidation/index/META.json) describes an earlier research snapshot at `2a272494` (807 files). The reader and pointers landed in #474/#475/#477, the guidance in #459/#462. |
| Research on 1.0.1 | [#463](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/463) at [31a6243f](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/31a6243f6a17aa6a3dba3f497adbd73b348cfab4) | Server `eng-ce36-s2b` compiled 769 tree files plus five Corpus imports. Four negative controls and 38 history files. No supported merge. 115 families await foundation decisions. |
| Proposed foundation | [Cascade #5](https://github.com/WillWhittakerDHP/Cascade/pull/5) at `75d6f44378cd80608e25fe5ccaa418c00b6d8323` | Combines Cascade #3 and #4 with shared walks, syntax, verdict work and other consolidation. Return 033 reports a local build and 379/379 manifest entries. Server probe checked libraries, imports, book boundary and axioms. Executable linking lacked four Mathlib objects on the read-only shelf. No release or adoption. |
| Research on the candidate | [#481](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/481) at [f9e4dba5](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/f9e4dba5fa6e7474df362370d211dbc827ad92c5) over #463 | Server `eng-ce36-s2c`, build `candidate-75d6f44378cd-f89b215b82819151`, compiled 765 tree files plus five Corpus imports. Same controls and history. No supported merge. All 314 detected families settled. |

**Comparable counts.** Of 16,958 written declarations in the originally compiling population, 14,970 remain on #463 and 14,921 on #481. Separately, 45 newly compiling files contribute 974 declarations on #463 and 43 contribute 972 on #481. Of 106 candidate-dependent families, 102 disappeared from detection and four remain as specification/implementation pairs. Disappearance alone does not prove a merge.

**Scope of verification.** The candidate's clean tree verdict excludes maintained and pinned failures. B007Bridge fails on both foundations. Pinned A001 LiftAlgebra and RegionRoute fail on the candidate. Resolve custody, repinning or history explicitly before relying on those inputs. The Gen 9 snapshot and its 37 dependents remain historical.

**Callable at these pins.** On main, Lab `existing` reads the older published index. On #463/#481 use `python_script` with `CascadeMemory/consolidation/consolidate.py` and `["plan", TARGET]` or `["plan", "--whole-tree"]`. Only authorized working revisions may apply edits. [#480](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/480) at `10c57802` and the later [8a358982](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/8a358982ee6c37043aeaba116d2b6da82d79084f) remain separate. Return 038 reports 30 passing local Lean tests on the latter. Its server-shaped fixtures do not establish a real-tree run. Evaluate it in CE-38.

**Fresh demonstration (036).** In an unpublished 1.0.1 workspace at `42bdec58`, the scoped plan proposed 74 merges. The first round retained 33 deletions with 15/15 scoped builds passing and rolled back 41. The next round retained none. Both apply and its unchanged repeat stopped (exit 13). The plan still offered 41 merges and the index still reported deleted names. This demonstrates partial progress only. The reader was discoverable through the server, while finding the routine took specialist guidance or directory browsing.

The deliberate unchanged repeat attempted nothing. The redundant attempt occurred inside the first apply. An authored `Slot.inst` misclassified by suffix survived and shadowed the opened survivor in a scratch reproduction. Six name matches triggered 35 dependent withdrawals. The saved first goal cannot explain every diagnostic. The original theorem compiles on #463 and the two transfer copies were removed. Keep trial edits out of totals. Preserve independent transfer as a separate question under decision 84.

**Boundaries after reconciliation.**

- CE-37 proceeds with registry extraction and recovery. Keep trial evidence private and preserve existing revision and return identities. No consolidation repair, replay, adoption or research merge is required to issue it.
- [Source limits](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/ee49b19a88544a625f2ef83d02a11667c8815290/CascadeMemory/consolidation/COVERAGE.md) include 483 retired workspaces without a full reread, six unread archives and 31 unresolved citations. Pin workspace-only references before retirement under the custody rules. Leave the 46 workspace-derived units out of the public index pending Will’s decision. Retain the sole raw inputs privately. No publication or retirement follows from this reconciliation.
- Keep #473’s research merge, custody and naming choices with Will. Preserve history and the live 1.0.1 path. Recheck the withdrawal account, surviving uses and stale Library and legacy citations against the mapping before transition. A deleted name may resolve to an instance. Leave broader search improvements for the planned tools. Isolate bank tests from live credentials. Continue independent work where source recovery is bounded.

## Order of work

Tracks run concurrently where their inputs allow. In each CE-37 through CE-41 return, note in one line any procedure made obsolete or left behind, if applicable. Use the existing return.

| Step | Work | Depends on | Kind |
|---|---|---|---|
| 0 | Reconcile CE-36's integrated account and revisions (complete above). | — | CE-36 |
| 1 | **Extract the commission store** from the research service. Point `bind()`, the bank chain, preservation state and `research_log` at it. Back it up (sealed inside the research archive) and include it in the server's automated restore drill. | 0 | Engineering |
| 2 | **The comparison engine, then rename and relocation** (DESIGN §§12, 14): the engine with classes, unresolved status, σ and ledger composition, then `migrate.py rename` and `move`, verification under the renaming, the residue check, and the fixture tests with their negative controls. Then **one corpus**: merge `Corpus/` and `Successor/` with the move mechanism. Continue stage 3 (deductive compression). Extend pattern search to the corpus and settle whether a Loogle self-index is still needed. | 0 | Engineering + Lexicographer / Archivist |
| 3 | **Organize by mathematics** (stage 4). Derive module homes from shared constructions and dependencies. Rename module paths and namespaces with the permanent mechanism, in verified batches, until none carries a commission, recovery or role label. Every declaration takes its final `Cascade` name. Modules keep the temporary root `CascadeMemory`. The foundation's planned organization is recorded as a migration plan, checked against 1.0.1 without editing it. Run the unused-distinction and shared-witness scans as consolidation leads. Enforce the corpus checks after reorganization. | 2 and, for the label check, 1 | Phase C-like, executed |
| 4 | **Facts and status** over the whole corpus: one extraction, roles, digests including glosses, `Wanted` and its settlement, proposed partial resolutions and limit-to-hypothesis matches as leads | 2 (can start on the current trees) | Engineering |
| 5 | **Evidence stores and views.** Digest-keyed reviews; conclusions about the world kept in the bank ledger (no separate store); generated views with editions and last coherent edition; ranked word search; explicitly invoked historical search over returns; the Atlas re-keyed | 4 | Engineering |
| 6 | **Re-source what reads cards**: experimental-index work list, sweep open questions (to `Wanted`), bank `claim_record` re-keyed to declaration name and digest, resolved through the survivor mapping at read time, Lab registry links and Library records cited the same way, by one shared resolver | 1, 4 | Engineering |
| 6a | **Consolidation in ordinary use** (DESIGN §§4, 5, 6, 12): every canonical search on the one current population; index refresh and currency stamps run by the server; sweep filters; `existing` and the migration tool as first-class Lab tools; opening leads for the Architect and the Lexicographer | 2 (population), 3 (convention and label leads) | Engineering |
| 6b | **Mathematical orientation** (DESIGN §4, orientation): compact and extended landscape, budgeted development view, `landscape` and `development` tools, delivery at commission start without repetition, application protections in every retrieval path; sizes measured before budgets are fixed | 3, 4, 5 | Engineering |
| 6c | **Automatic migration assessment** (DESIGN §14): the integration check, the server's comparison on every advance, residual questions and their automatic dispatch, synchronization plans, the comparison against the last edition, toolchain events and the self-report | 2 (engine), 1 (commission identity) | Engineering |
| 7 | **Dry run of conversion stage 8** against an unfrozen snapshot, using the shared resolver. This read-only pass measures unresolved volume. | 4 and resolver from 6 | Engineering |
| 8 | **Demonstration** (DESIGN §6): two clean regenerations of the reference views compared, a hand edit refused, generated material deleted without loss; then the seven readiness criteria (DESIGN §7) shown in a fresh session | 5, 6, 6a, 6b | Engineering |
| 9 | **Switch the environment**: merge the drafted guidance, specialist definitions, phase skills (repository and account copies), the commissioning companion, MCP server instructions, stop-hook notices, `commission_status` text. The readiness criteria in DESIGN §7 are met first. | 1, 3, 5, 6, 6a, 6b, 7, 8 | Will merges guidance |
| 10 | **Freeze and pin** the cards and accounts, at the same transition as step 9: server refuses writes, the repository is tagged, the bundle is verified by the server's automated drill, reversal is demonstrated | 1, 9 | Will has approved the condition; the moment follows readiness |
| 11 | **Convert** (DESIGN §12, stages 8–11). The mechanical stages run in full. A few representative families are then converted with the real machinery, and Will authorizes the rest from what they measure. | 10 | Conversion commission |
| 12 | **Verify reasoning** with fresh readers on representative old questions, including relevance closure and withdrawal. Vary the question, observation, grounds and possibilities | 11 | Conversion commission |
| 13 | **Remove** the inherited store from the live environment; delete obsolete code paths, workflows and instructions | 12 | Will decides; engineering executes |
| 14 | **Account against 1.0.1** (CE-40): every declaration of the first comparison's population classified or unresolved, with coverage | 2, 3, 6c | Engineering |
| 15 | **Edition mechanics** (CE-41): one mathematical package in `Cascade`, engineering components separated, workspaces on `Cascade` checkouts, edition production, activation when Will decides | 3, 6c, 14 | Engineering; Will activates |
| 15a | [Reassess the working environment](#workspace-reassessment) before choosing further engineering. | 15 | Will and commissioning companion |
| 16 | **The first post-conversion edition**: Phase C judges the candidate and its calculated number | 15 | Phase C; Will adopts |
| 17 | **Provisional CE-43 · Environment names** (DESIGN §13). Rename surviving components if authorized. May precede step 16. | 15a | Engineering |
| Follow-up | [CE-42+ roadmap](#ce-42-roadmap) and [specialist consultation](#deferred-specialist-review) | 16 plus an ordinary A or B return for consultation | Will decides |

**Why this order.** Step 1 comes first because nothing can be frozen while it authorizes the Lab. Steps 2–3 come before the environment switch so that contributions land in the final module tree rather than in commission-named files. Within step 2 the comparison engine precedes rename and relocation, so the merge and the reorganization exercise the machinery that stays. Steps 4–8 make the replacement usable before anyone is told to use it (Will's §1: the mechanisms work before card writing stops). Step 9 and the freeze come together, so there is no period in which the same mathematics is kept in two places. Step 7 sizes the unmatched material. The representative families establish the cost of recovering it.

### The four commissions

CE-41 and the amendments of decisions 42–88 are set out [below](#editions-and-automatic-migration-amendments-to-ce-37-to-ce-41), and they take precedence where they differ from this table.

CE-37 is open under #489. Keep CE-38 through CE-41 in place. The [roadmap](#ce-42-roadmap) identifies parallel and subsequent work. Each is sized so that no commission combines a production infrastructure migration with building the successor environment.

| | CE-37 · Commission registry | CE-38 · Coherent corpus | CE-39 · Permanent mechanisms | CE-40 · Transition |
|---|---|---|---|---|
| **Outcome** | Commissions, participants, returns, handoffs, transcripts, preservation state and write binding live in a store independent of the card store. Recovery and reversal are demonstrated by automated rehearsal and the server's restore drill; the Owner's key drill is not required (decision of 19 Dec 2026). | The permanent rename and relocation mechanism, verified under the renaming and tested, built **first**. Then one corpus tree in `CascadeMemory/`, merged and organized by mathematics with that mechanism, with mathematical module names and namespaces, building against the adopted foundation. Equivalence and deductive consolidation continued. Pattern search extended to the corpus, with a written finding on whether a Loogle self-index is still needed, and the self-index only if it is. | Whole-corpus facts and status, `Wanted`, digest-keyed reviews, conclusions about the world kept in the bank ledger, generated views with last coherent edition, search and historical search, re-sourced consumers, the regeneration demonstration, module-based revisions, and the staged instructions revised against what was built. Consolidation in ordinary use: the one current population for canonical searches, server-run index refresh with currency stamps, sweep filters, first-class `existing` and migration tools, and opening leads for the Architect and the Lexicographer. Mathematical orientation: landscape, budgeted development views and their read-only tools, all mechanical. | Dry run, then the switch and freeze together, conversion of the mechanical stages and representative families, the full conversion when Will authorizes it, reasoning verification, removal of the inherited store, static archive for old links |
| **Depends on** | CE-36 final account reconciled | CE-36's final state; CE-37's commission store for the label check | CE-38's corpus interface (it can start before CE-38 finishes) and CE-37 for re-sourcing | CE-37, CE-38, CE-39, readiness demonstrated |
| **Boundaries** | No change to card semantics, bank data or permissions beyond the move. The architecture is the simplest that meets DESIGN §7 step 1. | No subject investigations. New mathematics only where a replacement, distinction or loss needs it. No adoption. No reorganization move made by hand where the mechanism could make it. | No activation of instructions or freeze. No card writes stopped. No new investigator procedures, and no specialist procedure attached to opening leads, orientation or index currency. No model calls in any infrastructure that organizes, examines or exposes the mathematics. No model-written readings or embeddings. | The full conversion spend needs Will's separate authorization. No adoption. Losses come to Will as grouped decisions. |
| **Will decides** | Merging infrastructure changes under ENGINEERING.md §5 | Foundation changes, if any are proposed | Merging the instruction changes | The freeze moment once readiness is shown; the full conversion budget; grouped losses; removal |

### CE-37 · Registry continuity

Preservation currently reads the research repository's Git history. Keep existing `COVERS` markers meaningful across the split, including the commit each pass covered. Check a previously covered commission, an interrupted pass and a subsequent write or late return. The same work should remain covered and the later work outstanding. CE-39 connects coverage to corpus revisions and publish history. At the switch, generate the staged Archivist’s coverage receipts from examined identifiers and pinned boundaries while retaining the ability to read old evidence.

Keep commission identity, permission checks, bank continuation chains and C/CT isolation working through the move. Supply the registered labels needed by CE-38's corpus check without exposing private commission contents to CI. Before moving production data, resolve any backup failure and verify the current recovery point, including the Owner drill in DESIGN §7. Rehearse reversal with intervening writes accounted for.

CE-39 prepares and tests C registration and routing to isolated corpus revisions without reliance on card editions. CE-40 switches those routes before retiring the editions. A trial must never fall back to production. Phase D registration, numbering and launch remain deferred pending Will's separate decision. Reuse Phase A's start and stop arrangements when enabled.

## Continuous consolidation: amendments to CE-38 and CE-39

Will accepted these on 17 December ([DECISIONS.md](DECISIONS.md#continuous-consolidation-settled-later-on-17-december), decisions 11–21). They make consolidation an ordinary capability rather than a recurring commission. They add to the two commissions above, reuse CE-36's machinery, and create no new service, store or specialist.

### CE-38, in this order

Apply decisions 81–84 alongside the numbered steps below. Use the existing fixtures and integration checks.

**Step 0 · Facts and preflight.** Implement DESIGN §12 ownership before relying on the dump. Scan the integrated tree for auxiliary classifications with independent ranges outside the parent. Join against pre-merge dumps and deletion mappings to find removed parents. Report candidates and verified duplicates separately. Preserve distinct contributions. Recheck the four pairs `B_of_A`, `closed_absent_collapse_B`, `B_determines_A_of_noClosed` and `different_changes_same_later` at [42bdec58](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/42bdec58bc6a5ff3ec3517e156b1545d699a5585). A01 uses `descB` where A10 uses `flip connects`. Compare source, elaborated references, digests and family formation before diagnosing a missed match. Test definitional equality where relevant.

**Steps 1–3 · Acceptance before corpus compression.** Apply preservation checks before real moves. Complete the following repairs before resuming compression. Keep evidence in the existing operation results.

- **A/B.** Two small namespaces with `Slot`, authored `Slot.inst`, `Slot.conn`, `Slot.body`, a suffix such as `elim` and generated components. Check ownership and ranges. Prove recovery under `NoClosed` and separation of closed from absent without it, before and after migration.
- **C.** Preserve a unique theorem over the merged type. Verify identities under σ, authored destinations and generated children. Reject a deliberately stranded `Slot.inst`, a shadowing alias and a same-structure substitution. Pin removed experiments and import restrictions in existing evidence.
- **D.** Exercise a failure beside safe work. First demonstrate a copy-only `@[simp]` dependency under the pinned Lean build. Reject attribute mismatches in normal operation. Inject the bad plan in tests to exercise rollback. Retain trial text and diagnostics including unused simp warnings. Verify attribution and dependency reasons, exclude incidental hypothesis names and keep unrelated safe changes.
- **E.** Record tried inputs even after partial success. Recreate eight unrelated deletions in the failing file alongside the other kept edits. No redundant second attempt when resolution and relevant inputs agree. Repeat unchanged with zero edits or attempts, report blocked counts and refresh verified results. A changed proof, shadowing, instance, engine or build reopens affected work. Exercise interrupted resume and a relevant ledger change. Distinguish running from interrupted, include maintained failures in coverage and keep long report summaries accessible.
- **G.** Once in disposable isolation replay the old failing render at `42bdec58` with complete diagnostics **before** testing the repaired engine. Capture the unused simp warning and investigate `PairCoh` and `Maximal`. Compare the fixed result, retained work, remaining blocks and repeat behaviour. Explain unresolved evidence. No quota of 74 or historical copies restored to the active tree. Reuse builds and scope probes to affected files. Assess cross-workspace compilation costs separately before adding caching.

1. **Rename and relocation mechanism** (DESIGN §12, permanent mechanisms). Extend the callable routine delivered by CE-36 and its `migrate.py` engine with `rename` and `move`, taking a batch mapping σ. Keep one planning and execution path. Resolve references from the dump and Lean's `.ilean` data. Verify preservation under σ: declaration sets correspond, statements are equal under σ, definition bodies are equal under σ with auxiliaries mapped, theorem axioms are unchanged. Run the residue check over non-Lean text, and write the ledger entry. If Lean 4.36's server handles a rename request for global declarations across files, it can supply the reference sites. It never replaces the verification.
   - *Acceptance:* the fixture tree passes (rename, swap, namespace move, module move, shadowing by `open`), and both negative controls are refused: a reference retargeted to a different constant of the same structure, and a dropped declaration. The tool runs from a Lab workspace through `python_script`.
2. **One corpus.** Merge `Corpus/` and `Successor/` with `move`. Every batch is verified, and the ledger records it.
3. **Continue compression** (stages 2–3) with the existing engine. Verify the declaration sets against the intended changes, including for ordinary merges. Refuse an unaccounted deletion even when all survivors still compile with unchanged digests. Use significant differences in proof dependencies as leads to independent arguments worth keeping. Preserve the original use through chains of changes, including any checked instantiation or translation (DESIGN §12). Generate the migration record from the tool's ledger, build and verification results.
   - *Acceptance:* reuse the dropped-declaration control for a merge. Follow `A_noPersp` to `A False` through a rename. Confirm that `A True` would reintroduce the withdrawn condition and must be rejected for that use.
4. **Pattern search over the corpus, and the Loogle question.** Extend `search_theorems` `pattern` and `related` from the adopted build and experimental index to the one current population. Then compare it with Loogle over the same population on a fixed set of about twenty to thirty representative queries: hypothesis-to-conclusion patterns, constant mentions, subterm patterns, and queries from recent commissions' actual calls. Record recall against Loogle and latency. If pattern search misses what matters, build the self-index on the existing Loogle infrastructure. Otherwise retire the self-index from the plan. A short written finding goes in this directory.
5. **Organize by mathematics** (stage 4) with the mechanism. Rename module paths and namespaces until none carries a commission, recovery or role label. Identify inherited theorem readings, recovery markers and historical commentary for CE-40's grouped conversion. Keep useful primitive glosses, modelling conventions and proof comments. The reorganization is the mechanism's real test, and anything it exposes is fixed in the mechanism, not worked around by hand.
6. **Enforce integrity across the unified corpus.** Extend `memory.py check` to reject transitive `sorry`, axioms outside `propext`, `Classical.choice` and `Quot.sound` (currently a warning for extra axioms), and duplicate homes. Exercise a rejected dependency on a non-standard axiom. **Turn on the commission-label check** (DESIGN §6) once step 5 leaves no registered label in a module path or namespace. Add it to the corpus check (`memory.py check`, run by `memory.yml`) for `main` and for pull requests into `main`. It reads the labels from the commission store that CE-37 separates, plus `COMMISSIONS` and `RECOVERIES`, and leaves `lab/*` revisions and workspaces alone.
   - *Acceptance:* the check passes on the reorganized corpus. It refuses a fixture with each spelling of a registered ID (hyphenated, compact, lower case, followed by a word). It passes a fixture with a mathematical name containing the same letters and with a label followed by further digits. A push to `lab/*` alone does not run it. A PR into `main` does.

### CE-39, alongside its other work

1. **One current population** (DESIGN §4). Reuse CE-38's population and pattern-search interface for the remaining `search_theorems` modes, the sweep, structural finder and `existing`. Use one extraction for facts and consolidation. Do not repeat the Loogle comparison. Keep per-commit experimental Lean for deliberate historical search, recovery and conversion only. Add the population parameter for a named workspace or revision, labelled in results. It reads only what the caller could already read under the commission, participant and exposure rules, and refuses otherwise. Naming confers no access. Every answer states its population, coverage limits and currency.
2. **Refresh and currency** (DESIGN §6). Run a server job on corpus advance, foundation change, and any change to a generator, extraction tool or configuration they read, with each artifact recording the code and configuration digests it was produced by: incremental build, dump, families, index, sweep, pattern index. Serve the last coherent edition on failure. Add the `current` stamp on every answer, and the index states to `lab_status`. Query current external evidence at read time or invalidate affected views on store changes. Exercise a review or objection added without a Lean change. Document all of it in `CascadeServer/OPERATIONS.md` and the consolidation README, not in a commission brief. Show tried withdrawals, reasons and currency in the index and `existing`. Distinguish unpublished or unindexed inputs from mathematical absence.
3. **Sweep filters.** Exclude compiler-generated declarations everywhere. In the unused-hypothesis kind, consider only explicit `Prop` hypotheses of theorems, never instance-implicit or underscored binders. Set a size floor for repeated constructions. Point `answers_question` at `Wanted`. Measure each kind's yield by reading a sample of about thirty leads before and after. A kind still dominated by noise is dropped.
4. **First-class tools.** Add `existing` as a read-only Lab tool. Expose CE-36's callable routine as one migration tool (read-only plan by default, authorized execution, rename, move, verify), bound to a workspace, commission and participant, that writes only in that workspace. Build, dump and index stay server jobs. **Acceptance F (decision 84).** Extend an existing check with forbidden modules or declaration prefixes. A fixture transfer must pass independently and fail the boundary check when a direct or indirect forbidden dependency makes it compile. Report the path. Check import restrictions separately from transitive constant use. On-demand reconstruction remains later Laboratory work.
5. **Opening leads** (DESIGN §5). Generate a short, ranked, currency-stamped set of leads for an assignment's scope, by role, from the sweep, families, residuals, the convention and label checks and the build status. Deliver it with the Architect's and the Lexicographer's dispatch, preferring automatic injection at specialist start where Claude Code supports it, and otherwise as the dispatch's own content. Keep it to what fits comfortably in a specialist's context, with the full list one call away. Nothing is required of the recipient.
   - *Acceptance:* a fresh dispatch of each of these two specialists outside blind work, on a real scope, starts with its leads in context. Their currency stamp matches `lab_status`. Verify the tools can actually be called from those dispatches and by a fresh companion under their respective permissions. Check the client tool list and parameters against the deployed gateway.
6. **Guidance.** Revise the staged specialist definitions, `EXISTING_MATHEMATICS.md`, the Phase C advice and the consolidation README against what was actually built. The staged drafts already state the responsibilities: the Lexicographer's widened charter, the Architect's and Lexicographer's opening leads, and the Archivist's assignment-bound use. Reconcile with live changes, specialist tool allowlists, return parsing, hooks and account-level skill copies. Use the generated migration record directly. They are activated at the switch with the rest.

### Testing and expense

Fixtures and negative controls for the mechanism. Use the actual reorganization to exercise it. Sample-based yield measurement for the sweep. A query set for the pattern-search comparison. Fresh-dispatch checks for the opening leads. No controlled study, no new harness, and no model calls in any refresh or sweep.

## Mathematical orientation: amendments to CE-39

Will accepted these on 17 December ([DECISIONS.md](DECISIONS.md#mechanical-infrastructure-and-mathematical-orientation), decisions 22–31). They stay within CE-39 and reuse its facts, views, indexes and refresh. Everything here is mechanical: no model calls, and no description of the mathematics maintained beside the Lean.

1. **Measure first.** Once CE-38 has organized the corpus, generate both landscape forms and three representative development views, and record their sizes. Set the delivered forms and budgets from those figures. The design's estimates are only starting points: about 3,000–5,000 tokens for the compact landscape, 8,000–15,000 for the extended one and about 8,000 for the default development view.
2. **Landscape generator** (DESIGN §4, orientation), compact and extended. It works from the module tree, the whole-corpus facts (roles, kinds, references, standing) and the primitive glosses. It is refreshed with the other indexes under DESIGN §6 and carries the same currency stamp.
3. **Budgeted development view.** This is the default rendering of CE-39's development view: definitions, headline statements by use, limits, `Wanted`, lemmas by name grouped by definition, and related developments. The full rendering and single groups are available on request.
4. **Read-only tools.** `landscape` and `development` go in the Lab gateway under the existing read scopes. `inspect_definition` returns the declaration view. The connector's server instructions name `landscape` first, for the commissioning companion and any client.
5. **Delivery without repetition.** The compact landscape is delivered at commission start to the lead, through the opening-leads mechanism. Delivery is keyed to commission, participant and landscape revision. A later assignment or session of the same participant gets only the developments that changed, or nothing. Dispatched workers don't receive the general landscape automatically. The Architect's and Lexicographer's opening leads are different: they are delivered for each genuinely new assignment scope, whoever dispatches the specialist. They are keyed to commission, participant, scope and index revision, so a repeated scope gets only what changed.
6. **Ranked word search.** `search_theorems` statement and docstring search moves from requiring every word to a ranked match on any words. It ranges over names split into words, glosses, docstrings and the names of the constants a statement mentions. This uses the existing index, with no model calls.
7. **Applications and their protections** (DESIGN §§3, 4). The case bank refers to the mathematics, and the corpus never refers to cases. Support recording an application against an existing case in the bank ledger. Use `claim_record` for the reference, with the declarations and digests, the premises each requires, the evidence supplied, any outstanding conditions and any built-from relationship. Preserve the existing draw and review requirements for claims of model adequacy. A declaration's applications are read by one access-controlled bank query. It reuses the bank's exposure, draw, reservation, sealing and holdout logic, withholds what the requester may not see with a notice, and records exposure for what it shows. The landscape and development views carry at most counts. There are no application modules, and nothing in the corpus needs filtering.
8. **Guidance.** The staged phase skills, the commissioning companion's notes and the specialist directory say what arrives at the start and which tools give more. Nothing obliges anyone to use it.

**Acceptance, proportionately.**

- The sizes are measured and recorded, and the budgets are set from them.
- Five ordinary-language questions are written by Will, or taken from past commission briefs, without Cascade's terms. A fresh agent gets only the compact landscape and the read-only tools. For each question, record whether it found a relevant development and a statement it didn't know of, without loading proofs or searching exhaustively. For some of the same questions, follow a link to another development and explain a consequential connection, qualification or counterexample. Will judges relevance by reading the result.
- A second dispatch of the same participant in the same commission receives no repeated landscape.
- A specialist dispatched on a new scope receives its opening leads, and a repeat on the same scope and revision receives only what changed.
- Changing a generator or a configuration value, for example a sweep filter, makes the affected answers report `current: false` until the regenerated artifacts serve.
- Naming a workspace the caller can't read is refused.
- Through the synthetic bank path, never genuine families: a test family's application is withheld from a requester holding it, shown and recorded as exposure for another, and a renamed declaration's bank entry still resolves to its survivor. Use the same fixture to show that a family used to construct the result remains ineligible as independent evidence after a rename or merge, even in another commission. A changed meaning or gloss cannot inherit the earlier assessment.

If the questions expose a deficiency, report the specific failure. Investigate organization, ranking, terminology and navigation as remedies before anything else. Model-written readings and embeddings need a separate decision.

## Relationships recorded once: what this removes

Will settled this on 17 December ([DECISIONS.md](DECISIONS.md#relationships-recorded-once), decisions 34–37). No declaration is created merely to record a relationship to existing mathematics (DESIGN, opening). Applied to the plan, it takes work away:

- **One resolver.** CE-39 builds it once for the bank, Library, reviews and Laboratory receipts. Resolve name and digest with source pin and path where needed through CE-36's mapping and CE-38's verified migrations (DESIGN §12). Return verified identity, checked translation or instance, or unresolved correspondence. Apply it to exposure and draw exclusions as well as display. Preserve past citations and validation at their original digests, including definition closure and relevant glosses. A rewritten name alone neither grants validation nor restores independence.
- **Library.** Library records cite existing declarations wherever Cascade already expresses the outside mathematics. CE-39 builds no new bridge Lean. A bridge stays, or is written, only where it establishes a substantive relationship between genuinely distinct formulations. An existing bridge whose statement `existing` shows to restate a corpus declaration is replaced by a reference when its record is next touched. No sweep is commissioned for it.
- **`Wanted` settlement.** Settlement is computed, and so is what a settled `Wanted` discharges. Nothing in CE-39 instantiates conditional theorems or maintains specialized copies. Where a hypothesis has become unnecessary, discharging it is ordinary consolidation with the existing engine, which migrates consumers and deletes the conditional twin, done by whoever is consolidating.
- **Specializations and corollaries.** The sweep's generalization and special-case leads, and the consolidation finder's `special_case` family, already surface specializations that only restate an instance. Consolidation removes those unless they give real utility. No new mechanism is needed.
- **Conversion (CE-40).** A tier-1 proved bridge stays with the conversion records against the pinned original, not in the maintained corpus. Identity through the mapping (tier 0) remains the first resort.
- **Case-derived constructions.** Lean keeps only the mathematically necessary abstraction. The bank keeps the case's identity, its values, its details, and the record that the construction was built from it, which also carries exposure through renames.

## Editions and automatic migration: amendments to CE-37 to CE-41

Will accepted these on 17 December ([DECISIONS.md](DECISIONS.md#editions-the-mathematical-namespace-and-automatic-migration), decisions 42–67). They build one comparison engine and make its applications ordinary. They add CE-41 and reconcile with the amendments above: continuous consolidation, orientation, and relationships recorded once. No other commission or consultation is added.

### CE-37

Operational records identify a mathematical revision by repository, commit, tree digest and build, never by a CascadeDev commit alone, because the mathematics moves to `Cascade` in CE-41. The facility is named **Commissions** in new documentation and interfaces. Renaming existing identifiers waits for the coordinated renaming.

Carry the existing preservation lease and phase rules forward. Expose the complete outstanding IDs on demand, exact return, handoff and revision boundaries, and unavailable inputs. Generate coverage from items actually examined. A correction need not count as a new pass. Exercise a late return, a later write after an empty pass and a missing base. Leave outgoing card paths alone.

For each routed assignment issue a fresh participant under the same commission and authority ceiling, with the residual key as purpose. Allow an authorized lead/session to issue it even when a specialist identified the need. Verify distinct return authorship, contribution and exposure attribution, including a refusal to elevate access and safe deferral on issuance failure. Keep restricted reads isolated.

### CE-38, in this order

The comparison engine comes first, because relocation verification is the engine restricted to M0 and M1. Everything else in CE-38 uses it. Apply decision 72 directly in CE-38. No operations commission or common framework is required.

**Verification results for the CE-38 brief.** Record execution separately from the finding and authorized next action. Include inputs, coverage, exclusions and evidence. Bind the engine’s plans to their inputs, reject stale applications and identify revisions and tool digests on evidence. A plan grants no authority. Check Release rule 1 with small fixtures.

| Release rule 1 | Decision 72 treatment |
|---|---|
| Pass | The check established the expected result. |
| Skip | The applicability assessment established independent, documented grounds for excluding the check. An unavailable test cannot justify its own exclusion. |
| Fail | The expected result was not established. Record a required check that could not run, timed out or exhausted resources as failed, preserving the execution reason. A completed comparison may establish incompatibility successfully. |
| Owner exception | Only Will may authorize adoption despite an outstanding failure. Record that action separately and preserve the failure. |

0. **The comparison engine** (DESIGN §14).
   - **Facts:** extend `memory.py facts`, CE-36's `Dump.lean` and its canonical digests to record, per declaration:
     - structural digests of statement and definition, with sameness decided by equality under σ, never by pretty-printed signatures;
     - attributes that affect consumers' proofs: `simp`, instance status and priority, reducibility, `ext`;
     - axioms and computability;
     - private declarations and generated auxiliaries, mapped to their parents.
     - complete binders and instance constraints per witness, local structure, transitive defining context under σ and proof grounding as separate observations (reuse the distinction in `memory.py digests`). Preserve exclusions and per-declaration axioms.
   - **Outputs:** classes M0–M3, unresolved status with its reasons, additions, the composed σ, completeness and coverage. Reconcile each source with its mapped survivor, intended removal, other demonstrated change or explicit gap. Never certify a relocation from a same-key intersection. Reuse loss accounting and residue scans. Keep standalone `migrate.py verify` out of relocation certification and reject unexplained key loss when used without a mapping. Give each unresolved reason its actual kind when an authorized requirement needs a specialist (§14). Reasons without such a requirement stay visible.
   - **Ledger:** one format with pinned directional recovery witnesses and full scope per §14. Verify theorem application or an allowed premise transformation, including the origin of arguments. Compare aligned bodies and relevant operations for definitions. Compose only checked joins. A failed search cannot prove inequivalence.
   - *Acceptance:*
     - the cases in DESIGN §14's composition table, each on a fixture: double rename, merge, rename then restatement, equivalence chain, module split, reuse, workspace spanning changes;
     - the edition A → B → A comparing as M0;
     - a structural match proposed and then verified, and an ambiguous match left unresolved;
     - lost computability classified M3;
     - an added `Classical.choice` reported;
     - an attribute change reported;
     - an extraction failure reported as unresolved, never as preservation or loss.
     - Reject an iff of unrelated proved propositions as recovery. Accept instantiation, currying and a valid strengthening in the recovery direction. Reject a reverse-only weakening and an equivalence silently dropping `[Nonempty α]`.
     - A theorem mentioning a changed definition shows upstream change even with identical local syntax. A proof-only change affects grounding separately. A valid rename alongside an unexplained disappearance cannot pass as complete preservation.
   - *Boundary fixtures (DESIGN §14, Toolchain changes).* Use tiny paired dependencies with fixed Cascade consumers, exercising both Mathlib and Lean core/standard-library ownership. No upstream release or large rebuild is needed for the fixtures.
     - Change a pin or proof only, holding axioms fixed. Expect M0 and no version increase from that change. Refactor an external body with checked preservation. Report it once with both affected consumers, without cascading M3.
     - Rename an upstream constant with a verified mapping, then change its type incompatibly. Check the affected uses on both sides. A broken build remains unresolved with its diagnostic. A proposed rename alone proves nothing.
     - Keep an external function’s name and type, change its result from `n + 1` to `n + 2` behind a wrapper, and observe the changed Cascade evaluation. Expect M3 by default for that operation and an unaffected control still M0. Withhold a required observation in a separate run. Expect unresolved, explicit coverage and no final number.
1. **Rename and relocation**, as above, with verification by the engine.
   - *Acceptance:* the existing fixture tree and negative controls, plus these four demonstrations:
     1. **Final-name disjointness.** A check maps each corpus module and declaration to its final name (`CascadeMemory.` → `Cascade.`). It refuses any collision with a foundation module's or declaration's planned final name. A fixture of each kind of collision is refused.
     2. **Verified prefix substitution.** The tool carries a fixture tree from `CascadeMemory.…` to `Cascade.…` as an M1 move, with imports, private names and auxiliaries mapped.
     3. **Private and generated declarations.** Moving a module that holds private declarations, instances and generated auxiliaries verifies under σ. A fixture with one private reference retargeted is refused.
     4. **A migration plan for the adopted mathematics.** The planned final organization of the foundation is a σ plan, and the engine checks it against 1.0.1 without editing the foundation. The Architect's structural tools display the prospective organization of all of Cascade, with planned final names, from that plan and the corpus.
2. **One corpus**, unchanged above, but the merged corpus uses the temporary root `CascadeMemory`. The `Corpus` level goes. Every declaration takes its final name in the `Cascade` namespace.
3. **Continue compression** as above.
4. **Pattern search and the Loogle question** as above.
5. **Organize by mathematics** as above, designing the organization for the whole body: the corpus's module homes, and the foundation's planned homes in the σ plan. Module paths are locations (DESIGN §13), so later moves need no compatibility assessment beyond the engine's.
6. **Integrity** as above, plus the final-name disjointness check in `memory.py check`.

### CE-39, alongside its other work

**Delivery and safeguards within existing steps (decisions 75–80).** Reuse the comparison, gateway, generated views and existing records. Replace the procedures they supersede in the staged definitions before activation. Verify the effective tools and signatures on real clients and dispatches. Avoid adding checklists to investigator skills.

- Steps 4 and 6a–6c. At `lean_check` and `workspace_publish`, match changed declarations against current `existing` and sweep results. Reuse work by revision, scope and access. Bound and rank notices per DESIGN §5, suppress repeats across both calls and leave the complete results callable. Test an exact match, repeat, stale index, newly relevant change and a restricted first reading. Generate extracted edges and coverage from existing views. No hand-authored Architect data file. Give jurors permitted comparison consequences once, withholding interpretations and recovery terms during independent work.
- Step 5. Supply statement-only first reads including needed definitions, with comments, glosses, prior judgments, original claim and leads withheld across packet and inspection paths. Record the first reading before revealing glosses, then the intended claim. Bind reviews atomically to the expected digest tuple and identify the fidelity target. Exercise a concurrent edit. No card-store retrofit or new mathematical exposure ledger.
- Step 6. Bind known claim identity privately at sealing. Resolve it through σ for eligibility, without disclosing the claim. Missing identity cannot certify claim-specific independence. Test exclusion of a witness source across a rename and another commission. Derive family answer coverage and explicit omissions separately from ordering. Keep the existing answer-before-unseal protections. Distinguish Library proposals, actual builds, current and stale assessments. Allow an absent Lean path on proposals. No automatic review queue.
- Check a small CT-02-style example. Can fresh readers distinguish necessity from sufficiency while citing generated integration consequences? Compare material read, repeated calls, omissions and independent discoveries. Separate research from engineering and delivery from examination. Tool calls alone cannot measure model spend. Reuse existing tests and usage reports. Summarize the Critic and Formalizer observations under the applicable [consultation questions](#deferred-specialist-review).

7. **Integration assessment.**
   - A required check on pull requests into `main` (`memory.yml`, `research-lean.yml`) runs the engine on head against merge-base, whatever kind of commission opened the PR.
   - It attaches the comparison record and refuses the conditions in DESIGN §14. The transition gate refuses M2 or M3 changes to adopted declarations outside a candidate until activation.
   - The server's refresh step (DESIGN §6) runs the engine after any advance of `main`, foundation or edition change, toolchain change, or tool or configuration change. It publishes the comparison against the last edition and the composed migration evidence.
   - Comparison records are keyed by revision pair and tool digests. Residual questions are keyed by declarations and evidence digest, with supersession, staleness and no loops as DESIGN §14 describes.
8. **Automatic dispatch, routed by kind** (decisions 61, 68–70).
   - Each residual question's kind selects its specialist from DESIGN §14's routing table. A specialist given a question of another kind returns it as a referral. The dispatched specialist gets its own participant ID under the dispatcher's commission and authority ceiling (CE-37).
   - Surface outstanding requirements compactly under the §5 disclosure and repetition rules. Exposure alone creates no assignment.
   - The hooks in `.claude/hooks/cascade_stop.py` inject the dispatch instruction and evidence packet at session start, after `workspace_publish` and before a PR is opened.
   - At Stop, automatically record any eligible undispatched question as deferred. Leave it pending if recording fails. Never block the turn or interfere with compaction, PRESERVE or handoff.
   - The PreToolUse record ensures one dispatch per question per session.
   - Questions with no active mathematical commission are delivered to the engineering session's start.
   - There is no hosted, scheduled or paid automatic invocation.
   - *Acceptance:* in a fresh Claude Code session on a disposable commission, an eligible question of each kind the engine actually emits leads to the right specialist being dispatched without the investigator asking. A Migration Assistant dispatched from that research commission names an engineering operation as a warranted action rather than performing it. A second session doesn't repeat an answered question. With dispatch made impossible, the question survives, stays visible in `commission_status`, and the edition comparison reports it as unresolved. Confirm compaction and normal Stop finish without lead administration. Record dormant routes as unexercised. Never manufacture live questions for route coverage. If the existing mechanisms prove unreliable, report the specific failure before adding anything more elaborate.
9. **Synchronization.** `workspace_sync` and revision rebase compose σ from the workspace's pin and present a plan: what is rewritten, what conflicts, which names are reused. They apply it only when the investigator asks, as a verified operation. This also takes up #455: a revision carried across a change with its base.
   - *Acceptance:* a workspace pinned before a rename, a merge and a reuse receives a correct plan. Nothing changes until it is applied, and the reused reference is reported, not rewritten.
10. **The comparison against the last edition** as a generated view, refreshed with the other indexes and stamped with the edition tag as well as the revision. It carries classes, σ, coverage, unresolved items and the lower bound or calculated number.
11. **The self-report** (DESIGN §14), generated from the comparison records and residual questions. It shows:
    - how many items were settled mechanically;
    - how many required a model, distinguishing dispatched, returned and still open questions;
    - each question's kind, response and disposition under DESIGN §14, with independent discovery as a separate optional flag;
    - recurring settled deterministic remedies as candidate operations. Show judgments, disputes, reframings and discoveries separately as leads, never scores.

    Specialists label their own returns. Count items once by question key and treat missing labels as unknown. Keep disputed or reframed requirements open until settled or shown inapplicable. Direct challenges to machinery premises to the responsible owner, normally engineering, without new authority or repeat specialist routing on unchanged evidence. Preserve decision 78's bounds and integration gates.

    *Acceptance.* Account for every question in the existing trials. Check a settlement with discovery, a repeated judgment that yields no candidate operation, a repeated reproducible remedy that does, and a contested premise still visible next session without redispatch.
12. **Toolchain events.** CE-39 owns event production. Verify the weekly Routine 6 task and reuse its stable Lean and matching Mathlib detection against the registry. The live routine proposes a registry PR. Adapt the staged path to emit the event once per new pair instead of running both paths. If the task cannot supply it, build a minimal detector in CE-39. Check a newer pair, a repeat, a release candidate and an unavailable source. Distinguish unknown from unchanged. No CE-42 tool is required. Step 50's trial build and the engine produce the comparison using CE-38’s external boundary. Preserve the two pins, compact upstream findings and affected-use evidence. Route only eligible unresolved requirements to the engineering session.

### CE-40

Complete, honest accounting against 1.0.1, using the population in decision 59: every declaration classified or unresolved with its reason, coverage stated, and σ composed from the foundation's migration plan and the corpus ledgers. CE-40 prepares no candidate and adopts nothing. During that accounting, count attempted theorem-iff recoveries rejected and locally identical items affected upstream. Use the existing fresh-reader checks to test changing the question or observation, withdrawing a ground and expanding possibilities. Retain these observations for the Teacher and Archivist questions in the [consultation](#deferred-specialist-review). Record retiring tool names and any successors in the existing inventory before removal for CE-43. No separate pilot.

### CE-41 · Edition mechanics

**Outcome:**

- One Lake package of mathematics in `Cascade`:
  - the corpus moved in;
  - the prefix substitution and the foundation's migration plan applied, both as verified migrations;
  - the engineering components separated into versioned components that run against an edition;
  - `BOOK/` prose replaced by generated documentation.
- Edition production: the edition manifest and its closure check; a generated release table; the runtime bundle and kernel checks through the existing workflows; the Migration Assistant invoked by the edition machinery to prepare and check the candidate, build the migration package and compute the number.
- Workspaces as `Cascade` checkouts, provisioned from the server's refreshed build of `main` so that no workspace rebuilds the mathematics.
- The revised migration runbook activated.
- The activation step that ends the transition gate, executed only when Will activates the edition arrangements.

**Depends on:** CE-38's engine and organization, CE-39's events, synchronization and comparison view, and CE-40's accounting.

**Boundaries:** CE-41 adopts nothing and numbers nothing on its own authority. The candidate it prepares goes to the Phase C commission, and to Will.

## CE-42+ roadmap

CE-42 through CE-45 are provisional labels. Reorder, combine or drop them after examining the actual workspace. **Scheduled** means intended, **provisional** names a decision and its trigger, **deferred** retains an option without a suitable occasion, and **declined** records a choice against a proposal. Will authorizes each issue and brief separately. Recheck availability against GitHub and the commission register at issuance. No later engineering commission gates ordinary mathematics or edition adoption.

| Plan | Disposition and trigger | What would complete it |
|---|---|---|
| [CE-42 · Operations](#the-operations-commission) | Deferred pending step 15a. | Identify recurring work that still merits a shared operation. |
| [CE-43 · Environment names](#coordinated-environment-renaming-after-ce-41) | Provisional after step 15a. Independent of step 16. | Verify callers, citations, workspaces and usage comparisons across the change. |
| [CE-44 · Specialist capabilities](#deferred-specialist-review) | Provisional. Consult after the step 16 Phase C return and at least one ordinary post-transition A or B return. | If warranted, scope only changes supported by comparable work. A repair, an amendment to existing work or no commission may suffice. |
| [CE-45 · Phase D readiness](#phase-d-readiness) | Provisional. Inventory after the first edition review, independently of CE-44. | Identify missing capabilities and demonstrate only approved gaps in isolation. Will separately decides registration and opening. |
| CE-46 onward | Unallocated. | Use ordinary investigations to identify further needs. |

### Workspace reassessment

At CE-41 close, inspect the actual workspaces, installed tools, active and staged runbooks, deployment scripts and remaining open work against CE-37–41 returns. Identify what survives, what can be retired, what remains manual and what needs repair. Bring Will the proposed changes to scope and order before issuing further engineering work. This examination is independent of step 16 and does not replace the later specialist consultation.

**Earlier repairs.** Handle the gateway defect independently. Reject explicit empty deploy steps before execution and preserve the existing omitted-steps default. With execution stubbed, verify omission, explicit empty and ordered selections. Correct both trigger tables against the step scripts, including conditional 46/47 and missing 69/71, and preserve 65 before 60 when required. Verify and repair the usage reader ([#383](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/383)) before using affected totals or interpreting missing calls. Check against known usage records. Neither repair waits for the reassessment.

### Outstanding work by destination

This routing index covers the transition decisions, inventory and open repository work reviewed on 18 December. Issue numbers identify evidence to check against the current revision. An open tracker alone does not establish an outstanding defect. Reconcile at the indicated point without reopening completed commissions or transferring owner decisions to engineering.

| Occasion | Work to reconcile |
|---|---|
| Current engineering and owner review | Keep the recovery drill and preservation work with CE-37 ([#489](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/489), PR [#491](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/491)). Check the atlas and superseded backups ([#386](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/386), [#394](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/394)), archive availability ([#435](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/435)) and commission closures, trials and custody ([#374](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/374), [#456](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/456), [#473](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/473)) with their owners. Preserve the live path pending decisions on PRs [#463](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/463), [#480](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/480) and [#481](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/481). |
| Before relying on affected tools | Verify current text against Lean results ([#379](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/379)), receipt linkage ([#366](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/366), [#369](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/369)), polling and cancellation ([#352](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/352), [#349](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/349)) and the refreshed client ([#468](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/468)). Route reproducible defects promptly to engineering. |
| CE-38 through CE-40 | Reconcile [#472](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/472) and [#461](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/461) against the recovery map ([#458](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/458)) and decisions 81–84. Account for unread sources, failed builds, duplicate families and withdrawals. Check surviving retrieval, revision, close and citation obligations ([#453](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/453), [#454](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/454), [#455](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/455), [#343](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/343), [#338](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/338), [#378](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/378)) against the successor and conversion evidence before retiring old paths. Keep unresolved mathematics and independent review ([#380](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/380), [#377](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/377)) with authorized investigations. |
| CE-39 and CE-40 | Check bank source dependence ([#309](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/309)) before claiming independent coverage. Reuse the recovery and conversion evidence from [#431](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/431), [#433](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/433) and [#437](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/437). Preserve Phase C isolation ([#416](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/416)). |
| First edition and CE-43 | Phase C recommends inclusion, pending candidate disposition and the calculated number. Will decides exceptions and adoption. Verify the status of the separate lessons deployment ([#322](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/322)) before changing public routes. |
| Specialist consultation | Reuse the structural-use follow-up ([#384](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/384)) and Architect design ([#396](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/396), [#398](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/398)) where relevant. Do not launch the comparative trial. Assess the [nine goals](DESIGN.md#specialist-goals-and-deferred-work) together. |
| Deferred | Scheduled Migration Assistant invocation, additional dispatch producers, graph interfaces, large trials, systematic correspondence search and lesson automation await demonstrated need. |
| Declined under current decisions | No automatic assignments from mere exposure, no automatic Library review queue, no blanket specialist modernization and no duplicate mathematical source for experiments. |

### Phase D readiness

Compare CE-24 ([#418](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/418)), the staged entry guidance, the Laboratory actually available after CE-41 and CE-39's application protections. Check what ToolBox and Bench already support for observations, experiments, competing implementations and reproducible trials. Trace a permitted application from case evidence to premises, declaration name and digest, including what remains undecided. Keep the link in the bank. Preserve blind exclusions, trial isolation and ordinary Phase C operation.

Distinguish existing capabilities, missing engineering and investigator instructions. Assess whether Phase D needs a dedicated skill to replace borrowed Phase A start and stop arrangements. Report an actionable gap or recommend no build. Neither this inventory nor an eventual engineering commission opens Phase D or authorizes inverse lookup.

### Phase C: the first post-conversion edition

Phase C reads the comparison against 1.0.1 and the candidate. It judges whether the consolidated body warrants an edition, and what to include or exceptionally exclude. It recommends the edition with its calculated number. Pending candidates such as `1.0.2-rc.1` (prose only) are either folded in or withdrawn, as Phase C recommends. Will adopts.

### Coordinated environment renaming after CE-41

After step 15a and authorization, use the surviving workspace and repository layout. Reuse a change-to-consumer map if one exists. Apply the names in DESIGN §13 consistently across documentation and interfaces, including **Laboratory** Track 1 (**ToolBox**) and Track 2 (**Bench**). Inventory affected commands, connectors, services, tools, workspace references and infrastructure before changing identifiers. Decide with Will which repository or path changes are warranted at that point. Include old and new tool names, retirements without replacement, splits and combinations in the inventory. Carry forward the pre-retirement names from conversion. Compare usage by equivalent function and mark breaks where semantics or coverage changed.

Verify that existing workspaces can still be opened, affected callers resolve the intended targets and earlier citations still resolve. This work is separate from mathematical renaming and edition adoption.

### Deferred specialist review

After both returns specified in the roadmap, the commissioning companion consults Will separately from CE-43. Ask which discoveries occurred on comparable assignments and which operation, lead or invitation gave someone the opportunity. Identify the trace or say it is unknown. Avoid causal claims from a before-and-after comparison. Will may commission a focused review, amend existing work or leave the goals on record. Review alone grants no implementation authority.

Use CT-02 and CE-36 003 only where the question, access and task are comparable. Reuse available operations evidence, CE-39 delivery and resolution records, CE-40 fresh readings and ordinary returns. Separate conversion and engineering traffic from investigation. Distinguish computation, delivery, use and benefit. Material delivered is only a proxy for reading. Include procedural context, repeated calls, verification, repairs and quality of inference. No diary, new evidence store or manufactured assignment.

Distinguish absent telemetry from observed non-use. Consider automation, lack of occasion, discoverability, overlap and missed contributions. If evidence is thin, name the next ordinary return that could distinguish explanations. Leave uncertainty explicit.

1. Which responsibilities disappeared into reliable operations?
2. Which recurring manual work could be calculated once and shared?
3. What reading could be spared without hiding a decisive limitation?
4. Which judgments depended on this specialty's particular evidence or expertise?
5. What more ambitious mathematics became feasible?
6. How did question types, dispatch packets, prior verdicts and invitations affect independence from the investigator and between specialists? Look for distinct routes even to the same counterexample.
7. Should the specialty remain distinct, narrow or merge? Has a mathematical activity emerged that no existing specialty adequately supports?

Require a concrete return or contrasting case for each recommendation. Propose shared operations once. For each, state the labor removed and the discovery it might foreclose. Distinguish defects, useful limits, obsolete instructions and ideas to defer.

## The operations commission

**Deferred under decisions 71 and 73.** At [step 15a](#workspace-reassessment), test the [six proposals](DESIGN.md#operations-proposals) against work still required. Keep DEPLOY and RECONCILE with the Migration Assistant in the meantime. Compare both runbooks before removing any procedure.

| Candidate | Question for the actual workspace |
|---|---|
| `reconcile_environment` | Which registry, service, build and deployed revision discrepancies escape current checks? Is the old register migration complete enough to retire `ops_reconcile`? |
| `deploy_plan` | Could one maintained trigger source derive ordered steps from the full diff? Distinguish none, selected steps, all and indeterminate. Never deploy for none or uncertainty. Account for partial execution before trusting a commit marker. |
| `upstream_check` | Does CE-39’s detector leave any recurring work beyond consulting its findings? |
| `pins_check` | Which consumer references remain outside registry and existing checks? |
| Candidate evidence | What receipt, axiom, manifest or kernel evidence remains to assemble after CE-41 edition production? |

If work is warranted, reuse existing commands and decision 72. Distinguish observation from execution authority, expose incomplete coverage and route contested results to the responsible engineer under decision 85. Test direct use by Will or an engineer and specialist diagnosis separately. No change to permissions, runbooks or specialist duties follows from this list.

## Administration amendments (Owner decision, 19 December 2026)

These apply the [administration decisions](DECISIONS.md#administration-owner-decision-19-december-2026) to the remaining commissions. They take precedence over earlier text in this file where the two differ.

- **CE-37.** Done on `main`: no Owner-only closure, and no preservation reckoning for engineering commissions (#499). Checkpoint two's preservation interfaces stay as built; nothing further is added for preservation into cards. The backup simplification below remains CE-37's follow-through after cutover.
- **CE-39.** The session-start and Stop hooks it builds also surface inherited unfinished work to whoever starts next: an open commission with no live session, an unstopped predecessor, A/B returns outstanding while cards are live. Nothing is ever routed "to the Owner"; questions with no commission go to the next engineering session. Revise the live instruction files directly in the switch PR rather than maintaining the staged copy and regenerating `CHANGES.patch`. Do not build a destination preservation workflow: the destination reads old preservation evidence and owes none.
- **CE-40.** Inventory historical A, B and RR returns mechanically as a conversion source, including those filed before `UNCOVERED_SINCE` and those of commissions never stopped, and report substantive losses once with the grouped conversion losses. No Archivist pass is owed for them.
- **CE-41.** Activation copies no instructions into account settings: the Phase A and B account skills are stubs that read the repository. "Will activates the edition arrangements" is one decision; it authorizes the whole ordinary execution that follows.
- **Step 9 (switch).** The phase skills live in `.claude/skills/` in the repository; the staged copies replace them there. The account-level copies are no longer replaced at the switch.

## Backup and recovery simplification (Owner decision, 19 December 2026)

Will asked for a backup and recovery arrangement that needs none of his participation when it works. He was comfortable with Git-based recovery and a copy on his Mac, and has no independent requirement for encryption. The Owner's key drill, recovery keys and recurring administrative tasks are removed as obligations. They are not conditions of CE-37, of any host move or of any migration, and no later plan may reinstate them. Principle: the engineering environment exists to support the mathematics.

**Done with this decision.** The Owner drill is out of DESIGN §7, the CE-37 conditions, [RECOVERY.md](../../RECOVERY.md), ENGINEERING.md and the Migration Assistant runbook. `scripts/owner-recovery-check.sh` stays only as an optional tool the Owner may run. Nothing schedules it or waits for it. Nothing was deleted: the existing archives, keys and recipients are untouched until the replacement below is demonstrated.

**What actually needs a copy beyond Git.** Already recoverable from GitHub history: adopted mathematics (`Cascade`), the environment (`Cascade-Development-Environment`), and the research memory (private `Cascade-Research-Memory`, pushed after every write). CE-37's Commissions store is its own Git repository on the server. Its history is inside the research archive and no private GitHub mirror is added: the existing arrangement recovers it, so no compelling requirement exists. Server-only data that needs the off-site snapshot: case bank, library registry and restricted texts, lessons readers' store, gateway state and secrets, atlas editions, commissions, and the unpublished work of workspaces.

**Where encryption stays, and why.** A concrete confidentiality reason exists for the bank (protected artifacts and ledger), the gateway state and `/etc/cascade` (tokens and secrets), the Library's restricted texts and readers' data. None exists for the research memory (already private plaintext on GitHub), atlas editions, or the commissions bundle. Total server loss can only be recovered from an off-server key for the sealed kinds, so those stay sealed to the server's key and the Owner's public recipient. Nothing routine depends on the Owner handling that key.

**Remaining work, after CE-37's cutover, in small separate changes:**
1. Stop sealing the non-confidential kinds (research with commissions, atlas, retired bundles that hold no protected material) so they recover from the backup repository with plain Git and no key.
2. Alert the Owner on a failed or stale backup or off-site push, and only then. Today a failed `cascade-backup.service` is visible in `ops_health` but nobody is told. The channel is the Owner's decision.
3. Remove duplicative machinery once the above is demonstrated by the server's own drill: the Owner script and its local snapshot mirror, and the recurring owner-action issue. Reduce the 60-archive local retention if disk allows.
4. Keep the weekly automated restore drill, the byte-identical off-site check, the part manifests and the interrupted-run guards. These are the checks against corruption and incomplete transfers.
5. Keep the recovery path documented in RECOVERY.md: clone the repositories, run `apply.sh`, restore the sealed kinds with the recorded server key (restored from the `lab/` archive) or with the Owner's key when the server is wholly lost.

## Where the next engineer begins

| What | Where |
|---|---|
| Repository | `WillWhittakerDHP/Cascade-Development-Environment` |
| Base branch | Current `main`. Pin the working revision at the start of each commission. |
| Approved design and plan | `CascadeServer/proposals/mathematical-memory/` on `main` after #478 merges: `DESIGN.md`, `DECISIONS.md`, `INVENTORY.md`, this file |
| Staged destination instructions | `CascadeServer/proposals/mathematical-memory/staged/`, mirroring the live paths. Not live: nothing reads them. They are revised in CE-39 and activated at the switch. |
| CE-36 successor tree and consolidation tools | Use the final account on #461 for the tree (#463), the verified callable routine and migration evidence. The reader and tools on `main` may describe a different revision. Check `lab_status` and the index report. |
| CE-36 guidance | #462 (includes #459) and #475, merged. Reconcile the staged instructions with the current live files before activation. |
| CE-35 recovery map | `CascadeMemory/recovery/` on `main` (#460). Reacquire the inputs at the freeze and reconcile changes since the dry run. |
| Maintained subjects' Lean | `CascadeMemory/Corpus/` on `main`. Merge with `Successor/` in CE-38. |
| Card store (to be frozen) | Private repository `Cascade-Research-Memory`, branch `research-memory`, served by `CascadeServer/research/cascade_research_service.py` |
| Commission registry (to be separated) | The same private repository, `research/commissions/`; binding in `app.py` `bound()` and the service's commission section |
| Facts and identity tools to build on | `CascadeMemory/memory.py` (`facts`, `digests()`, `changes`, `impact`), `CascadeMemory/tools/Facts.lean.in`, CE-36 `consolidation/Dump.lean` and `families.py` |
| Structural search | Gateway `search_theorems`, `trace_dependencies`, `shapes.py`, `structure.py`, `sweep.py`, `expindex.py`; CE-36 `consolidation/existing.py`, `migrate.py`, `index.py`; Loogle deploy steps 46–47 (Mathlib only today) |
| Import resolution | Lean 4.36.0 `src/Lean/Util/Path.lean` (`findRootWithExt`, `findOLean`): first entry with the root wins. Two trees cannot share a module root (DESIGN §14). |
| Mathematical source after CE-41 | `WillWhittakerDHP/Cascade`; adopted 1.0.1 at `d5e0bc5`, foundation candidates on its `candidate/*` and `claude/ce36-*` branches |
| Lab workspaces | Create fresh from the published branch (`workspace_create(base=…)`) on the active build reported by `lab_status`. Older workspaces are not authoritative. |

## Conversion economics

The figures below are from the CE-35 recovery map at memory `700b1109`: 1,583 records. 1,274 are current and 309 historical. 1,002 cite Lean and 581 do not; of those 581, 469 are current, about 170,000 words. There are 7,432 citations, 290 of them to Lean not in Git. Current cards hold 606,575 words in total.

### What a machine does, with no model calls

- **Historical records** (309): no successor, superseded. Each is checked against the frozen relation that superseded it.
- **Citation resolution.** Reuse the shared resolver. A match supplies a candidate for the cited part only. Require verified identity for tier 0. Test ambiguous, missing and multiple targets alongside the `A False` example.
- **Exact duplicates.** Group identical text and citations to shared survivors for one reading. Different hypotheses, applications, objections or residue still require their own disposition.
- **Grouping** (stage 9) by shared survivors, cited objects, concept terms and the CE-35 map, so each group is read once.
- **Exposure records** for every case that an application or case-derived construction uses.

### What needs reading, but not formalizing

CE-40 applies DESIGN §12's per-part dispositions to cards, subject accounts, relevant objections and inherited Lean commentary. Include items with no card citation. Account for changes between the dry run and the freeze. A matching conclusion never disposes of an argument. Recover useful constructions, intermediate steps, qualifications, counterexamples and open questions. Keep substantive dissent visible against what it examined. Move recovery locators to audit storage and remove superseded readings from the active corpus after recovery.

A classification pass reads every group's remaining text. The question is the same for every group: *what here is mathematics that can be stated, what is a construction, lemma or counterexample inside an argument, what is case, literature or computation material, and what is exploratory or historical?* About 170,000 words of no-Lean records, plus the argued sections of formal records, is roughly 0.5–1 million tokens of input. With output and grouping overhead the pass costs a few million tokens. It is done by group, never one model call per record.

### What needs mathematical judgment

- Formulating the surviving substantive content against the canonical vocabulary, and extracting constructions, lemmas and counterexamples from arguments.
- Exceptions: content that cannot be stated, fidelity disagreements, unreadable sources, meaningful losses.

### What deserves independent fidelity review

| Tier | Expected share | Review |
|---|---|---|
| 0 · Identity | Verified identical parts, including verified pure renames | Mechanical; a few sampled per family |
| 1 · Proved bridge | Restatements or instances with a checked relation to the original Lean | The bridge; the record-to-original step sampled |
| 2 · New formulation | Content stated from prose | Every item, by blind back-translation |
| 3 · Changed meaning | Deliberate corrections | Every item, back-translation plus the Critic |

### Matching workers to the stages

Run mechanically decidable stages on the Lab without model calls. Prepare a persistent JSON manifest for each mathematical family or batch, with pinned inputs, output paths and a validator. Save outputs in the commission workspace. Reuse completed work only when its inputs still match and its outputs validate. Where the runtime supports project workflows, save the orchestration for review and reuse. Recovery must work across client sessions.

Use economical workers to classify residue by family. Check the output schema and declaration references against the index. These checks cannot detect overlooked mathematics. At the start of each family, have an independent reader with strong mathematical judgment sample the original material, including parts proposed for elimination. Look especially for constructions, qualifications and counterexamples hidden in informal arguments or apparently redundant prose. If the reader finds missed content, revisit affected classifications and widen the review as needed before discarding anything.

Use strong mathematical judgment for extraction, formalization and independent fidelity review. Keep the formalizer’s reasoning hidden from the examiner. Use the first representative families to assess whether economical classification is reliable enough to continue and to measure costs by stage, including checks and rework.

### Estimate, to be replaced by measurement

How much substantive, stateable content survives elimination is the unknown that dominates cost. If grouping and elimination leave on the order of 100–250 statements to formulate, each needing tens of thousands of tokens with `lean_check` iterations, plus independent examination for tiers 2 and 3, the total is roughly **10–40 million tokens**. That's well below the earlier 50–100 million, because compression and elimination come first and there is no general proving.

The estimate is weak in two places: how much of the 469 no-Lean records is stateable mathematics, and how often fidelity review sends an item back. Step 7's mechanical dry run measures the volume and grouping of unmatched material. The first converted families estimate both the substantive fraction and the rework rate. Before authorizing the full run, Will sees from the mechanical stages and the first families:

- how much content was already expressed in Lean;
- how much disappeared through consolidation;
- how much needed new formalization;
- how much substantive reasoning was recovered from informal arguments;
- what the independent samples found among proposed eliminations, including missed mathematics and the scope of any recheck;
- how often independent readers disagreed about fidelity;
- actual expenditure per surviving contribution.

### CE-40 · Verify reasoning before removal

Reuse the representative old questions and the withdrawal account's worked shower inquiry. Give a fresh investigator the question and the replacement tools alone. Vary the question, the observation, a ground and the possibilities. Can the reader distinguish retaining some answer from retaining the particular answer, identify independent support after visibility is withdrawn, and explain which new observations or simultaneous sources require a changed model? Check the account's `stain-other-explanations` argument and `stain-variations-not-modelled` questions against their dispositions. An explicit limit of the original model is a valid answer. A previously available inference, distinction or question lost in conversion blocks removal until addressed.

In the workspace trials, assess whether investigators can recover and defend an adequate answer, distinguish it from a close result whose assumptions fail, and respond to objections on their merits. Look for sound judgment about when to stop and when further exploration would change understanding. An unchanged corpus can be an excellent outcome. Keep expected answers and trial identities out of public materials and investigator briefs.

## Ordinary investigation after the transition

What a commission does:

- **A lead in Phase A** thinks and experiments in a workspace. When something becomes stateable, the lead writes it at its home in the commission's corpus revision, alone or with the Formalizer if that helps: a theorem, a limit with its witness, a `Wanted`, a conditional result. Nothing else is owed. A return may keep exploratory thinking; it doesn't have to.
- **Phase B** starts from whatever it finds useful: search by statement shape or by words, declaration pages, scope views, open statements. It composes results against what exists, and settles the content of a distinction by proving what it makes possible or impossible.
- **Phase C** takes leads from the finder, the sweep and pattern search, consolidates, and leaves the corpus smaller.
- **The Architect and the Lexicographer** start each assignment with the opening leads for its scope, and investigate them as they judge best. The Archivist uses the same tools for the assignment in hand.
- **Every lead** starts with the compact landscape of the corpus and can go to any development or declaration in a call. The commissioning companion reaches the same views through the connector, without a dispatch.
- **Phase D**, when opened, records applications in the case bank, citing the declarations used by name and digest, with which premises the case's evidence is taken to satisfy. It adds Lean only for distinct mathematical content, with no reference to the case, and keeps conclusions about the world with the bank's examinations.

What keeps it that way without new governance:

- There is no other place to put mathematics. Card tools are gone, and the account file is generated.
- The corpus check refuses transitive `sorry`, non-standard axioms, duplicate homes and registered commission labels in module paths and namespaces.
- The revision machinery shows what a change reaches and which consumers break, so nobody is told to search first.
- The finder and sweep surface duplicates as leads, so Phase C and the Lexicographer find them without anyone searching on command.
- Views regenerate from the sources. A new theorem appears in every presentation that includes its objects, with nobody updating anything.
- Reviews outrun themselves when the mathematics changes, so nobody has to remember to reopen them.
- Every change is compared with its base and with the last edition mechanically. An eligible unresolved requirement of authorized work is dispatched automatically to the specialist suited to it, under decision 78. It stays visible until settled or shown inapplicable. Challenges to machinery premises follow the owner route in §14. The self-report distinguishes repeatable remedies from judgment and discovery.
- Status is computed. A `Wanted` is settled when someone proves or refutes it.
- No specialist is required for an ordinary contribution. Investigators are asked to do less: no account, no card, no filing, no archive of their thinking.

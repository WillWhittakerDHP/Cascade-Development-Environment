# Implementation order and conversion economics

Companion to [DESIGN.md](DESIGN.md) and [INVENTORY.md](INVENTORY.md). This begins from the state CE-36 leaves and proposes commissions. Nothing here is authorized until Will issues the commissions.

## Where CE-36 leaves us

CE-36 is still running. Its lead branch assembles a successor tree of research Lean from every branch, workspace-only file and divergent version, with a finder, migration engine, ledger and before/after account in `CascadeMemory/consolidation/`. Its guidance branch gives the Lexicographer an executable CONSOLIDATE remit. The figures in its account on 17 December are intermediate. **The commissions below start from CE-36's final integrated result and its final account, and this document is updated against them before any commission is issued.**

Three things will probably still be true when it closes, and they matter here. Check them against the final state:

- The maintained Lean is in two trees: the subjects' `CascadeMemory/Corpus/` and CE-36's `CascadeMemory/Successor/`.
- Module paths in `Successor/` are commission and recovery labels.
- Cards still cite declarations that CE-36 deleted. `mapping.json` resolves them.

CE-36's remaining preservation runs under the current rules, into cards. The cards are still the live store, and the freeze has not happened.

## Order of work

Tracks run concurrently where their inputs allow.

| Step | Work | Depends on | Kind |
|---|---|---|---|
| 0 | CE-36 completes. Its tree and tools (PR #463) and its guidance (PR #462, which carries #459) are merged or otherwise settled, and its final account is published. | — | CE-36 |
| 1 | **Extract the commission store** from the research service. Point `bind()`, the bank chain, preservation state and `research_log` at it. Back it up and add it to the Owner drill. | 0 | Engineering |
| 2 | **Rename and relocation first** (DESIGN §12, permanent mechanisms): `migrate.py rename` and `move`, verification under the renaming, the residue check, and the fixture tests with their negative controls. Then **one corpus**: merge `Corpus/` and `Successor/` with the move mechanism. Continue stage 3 (deductive compression). Extend pattern search to the corpus and settle whether a Loogle self-index is still needed. | 0 | Engineering + Lexicographer / Archivist |
| 3 | **Organize by mathematics** (stage 4). Derive module homes from shared constructions and dependencies. Rename module paths and namespaces with the permanent mechanism, in verified batches, until none carries a commission, recovery or role label. Run the unused-distinction and shared-witness scans as consolidation leads. | 2 | Phase C-like, executed |
| 4 | **Facts and status** over the whole corpus: one extraction, roles, digests including glosses, `Wanted` and its settlement, proposed partial resolutions and limit-to-hypothesis matches as leads | 2 (can start on the current trees) | Engineering |
| 5 | **Evidence stores and views.** Digest-keyed reviews; conclusions about the world kept in the bank ledger (no separate store); generated views with editions and last coherent edition; ranked word search; explicitly invoked historical search over returns; the Atlas re-keyed | 4 | Engineering |
| 6 | **Re-source what reads cards**: experimental-index work list, sweep open questions (to `Wanted`), bank `claim_record` re-keyed to declaration name and digest, resolved through the survivor mapping at read time, Lab registry links and Library records cited the same way, by one shared resolver | 1, 4 | Engineering |
| 6a | **Consolidation in ordinary use** (DESIGN §§4, 5, 6, 12): every canonical search on the one current population; index refresh and currency stamps run by the server; sweep filters; `existing` and the migration tool as first-class Lab tools; opening leads for the Architect and the Lexicographer | 2 (population), 3 (convention and label leads) | Engineering |
| 6b | **Mathematical orientation** (DESIGN §4, orientation): compact and extended landscape, budgeted development view, `landscape` and `development` tools, delivery at commission start without repetition, application protections in every retrieval path; sizes measured before budgets are fixed | 3, 4, 5 | Engineering |
| 7 | **Dry run of conversion stage 8** against an unfrozen snapshot, using `mapping.json`. This is read-only and sizes the rest. | 4 | Engineering |
| 8 | **Demonstration** (DESIGN §6): two clean regenerations of the reference views compared, a hand edit refused, generated material deleted without loss; then the seven readiness criteria (DESIGN §7) shown in a fresh session | 5, 6 | Engineering |
| 9 | **Switch the environment**: merge the drafted guidance, specialist definitions, phase skills (repository and account copies), the commissioning companion, MCP server instructions, stop-hook notices, `commission_status` text. The readiness criteria in DESIGN §7 are met first. | 1, 3, 5, 6, 6a, 6b, 8 | Will merges guidance |
| 10 | **Freeze and pin** the cards and accounts, at the same transition as step 9: server refuses writes, the repository is tagged, the bundle is verified in the Owner drill, reversal is demonstrated | 1, 9 | Will has approved the condition; the moment follows readiness |
| 11 | **Convert** (DESIGN §12, stages 8–11). The mechanical stages run in full. A few representative families are then converted with the real machinery, and Will authorizes the rest from what they measure. | 10 | Conversion commission |
| 12 | **Verify reasoning** with fresh readers on representative old questions, including relevance closure and withdrawal | 11 | Conversion commission |
| 13 | **Remove** the inherited store from the live environment; delete obsolete code paths, workflows and instructions | 12 | Will decides; engineering executes |

**Why this order.** Step 1 comes first because nothing can be frozen while it authorizes the Lab. Steps 2–3 come before the environment switch so that contributions land in the final module tree rather than in commission-named files. Within step 2 the rename and relocation mechanism comes first, so the merge and the reorganization exercise the machinery that stays. Steps 4–8 make the replacement usable before anyone is told to use it (Will's §1: the mechanisms work before card writing stops). Step 9 and the freeze come together, so there is no period in which the same mathematics is kept in two places. Step 7 lets the cost of conversion be measured before it is committed.

### The four commissions

The plan is approved. These are divisions of work: no number is issued or reserved, and the numbering follows whatever is free when each is opened. Each is sized so that no commission combines a production infrastructure migration with building the successor environment.

| | CE-37 · Commission registry | CE-38 · Coherent corpus | CE-39 · Permanent mechanisms | CE-40 · Transition |
|---|---|---|---|---|
| **Outcome** | Commissions, participants, returns, handoffs, transcripts, preservation state and write binding live in a store independent of the card store. Recovery and reversal are demonstrated in the Owner drill. | The permanent rename and relocation mechanism, verified under the renaming and tested, built **first**. Then one corpus tree in `CascadeMemory/`, merged and organized by mathematics with that mechanism, with mathematical module names and namespaces, building against the adopted foundation. Equivalence and deductive consolidation continued. Pattern search extended to the corpus, with a written finding on whether a Loogle self-index is still needed, and the self-index only if it is. | Whole-corpus facts and status, `Wanted`, digest-keyed reviews, conclusions about the world kept in the bank ledger, generated views with last coherent edition, search and historical search, re-sourced consumers, the regeneration demonstration, and the staged instructions revised against what was built. Consolidation in ordinary use: the one current population for canonical searches, server-run index refresh with currency stamps, sweep filters, first-class `existing` and migration tools, and opening leads for the Architect and the Lexicographer. Mathematical orientation: landscape, budgeted development views and their read-only tools, all mechanical. | Dry run, then the switch and freeze together, conversion of the mechanical stages and representative families, the full conversion when Will authorizes it, reasoning verification, removal of the inherited store, static archive for old links |
| **Depends on** | — | CE-36's final state; CE-37's commission store for the label check | CE-38's corpus interface (it can start before CE-38 finishes) and CE-37 for re-sourcing | CE-37, CE-38, CE-39, readiness demonstrated |
| **Boundaries** | No change to card semantics, bank data or permissions beyond the move. The architecture is the simplest that meets DESIGN §7 step 1. | No subject investigations. New mathematics only where a replacement, distinction or loss needs it. No adoption. No reorganization move made by hand where the mechanism could make it. | No activation of instructions or freeze. No card writes stopped. No new investigator procedures, and no specialist procedure attached to opening leads, orientation or index currency. No model calls in any infrastructure that organizes, examines or exposes the mathematics. No model-written readings or embeddings. | The full conversion spend needs Will's separate authorization. No adoption. Losses come to Will as grouped decisions. |
| **Will decides** | Merging infrastructure changes under ENGINEERING.md §5 | Foundation changes, if any are proposed | Merging the instruction changes | The freeze moment once readiness is shown; the full conversion budget; grouped losses; removal |

## Continuous consolidation: amendments to CE-38 and CE-39

Will accepted these on 17 December ([DECISIONS.md](DECISIONS.md#continuous-consolidation-settled-later-on-17-december), decisions 11–21). They make consolidation an ordinary capability rather than a recurring commission. They add to the two commissions above, reuse CE-36's machinery, and create no new service, store or specialist.

### CE-38, in this order

1. **Rename and relocation mechanism** (DESIGN §12, permanent mechanisms). Extend `migrate.py` with `rename` and `move`, taking a batch mapping σ. Resolve references from the dump and Lean's `.ilean` data. Verify preservation under σ: declaration sets correspond, statements are equal under σ, definition bodies are equal under σ with auxiliaries mapped, theorem axioms are unchanged. Run the residue check over non-Lean text, and write the ledger entry. If Lean 4.36's server handles a rename request for global declarations across files, it can supply the reference sites. It never replaces the verification.
   - *Acceptance:* the fixture tree passes (rename, swap, namespace move, module move, shadowing by `open`), and both negative controls are refused: a reference retargeted to a different constant of the same structure, and a dropped declaration. The tool runs from a Lab workspace through `python_script`.
2. **One corpus.** Merge `Corpus/` and `Successor/` with `move`. Every batch is verified, and the ledger records it.
3. **Continue compression** (stages 2–3) with the existing engine.
4. **Pattern search over the corpus, and the Loogle question.** Extend `search_theorems` `pattern` and `related` from the adopted build and experimental index to the one current population. Then compare it with Loogle over the same population on a fixed set of about twenty to thirty representative queries: hypothesis-to-conclusion patterns, constant mentions, subterm patterns, and queries from recent commissions' actual calls. Record recall against Loogle and latency. If pattern search misses what matters, build the self-index on the existing Loogle infrastructure. Otherwise retire the self-index from the plan. A short written finding goes in this directory.
5. **Organize by mathematics** (stage 4) with the mechanism. Rename module paths and namespaces until none carries a commission, recovery or role label. The reorganization is the mechanism's real test, and anything it exposes is fixed in the mechanism, not worked around by hand.
6. **Turn on the commission-label check** (DESIGN §6) once step 5 leaves no registered label in a module path or namespace. Add it to the corpus check (`memory.py check`, run by `memory.yml`) for `main` and for pull requests into `main`. It reads the labels from the commission store that CE-37 separates, plus `COMMISSIONS` and `RECOVERIES`, and leaves `lab/*` revisions and workspaces alone.
   - *Acceptance:* the check passes on the reorganized corpus. It refuses a fixture with each spelling of a registered ID (hyphenated, compact, lower case, followed by a word). It passes a fixture with a mathematical name containing the same letters and with a label followed by further digits. It doesn't run on a `lab/*` branch.

### CE-39, alongside its other work

1. **One current population** (DESIGN §4). Point `search_theorems`, the sweep, `existing` and pattern search at the adopted build plus the corpus at `main`. Keep per-commit experimental Lean for deliberate historical search, recovery and conversion only. Add the population parameter for a named workspace or revision, labelled in results. It reads only what the caller could already read under the commission, participant and exposure rules, and refuses otherwise. Naming confers no access. Every answer states its population, coverage limits and currency.
2. **Refresh and currency** (DESIGN §6). Run a server job on corpus advance, foundation change, and any change to a generator, extraction tool or configuration they read, with each artifact recording the code and configuration digests it was produced by: incremental build, dump, families, index, sweep, pattern index. Serve the last coherent edition on failure. Add the `current` stamp on every answer, and the index states to `lab_status`. Document all of it in `CascadeServer/OPERATIONS.md` and the consolidation README, not in a commission brief.
3. **Sweep filters.** Exclude compiler-generated declarations everywhere. In the unused-hypothesis kind, consider only explicit `Prop` hypotheses of theorems, never instance-implicit or underscored binders. Set a size floor for repeated constructions. Point `answers_question` at `Wanted`. Measure each kind's yield by reading a sample of about thirty leads before and after. A kind still dominated by noise is dropped.
4. **First-class tools.** Add `existing` as a read-only Lab tool. Add one migration tool (plan, run, rename, move, verify), bound to a workspace, commission and participant, that writes only in that workspace. Build, dump and index stay server jobs.
5. **Opening leads** (DESIGN §5). Generate a short, ranked, currency-stamped set of leads for an assignment's scope, by role, from the sweep, families, residuals, the convention and label checks and the build status. Deliver it with the Architect's and the Lexicographer's dispatch, preferring automatic injection at specialist start where Claude Code supports it, and otherwise as the dispatch's own content. Keep it to what fits comfortably in a specialist's context, with the full list one call away. Nothing is required of the recipient.
   - *Acceptance:* a fresh dispatch of each specialist, on a real scope, starts with its leads in context. Their currency stamp matches `lab_status`.
6. **Guidance.** Revise the staged specialist definitions, `EXISTING_MATHEMATICS.md`, the Phase C advice and the consolidation README against what was actually built. The staged drafts already state the responsibilities: the Lexicographer's widened charter, the Architect's and Lexicographer's opening leads, and the Archivist's assignment-bound use. They are activated at the switch with the rest.

### Testing and expense

Fixtures and negative controls for the mechanism. One real reorganization as its exercise. Sample-based yield measurement for the sweep. A query set for the pattern-search comparison. Fresh-dispatch checks for the opening leads. No controlled study, no new harness, and no model calls in any refresh or sweep.

## Mathematical orientation: amendments to CE-39

Will accepted these on 17 December ([DECISIONS.md](DECISIONS.md#mechanical-infrastructure-and-mathematical-orientation), decisions 22–31). They stay within CE-39 and reuse its facts, views, indexes and refresh. Everything here is mechanical: no model calls, and no description of the mathematics maintained beside the Lean.

1. **Measure first.** Once CE-38 has organized the corpus, generate both landscape forms and three representative development views, and record their sizes. Set the delivered forms and budgets from those figures. The design's estimates are only starting points: about 3,000–5,000 tokens for the compact landscape, 8,000–15,000 for the extended one and about 8,000 for the default development view.
2. **Landscape generator** (DESIGN §4, orientation), compact and extended. It works from the module tree, the whole-corpus facts (roles, kinds, references, standing) and the primitive glosses. It is refreshed with the other indexes under DESIGN §6 and carries the same currency stamp.
3. **Budgeted development view.** This is the default rendering of CE-39's development view: definitions, headline statements by use, limits, `Wanted`, lemmas by name grouped by definition, and related developments. The full rendering and single groups are available on request.
4. **Read-only tools.** `landscape` and `development` go in the Lab gateway under the existing read scopes. `inspect_definition` returns the declaration view. The connector's server instructions name `landscape` first, for the commissioning companion and any client.
5. **Delivery without repetition.** The compact landscape is delivered at commission start to the lead, through the opening-leads mechanism. Delivery is keyed to commission, participant and landscape revision. A later assignment or session of the same participant gets only the developments that changed, or nothing. Dispatched workers don't receive the general landscape automatically. The Architect's and Lexicographer's opening leads are different: they are delivered for each genuinely new assignment scope, whoever dispatches the specialist. They are keyed to commission, participant, scope and index revision, so a repeated scope gets only what changed.
6. **Ranked word search.** `search_theorems` statement and docstring search moves from requiring every word to a ranked match on any words. It ranges over names split into words, glosses, docstrings and the names of the constants a statement mentions. This uses the existing index, with no model calls.
7. **Applications and their protections** (DESIGN §§3, 4). The case bank refers to the mathematics, and the corpus never refers to cases. An application is a bank entry: the existing `claim_record`, re-keyed in step 6 to declaration name and statement digest, carrying the premise-by-premise assessment next to the evidence. A declaration's applications are read by one access-controlled bank query. It reuses the bank's exposure, draw, reservation, sealing and holdout logic, withholds what the requester may not see with a notice, and records exposure for what it shows. The landscape and development views carry at most counts. There are no application modules, and nothing in the corpus needs filtering.
8. **Guidance.** The staged phase skills, the commissioning companion's notes and the specialist directory say what arrives at the start and which tools give more. Nothing obliges anyone to use it.

**Acceptance, proportionately.**

- The sizes are measured and recorded, and the budgets are set from them.
- Five ordinary-language questions are written by Will, or taken from past commission briefs, without Cascade's terms. A fresh agent gets only the compact landscape and the read-only tools. For each question, record whether it found a relevant development and a statement it didn't know of, without loading proofs or searching exhaustively. Will judges relevance by reading the result.
- A second dispatch of the same participant in the same commission receives no repeated landscape.
- A specialist dispatched on a new scope receives its opening leads, and a repeat on the same scope and revision receives only what changed.
- Changing a generator or a configuration value, for example a sweep filter, makes the affected answers report `current: false` until the regenerated artifacts serve.
- Naming a workspace the caller can't read is refused.
- Through the synthetic bank path, never genuine families: a test family's application is withheld from a requester holding it, shown and recorded as exposure for another, and a renamed declaration's bank entry still resolves to its survivor.

If the questions expose a deficiency, report the specific failure. Investigate organization, ranking, terminology and navigation as remedies before anything else. Model-written readings and embeddings need a separate decision.

## Relationships recorded once: what this removes

Will settled this on 17 December ([DECISIONS.md](DECISIONS.md#relationships-recorded-once), decisions 34–37). No declaration is created merely to record a relationship to existing mathematics (DESIGN, opening). Applied to the plan, it takes work away:

- **One resolver.** The case bank, the Library, the review store and Laboratory receipts all cite declarations by name and statement digest, resolved through the consolidation index's survivor mapping when read. CE-39 builds that resolver once, for the bank's `claim_record`, and the others reuse it. No store rewrites its references after a rename or a merge, and none inherits validation across a changed digest.
- **Library.** Library records cite existing declarations wherever Cascade already expresses the outside mathematics. CE-39 builds no new bridge Lean. A bridge stays, or is written, only where it establishes a substantive relationship between genuinely distinct formulations. An existing bridge whose statement `existing` shows to restate a corpus declaration is replaced by a reference when its record is next touched. No sweep is commissioned for it.
- **`Wanted` settlement.** Settlement is computed, and so is what a settled `Wanted` discharges. Nothing in CE-39 instantiates conditional theorems or maintains specialized copies. Where a hypothesis has become unnecessary, discharging it is ordinary consolidation with the existing engine, which migrates consumers and deletes the conditional twin, done by whoever is consolidating.
- **Specializations and corollaries.** The sweep's generalization and special-case leads, and the consolidation finder's `special_case` family, already surface specializations that only restate an instance. Consolidation removes those unless they give real utility. No new mechanism is needed.
- **Conversion (CE-40).** A tier-1 proved bridge stays with the conversion records against the pinned original, not in the maintained corpus. Identity through the mapping (tier 0) remains the first resort.
- **Case-derived constructions.** Lean keeps only the mathematically necessary abstraction. The bank keeps the case's identity, its values, its details, and the record that the construction was built from it, which also carries exposure through renames.

## Where the next engineer begins

| What | Where |
|---|---|
| Repository | `WillWhittakerDHP/Cascade-Development-Environment` |
| Base branch | `main` (at `ab52d6f2` when this plan was written) |
| Approved design and plan | `CascadeServer/proposals/mathematical-memory/` on `main` once the planning pull request merges: `DESIGN.md`, `DECISIONS.md`, `INVENTORY.md`, this file |
| Staged destination instructions | `CascadeServer/proposals/mathematical-memory/staged/`, mirroring the live paths. Not live: nothing reads them. They are revised in CE-39 and activated at the switch. |
| CE-36 successor tree and consolidation tools | PR #463, branch `claude/happy-carson-nd7jlx`: `CascadeMemory/Successor/` and `CascadeMemory/consolidation/` (README, `finder.py`, `migrate.py`, `tree.py`, `account.py`, `mapping.json`, `ledger/`). Use the branch head, or `main` once merged. |
| CE-36 guidance | PR #462, branch `claude/ce36-guidance` (carries #459). The staged instructions were drafted on top of it at `55ca07f4`. |
| CE-35 recovery map | PR #460, branch `claude/friendly-hawking-7optz9`: `CascadeMemory/recovery/` (conversion input) |
| Maintained subjects' Lean | `CascadeMemory/Corpus/` on `main`. Merge with `Successor/` in CE-38. |
| Card store (to be frozen) | Private repository `Cascade-Research-Memory`, branch `research-memory`, served by `CascadeServer/research/cascade_research_service.py` |
| Commission registry (to be separated) | The same private repository, `research/commissions/`; binding in `app.py` `bound()` and the service's commission section |
| Facts and identity tools to build on | `CascadeMemory/memory.py` (`facts`, `digests()`, `changes`, `impact`), `CascadeMemory/tools/Facts.lean.in`, CE-36 `consolidation/Dump.lean` and `families.py` |
| Structural search | Gateway `search_theorems`, `trace_dependencies`, `shapes.py`, `structure.py`, `sweep.py`, `expindex.py`; CE-36 `consolidation/existing.py`, `migrate.py`, `index.py`; Loogle deploy steps 46–47 (Mathlib only today) |
| Lab workspaces | Create fresh from the published branch (`workspace_create(base=…)`) on the active build reported by `lab_status`. Older workspaces are not authoritative. |

## Conversion economics

The figures below are from the CE-35 recovery map at memory `700b1109`: 1,583 records. 1,274 are current and 309 historical. 1,002 cite Lean and 581 do not; of those 581, 469 are current, about 170,000 words. There are 7,432 citations, 290 of them to Lean not in Git. Current cards hold 606,575 words in total.

### What a machine does, with no model calls

- **Historical records** (309): no successor, superseded. Each is checked against the frozen relation that superseded it.
- **Citation resolution.** Every citation is resolved through CE-36's `mapping.json` to a survivor, with digests compared. This produces the *expressed by* candidates.
- **Exact duplicates.** The 197 textually identical statements and CE-36's merged families collapse records citing the same survivor.
- **Grouping** (stage 9) by shared survivors, cited objects, concept terms and the CE-35 map, so each group is read once.
- **Exposure records** for every case that an extracted application uses.

### What needs reading, but not formalizing

A classification pass reads every group's residue: the text of current records not carried by surviving declarations. The question is the same for every group: *what here is mathematics that can be stated, what is a construction, lemma or counterexample inside an argument, what is case, literature or computation material, and what is exploratory or historical?* About 170,000 words of no-Lean records, plus the argued sections of formal records, is roughly 0.5–1 million tokens of input. With output and grouping overhead the pass costs a few million tokens. It is done by group, never one model call per record.

### What needs mathematical judgment

- Formulating the surviving substantive content against the canonical vocabulary, and extracting constructions, lemmas and counterexamples from arguments.
- Exceptions: content that cannot be stated, fidelity disagreements, unreadable sources, meaningful losses.

### What deserves independent fidelity review

| Tier | Expected share | Review |
|---|---|---|
| 0 · Identity | Most formal records whose citations map to survivors at unchanged digests | Mechanical; a few sampled per family |
| 1 · Proved bridge | Restatements with a checked relation to the original Lean | The bridge; the record-to-original step sampled |
| 2 · New formulation | Content stated from prose | Every item, by blind back-translation |
| 3 · Changed meaning | Deliberate corrections | Every item, back-translation plus the Critic |

### Matching workers to the stages

Run mechanically decidable stages on the Lab without model calls. Prepare a persistent JSON manifest for each mathematical family or batch, with pinned inputs, output paths and a validator. Save outputs in the commission workspace. Reuse completed work only when its inputs still match and its outputs validate. Where the runtime supports project workflows, save the orchestration for review and reuse. Recovery must work across client sessions.

Use economical workers to classify residue by family. Check the output schema and declaration references against the index. These checks cannot detect overlooked mathematics. At the start of each family, have an independent reader with strong mathematical judgment sample the original material, including parts proposed for elimination. Look especially for constructions, qualifications and counterexamples hidden in informal arguments or apparently redundant prose. If the reader finds missed content, revisit affected classifications and widen the review as needed before discarding anything.

Use strong mathematical judgment for extraction, formalization and independent fidelity review. Keep the formalizer’s reasoning hidden from the examiner. Use the first representative families to assess whether economical classification is reliable enough to continue and to measure costs by stage, including checks and rework.

### Estimate, to be replaced by measurement

How much substantive, stateable content survives elimination is the unknown that dominates cost. If grouping and elimination leave on the order of 100–250 statements to formulate, each needing tens of thousands of tokens with `lean_check` iterations, plus independent examination for tiers 2 and 3, the total is roughly **10–40 million tokens**. That's well below the earlier 50–100 million, because compression and elimination come first and there is no general proving.

The estimate is weak in two places: how much of the 469 no-Lean records is stateable mathematics, and how often fidelity review sends an item back. Step 7's dry run measures the first. The first converted families measure the second. Before authorizing the full run, Will sees from the mechanical stages and the first families:

- how much content was already expressed in Lean;
- how much disappeared through consolidation;
- how much needed new formalization;
- how much substantive reasoning was recovered from informal arguments;
- what the independent samples found among proposed eliminations, including missed mathematics and the scope of any recheck;
- how often independent readers disagreed about fidelity;
- actual expenditure per surviving contribution.

## Ordinary investigation after the transition

What a commission does:

- **A lead in Phase A** thinks and experiments in a workspace. When something becomes stateable, the lead writes it at its home in the commission's corpus revision, alone or with the Formalizer if that helps: a theorem, a limit with its witness, a `Wanted`, a conditional result. Nothing else is owed. A return may keep exploratory thinking; it doesn't have to.
- **Phase B** starts from whatever it finds useful: search by statement shape or by words, declaration pages, scope views, open statements. It composes results against what exists, and settles the content of a distinction by proving what it makes possible or impossible.
- **Phase C** takes leads from the finder, the sweep and pattern search, consolidates, and leaves the corpus smaller.
- **The Architect and the Lexicographer** start each assignment with the opening leads for its scope, and investigate them as they judge best. The Archivist uses the same tools for the assignment in hand.
- **Every lead** starts with the compact landscape of the corpus and can go to any development or declaration in a call. The commissioning companion reaches the same views through the connector, without a dispatch.
- **Phase D** records applications in the case bank, citing the declarations used by name and digest, with which premises the case's evidence is taken to satisfy. It adds Lean only for distinct mathematical content, with no reference to the case, and keeps conclusions about the world with the bank's examinations.

What keeps it that way without new governance:

- There is no other place to put mathematics. Card tools are gone, and the account file is generated.
- The corpus check refuses `sorry` and duplicate homes.
- The revision machinery shows what a change reaches and which consumers break, so nobody is told to search first.
- The finder and sweep surface duplicates as leads, so Phase C and the Lexicographer find them without anyone searching on command.
- Views regenerate from the sources. A new theorem appears in every presentation that includes its objects, with nobody updating anything.
- Reviews outrun themselves when the mathematics changes, so nobody has to remember to reopen them.
- Status is computed. A `Wanted` is settled when someone proves or refutes it.
- No specialist is required for an ordinary contribution. Investigators are asked to do less: no account, no card, no filing, no archive of their thinking.

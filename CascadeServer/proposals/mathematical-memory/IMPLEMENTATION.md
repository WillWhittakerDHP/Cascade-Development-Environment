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
| 2 | **One corpus.** Merge `Corpus/` and `Successor/`. Continue stage 3 (deductive compression). Build and verify the Loogle self-index. | 0 | Engineering + Lexicographer / Archivist |
| 3 | **Organize by mathematics** (stage 4). Derive module homes from shared constructions and dependencies; rename module paths. Run the unused-distinction and shared-witness scans as consolidation leads. | 2 | Phase C-like, executed |
| 4 | **Facts and status** over the whole corpus: one extraction, roles, digests including glosses, `Wanted` and its settlement, proposed partial resolutions and limit-to-hypothesis matches as leads | 2 (can start on the current trees) | Engineering |
| 5 | **Evidence stores and views.** Digest-keyed reviews; interpretive-conclusion records against applications; generated views with editions and last coherent edition; search readings; explicitly invoked historical search over returns; the Atlas re-keyed | 4 | Engineering |
| 6 | **Re-source what reads cards**: experimental-index work list, sweep open questions, bank `claim_record`, Lab registry links | 1, 4 | Engineering |
| 7 | **Dry run of conversion stage 8** against an unfrozen snapshot, using `mapping.json`. This is read-only and sizes the rest. | 4 | Engineering |
| 8 | **Demonstration** (DESIGN §6): two clean regenerations of the reference views compared, a hand edit refused, generated material deleted without loss; then the seven readiness criteria (DESIGN §7) shown in a fresh session | 5, 6 | Engineering |
| 9 | **Switch the environment**: merge the drafted guidance, specialist definitions, phase skills (repository and account copies), the commissioning companion, MCP server instructions, stop-hook notices, `commission_status` text. The readiness criteria in DESIGN §7 are met first. | 1, 3, 5, 6, 8 | Will merges guidance |
| 10 | **Freeze and pin** the cards and accounts, at the same transition as step 9: server refuses writes, the repository is tagged, the bundle is verified in the Owner drill, reversal is demonstrated | 1, 9 | Will has approved the condition; the moment follows readiness |
| 11 | **Convert** (DESIGN §12, stages 8–11). The mechanical stages run in full. A few representative families are then converted with the real machinery, and Will authorizes the rest from what they measure. | 10 | Conversion commission |
| 12 | **Verify reasoning** with fresh readers on representative old questions, including relevance closure and withdrawal | 11 | Conversion commission |
| 13 | **Remove** the inherited store from the live environment; delete obsolete code paths, workflows and instructions | 12 | Will decides; engineering executes |

**Why this order.** Step 1 comes first because nothing can be frozen while it authorizes the Lab. Steps 2–3 come before the environment switch so that contributions land in the final module tree rather than in commission-named files. Steps 4–8 make the replacement usable before anyone is told to use it (Will's §1: the mechanisms work before card writing stops). Step 9 and the freeze come together, so there is no period in which the same mathematics is kept in two places. Step 7 lets the cost of conversion be measured before it is committed.

### The four commissions

The plan is approved. These are divisions of work: no number is issued or reserved, and the numbering follows whatever is free when each is opened. Each is sized so that no commission combines a production infrastructure migration with building the successor environment.

| | CE-37 · Commission registry | CE-38 · Coherent corpus | CE-39 · Permanent mechanisms | CE-40 · Transition |
|---|---|---|---|---|
| **Outcome** | Commissions, participants, returns, handoffs, transcripts, preservation state and write binding live in a store independent of the card store. Recovery and reversal are demonstrated in the Owner drill. | One corpus tree in `CascadeMemory/`, organized by mathematics, with mathematical module names, building against the adopted foundation. Equivalence and deductive consolidation continued. A pinned, verified Loogle self-index. | Whole-corpus facts and status, `Wanted`, digest-keyed reviews, conclusion records for claims about the world, generated views with last coherent edition, search and historical search, re-sourced consumers, the regeneration demonstration, and the staged instructions revised against what was built | Dry run, then the switch and freeze together, conversion of the mechanical stages and representative families, the full conversion when Will authorizes it, reasoning verification, removal of the inherited store, static archive for old links |
| **Depends on** | — | CE-36's final state | CE-38's corpus interface (it can start before CE-38 finishes) and CE-37 for re-sourcing | CE-37, CE-38, CE-39, readiness demonstrated |
| **Boundaries** | No change to card semantics, bank data or permissions beyond the move. The architecture is the simplest that meets DESIGN §7 step 1. | No subject investigations. New mathematics only where a replacement, distinction or loss needs it. No adoption. | No activation of instructions or freeze. No card writes stopped. No new investigator procedures. | The full conversion spend needs Will's separate authorization. No adoption. Losses come to Will as grouped decisions. |
| **Will decides** | Merging infrastructure changes under ENGINEERING.md §5 | Foundation changes, if any are proposed | Merging the instruction changes | The freeze moment once readiness is shown; the full conversion budget; grouped losses; removal |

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
| Structural search | Gateway `search_theorems`, `trace_dependencies`, `shapes.py`, `structure.py`, `sweep.py`, `expindex.py`; Loogle deploy steps 46–47 (Mathlib only today) |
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
- **Phase C** takes leads from the finder, the sweep and the Loogle self-index, consolidates, and leaves the corpus smaller.
- **Phase D** writes application declarations whose hypotheses are the modelling premises, cites the case, and keeps conclusions about adequacy with the bank's examinations.

What keeps it that way without new governance:

- There is no other place to put mathematics. Card tools are gone, and the account file is generated.
- The corpus check refuses `sorry` and duplicate homes.
- The revision machinery shows what a change reaches and which consumers break, so nobody is told to search first.
- The finder and sweep surface duplicates as leads, so Phase C and the Lexicographer find them without anyone searching on command.
- Views regenerate from the sources. A new theorem appears in every presentation that includes its objects, with nobody updating anything.
- Reviews outrun themselves when the mathematics changes, so nobody has to remember to reopen them.
- Status is computed. A `Wanted` is settled when someone proves or refutes it.
- No specialist is required for an ordinary contribution. Investigators are asked to do less: no account, no card, no filing, no archive of their thinking.

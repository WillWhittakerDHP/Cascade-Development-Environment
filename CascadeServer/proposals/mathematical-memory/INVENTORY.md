# Engineering inventory for the transition to Lean as the sole source

Companion to [DESIGN.md](DESIGN.md). It covers every component that today produces or consumes cards, card relations, card reviews, settlement, subject accounts or views generated from them. It is based on a read-only survey of `main` plus the CE-36 guidance (since merged in #462), `claude/happy-carson-nd7jlx` (the CE-36 successor tree and consolidation tools), the CE-35 branches and `atlas`, on 17 December 2026. Line numbers refer to `main` at `ab52d6f2`.

**R** retain · **A** adapt · **X** replace · **D** delete after the transition (frozen in recovery storage where it holds history)

## Couplings that set the order

1. **The commission registry lives in the card repository.** Commissions, participants, returns, handoffs, transcripts and preservation state are kept under `research/commissions/` in `Cascade-Research-Memory`. The `bind()` check that authorizes every bank, workspace, Library and release write reads them (`app.py` `bound()` at 166, `library.py:70`, `release.py:468`), and the bank's continuation chain depends on them. Freezing or removing the card store before this registry moves would stop the whole Lab. **This is the first engineering task.**
2. **The experimental index takes its work list from cards.** `expindex.cited_units()` reads `/exp_units`, the experimental files cited by cards. Re-source it from the corpus tree and the pinned population.
3. **The sweep takes its open questions from cards.** `candidates.open_questions()` feeds the `answers_question` kind. Re-source it from `Wanted` constants.
4. **The bank stores card identifiers in `claim_record`** (`cascade_bank_service.py:53`, events, `/provenance`). The ledger is hash-chained and immutable. New entries name a declaration and its digest, or a case-bank claim. Historical entries stay readable through the recovery map (`former-ids.json` plus CE-36's `mapping.json`).
5. **CE-36 deletes duplicate declarations, which strands existing citations.** Use the shared resolver with the original pin and path. A reference to a survivor can require a specific instantiation. Preserve ambiguities for conversion.
6. **Out-of-repo consumers** include:
   - the private memory repository and its working-edition branches;
   - `cascadelab.dev/atlas/` permalinks by memory commit and card;
   - the encrypted backups and the Owner's recovery mirror;
   - the connector's MCP server instructions;
   - `GUIDANCE/CHATGPT.md`;
   - the account-level phase A and B skills;
   - the stop hook's notices in every commission session.

## Machinery affected by the evidential refinement

Will refined the evidential rule on 17 December 2026 (DESIGN §9; `GUIDANCE/README.md#conclusions-and-resolution` in the staged instructions). A purely mathematical question is resolved mathematically. Evidence for a premise in one situation comes from that situation. A claim of model adequacy across a class requires independent draws and substantive independent review.

| Component | Today | Change during implementation |
|---|---|---|
| `research_settle` (`app.py` 1752–1776) and the service's settle path (`cascade_research_service.py` 3225–3290, `CLAIM_TYPES`) | `conclusion=true` with `claim_type` `formal`, `interpretive` or `both`. Formal needs a `formal` grade with Lean, plus a review from another commission. Draws are required only for interpretive. | The machinery already separates the kinds. In the destination a formal claim is computed from the proof, with no settlement call. Fidelity is a review keyed to digests, filed when someone asks. The interpretive gate (scope, a qualifying draw or concluded sealed examination, an independent review) moves unchanged to the bank ledger, recorded with the case entry that cites the declarations. Mixed claims are recorded part by part. |
| `resolution_test.py`, `binding_test.py`, `rekey_test.py` | Exercise the formal path | Retire with `research_settle`. Keep interpretive-gate tests against the new record. |
| Live `CLAUDE.md` ("their one firm rule"), live `GUIDANCE/README.md` (conclusions and resolution), `FORMAT.md` §8 | Require draws and review for every research conclusion, including formal ones: stricter than the server | Replaced at the switch by the staged texts. `FORMAT.md` is deleted with the card store. |
| `CascadeServer/README.md` ("Settlements and conclusions"), connector instructions | Describe `research_settle` | Rewritten with the mechanisms (CE-39) |
| Gateway `verified_evidence()` (`app.py` ~1726), bank `/provenance` | Check draw evidence for settlement | Retained for interpretive conclusions |

## Server tools (`CascadeServer/gateway/cascade_gateway/app.py`)

| Tool | Today | Destination | Class |
|---|---|---|---|
| `research_on` (1310) | Cards on a concept, `maintained` field, shape and structural leads | "What is known about X": the landscape and development views, mechanically generated from declarations, glosses and extracted relationships, with applications as counts. Shape and structural leads are kept. | X (leads R) |
| `research_search` (1334) | Cards; `decl=` citation lookup; `open=true` | `search_theorems` by statement, docstring and shape, plus the generated open-statements view (`Wanted`) | X |
| `research_get`, `research_history` | Card body, relations, revisions | Declaration page: `inspect_definition` plus standing, reviews at digest, scope, applications | X |
| `research_grounds` | `depends_on`, carries, exposure | `trace_dependencies` with grounding digests | X |
| `research_between`, `research_partners` | Relation graph (`cascade.structure/1`) | The same schema over the declaration dependency graph, with statement and proof edges kept apart | A |
| `research_changes` | Card history (`cascade.changes/1`) | Facts digests across corpus commits (`memory.py changes` already does this per subject) | A |
| `research_view` | Register, findings, objections, settlement candidates, exposed, preservation, unlinked, outrun | Generated lists (DESIGN §4). `preservation` moves with the commission store. | D / A |
| `research_record`, `research_record_batch`, `research_relate`, `research_revise`, `research_maintain`, `research_rekey`, `research_schema`, `research_validate` | Card writes and format | Writing becomes Lean in a corpus revision plus `workspace_publish`. `attach_verify_receipts` and `_bridge_check`'s non-circularity logic are reusable. | D at freeze |
| `research_settle` | Settlement and conclusions | A proof establishes its formal statement, and the environment computes that. Conclusions (both draws and independent review, unchanged) are recorded in the bank ledger, against the bank entry citing the declarations at their digests, with no separate conclusion store. The existing firm-rule checks (`verified_evidence()`) carry over. | X |
| `research_review` | Reviews pinned to a card revision | Reviews keyed to statement, definition-closure and gloss digests | X |
| `research_log`, `research_reuse` | Commit trailers; card reuse | Over the commission store and corpus publish history. Reuse becomes imports of existing declarations by a commission's Lean. | A |
| `commission_*`, `participant_issue`, `handoff_post`, `return_file`, `return_mark`, `commission_transcript` | Commission registry in the card repository | An independent store, with a separate service only if needed. The `commission_status` text that says A and B mathematics is "in the current cards" changes. | A (first) |
| `inspect_definition`, `inspect_experimental` | Add a `research` block from cards | Add reviews, applications and scope from the new stores | A |
| `trace_dependencies` | `used_by` annotated with card counts | Drop the card annotation | R |
| `sweep_candidates`, `sweep_mark` | Sweep ledger; open card questions; adopted build plus per-commit experimental Lean | Open questions from `Wanted`; the one current population; filters for generated declarations, binders and size (DESIGN §12) | R / A |
| `atlas_info`, `atlas_accept` | Card atlas editions per memory commit | Editions per corpus revision and build | X |
| `bank_draw`, `bank_add` (`claim_record`) | Card id | Declaration and digest, or claim id. Resolve original and current references for eligibility and exposure. Use the ledger for premise evidence on existing cases as well as new ones | A |
| `bank_seal`, `bank_answers`, `bank_unseal`, `bank_amend`, `bank_close` | Sealed examination | Unchanged; interpretive conclusions rest here | R |
| `usage.py` (`OPEN_TOOLS`, `STRUCTURAL`, `consults()`) | Counts card opens | Counts declaration and view tools | A |
| Loogle (`config/loogle.json`, deploy 46–47, `inspect.py` 1631–1760) | Mathlib only | Unchanged for Mathlib. A self-index over foundation plus corpus only if extended pattern search proves insufficient (DESIGN §12, stage 3) | R (+ new if needed) |
| `search_theorems` `pattern`, `related` | Adopted build and experimental index | The one current population, with a population parameter for a named workspace or revision (DESIGN §4) | A |
| CE-36 `consolidation/existing.py`, `migrate.py`, `index.py` | Run through `python_script`; index refreshed by hand | First-class `existing` and migration tools; `rename` and `move` with verification under the renaming; refresh by the server with currency stamps (DESIGN §§6, 12) | A |

## Research service (`CascadeServer/research/`)

| Component | Class |
|---|---|
| `cascade_research_service.py`, commission section (about lines 3328–3908: bind, open, participant, handoff, return, mark, state, transcript, preservation, `predecessor_notice`) | A: becomes the commission store, either a separate service or an independent store within the existing one (DESIGN §7, step 1) |
| The rest of the service (records, relations, reviews, settlement, rekey, exposure, between, partners, changes, discover, atlas, reuse) | D: the repository is frozen read-only and kept in recovery |
| `FORMAT.md` | D: replaced by DESIGN §§3 and 9 and the corpus contribution guide |
| `reconcile_migration.py`, `rekey_repo_refs.py` | D |
| Tests: `binding`, `commissions`, `preservation`, `structure` | A |
| Other tests | D |

## `memory.py` and subjects (`CascadeMemory/`)

| Component | Class | Note |
|---|---|---|
| `facts` / `make_facts`, `tools/Facts.lean.in`, `digests()` (meaning and grounding) | R, the basis | Generalize from per-subject to the whole corpus. Add the gloss digest, roles and `Wanted` discovery. |
| `verify`, `changes`, `impact` | R | Already declaration-based |
| `find` | A | Drop seed-card search |
| `check` | A | CE-38 checks the unified population. Extra axioms currently warn and must fail. Verify transitive dependencies and unique homes. |
| `account.md`, `add`, `amend`, `answer` | X | Convert by part (DESIGN §12). Extract useful constructions, arguments, qualifications and counterexamples. State open mathematics as `Wanted`. Preserve relevant dissent. Freeze the original text. |
| `legacy.json`, `dispose`, `seed.json`, `seed` | D | Conversion inputs only |
| `reviews.json`, `review`, `examine` | X / A | Digest-keyed review store; `examine` becomes a declaration packet |
| `revision begin/claim/settle/enact/reopen/close` | A | Retarget to corpus modules. `commitments()` / `compare_commitments` is worth keeping as "does the replacement still answer what we answered before", over declarations. |
| Views (`mathematics`, `investigation`, `evidence`, `lists`), `tools/explorer.html`, `tools/shell.html` | A | Generate from facts, glosses, reviews and the bank |
| `cards_index`, `cards_md`, `cards_json`, `write_shared` → `subjects/cards.{json,md}` | D | Consumed by the gateway's `maintained.py`, e2e and CI |
| `Corpus/`, `Inherited/`, `bridges/`, `cmd_bridge` | R | `Corpus/` merges with CE-36's `Successor/` (stage 4) |
| `tools/selftest.py`, `continuity_test.py` | A | |

## Consolidation (CE-36, `CascadeMemory/consolidation/`, `Successor/`)

| Component | Class |
|---|---|
| `Dump.lean`, `finder.py`, `families.py`, `equivalences.py` | R, the basis for population-wide identity. Merge the extraction with `memory.py facts` so there is one dump. |
| `tree.py`, `assemble.py`, `migrate.py`, `account.py`, `mapping.json`, `ledger/` | R. Extend the callable routine. Check intended deletions as well as survivors. Keep the pinned mappings, arguments and translations needed for conversion and later resolution. |
| `sources.py citations`, `include --cards`; `coverage.py` card sections | A for the transition, then D |
| `Successor/` module paths (`Research/B005/…`, `COMMISSIONS/«B3-A08»/…`) | A: renamed to mathematical module paths in stage 4 |
| CE-35 `recovery/` (merged in #460) | A as conversion tooling, then D |

## Laboratory, Atlas, lessons

| Component | Class |
|---|---|
| `cascadelab/bank/living.py`, `workflow.py` (`claim_record`) | A |
| `cascadelab/registry.py` (`"research": [card keys]` per instrument) → `CAPABILITIES.md` (diffed in CI) | A: link to declarations or case ids |
| `directory/` (`DeclTrace`, `duplicates.py`, `compare.py`, `traces.py`, `build.py`) | R |
| `gateway/atlas.py`, service `_atlas_*`, editions under `/srv/cascade-research/atlas/editions/` | X: corpus-revision editions. The `atlas` branch already has a Lean release index (`BuildIndex.lean`, `pack.py`). |
| `Atlas/app/index.html` (`#card=` permalinks), `Atlas/README.md`, lesson slide links | A: re-key to declarations. Old permalinks resolve through the frozen editions. |
| `Lessons/check.py`, `lessons/cascade_lessons_service.py`, `gateway/lessons.py`, `deploy/67-lessons.sh`, `lessons.yml` | R: already checks lessons against declarations |
| `scripts/structure_page.py`, `scripts/changes_page.py` | A |

## Hooks, scripts and CI

| Component | Class |
|---|---|
| `.claude/hooks/cascade_stop.py`: `cards_only()`, `NOTICE_CARDS`, startup lines, `research_*` regexes, preservation state | A: preserve prior coverage and detect late work across the registry move. Support both historical research-log and new revision-based coverage markers. Preservation publishes corpus work and files openings that stay in returns. Update the notices and regexes. `cascade_stop_test.py` and `stop-hook.yml` follow. |
| `.github/workflows/gateway-retrieval.yml` | D |
| `.github/workflows/memory.yml` | A: keep `check`, `verify` and facts; drop dispositions; add the regeneration comparison of reference views |
| `cascade-integration.yml` → `scripts/research-register.py` (earlier register) | D |
| `research-lean.yml`, `lean-smoke.yml`, `cascade-paranoid-check.yml`, `release-verify`, `foundation-publish`, `live-pointers`, `scripts/c_inventory.py`, `scripts/research-lean.py` | R |
| `scripts/eng-state.sh`, `session-check.sh`, `provision-session.sh` | A (minor) |
| `scripts/owner-recovery-check.sh` (REPOS includes `Cascade-Research-Memory`; REQUIRE includes `research atlas`) | A: optional since 19 Dec 2026 (no longer a gate or an obligation); the server's automated drill covers the frozen repository, the commission store and corpus editions |

## Deploy, backup, recovery

| Component | Class |
|---|---|
| `deploy/65-research.sh`, `cascade-research.service`, `.slice`, `lib.sh` (`CASCADE_MEMORY_*`), `30-identities.sh` | A: the commission-store service. The card repository is read-only. |
| `68-research-pilot.sh`, `69-research-adopt-pilot.sh` | D |
| `71-research-editions.sh`, `files/editions.txt`, gateway edition routing (`store="edition:"`, `PHASE_C_RE`) | X: CE-37 preserves C and trial routing. CE-39 verifies C on isolated corpus revisions. CE-40 switches routing before retiring editions. Phase D dispatch is deferred. |
| `sbin/cascade-backup` `snap_research`, atlas editions archive | A: back up the commission store and corpus editions; keep the frozen card bundle |
| `sbin/cascade-admin research …`, `cascade-ops reconcile`, `ops.py` | A / D |
| `RECOVERY.md` (rows 14–15; steps 55–59, 73, 87–90), `tests/backup_drill_test.sh` | A |
| `tests/e2e.sh` 268–333 (research, maintained `sh79jsfg`, editions, atlas) | X: declaration-view, open-statement, review and regeneration checks |
| Gateway tests: `maintained_test` (D); `atlas_test`, `editions_route_test`, `historical_recovery_test`, `verify_receipt_link_test`, `commission_binding_test`, `capabilities_test`, `usage_test` (A) | |

## Documents

Drafts under `staged/`, to reconcile with current live files, permissions and deployed tool parameters in CE-39: the agents, `.claude/specialists/*`, `GUIDANCE/*`, the phase skills, `CLAUDE.md`, `AGENTS.md`, `README.md`, and the destination note in `CascadeMemory/README.md`.

Still to revise when the mechanisms land:
- `CascadeServer/research/FORMAT.md` (delete);
- `CascadeServer/README.md`, `OPERATIONS.md`, `DESIGN_COMMISSIONS.md`, `NOTES_DESIGN_PRESSURE.md`, `ENGINEERING.md`;
- the MCP server instructions text for the Cascade Lab connector, which tells every client to contribute with `research_record`;
- the `memory.py` command reference.

## Mechanisms to build on

- Facts and digests: `memory.py facts`, `Facts.lean.in`, `digests()`. CE-36's `Dump.lean` and its canonical digests, `migrate.py` and `mapping.json`.
- Indexes and structural search on the server: `trace_dependencies` (proofs included), `search_theorems` (name, statement, docstring, shape, pattern), `shapes.py`, `structure.py`, `sweep.py` and `candidates.py`, `expindex.py`.
- CascadeLab `directory/` (statement trees, Lean-decided duplicate tiers).
- The `atlas` branch's Lean release index and `Lessons/check.py`.
- `lean_verify` receipts and `inspect_experimental` citations.
- The Loogle infrastructure (binary, held index build, admission hold), if the self-index over our own mathematics turns out to be needed.
- CE-36's consolidation tools: `tree.py` incremental builds, `finder.py` families, `migrate.py` with its two checks and ledger, `index.py` with its provenance and `check`, `existing.py`.

## New components

| Component | Size | Note |
|---|---|---|
| Commission store (separated from the card store; separate service optional) | Medium | Prerequisite |
| `Cascade.Wanted` | Tiny (one `structure` in a corpus meta module) | Tested on 1.0.1 (DESIGN §9) |
| Whole-corpus facts with roles, gloss digests, `Wanted` settlement, limit-to-hypothesis matching (proposals only) | Medium | Merges `memory.py facts` and CE-36's dump; the matching uses the structural finder |
| Digest-keyed review store | Small–medium | Adapts `reviews.json` and `research_review` |
| Generated views with editions and last coherent edition | Medium | Adapts `memory.py` views, the explorer and the Atlas. Read or refresh external evidence independently of Lean changes |
| Rename and relocation in `migrate.py`, with verification under the renaming and the residue check | Small–medium | Built first in CE-38; extends the engine |
| Server refresh of the structural indexes, with currency stamps | Small | Wires existing incremental tools to a trigger |
| Opening leads for the Architect and the Lexicographer | Small | Generated from the sweep, families, residuals and build status |
| Landscape view (compact and extended) and budgeted development view, with `landscape` and `development` tools | Small | Deterministic aggregation of CE-39 facts and views; sizes measured after CE-38 |
| Delivery at commission start without repetition | Small | Opening-leads mechanism, keyed to commission, participant and revision |
| One resolver for references by declaration name and digest (bank, Library, reviews, Laboratory receipts), through the survivor mapping | Small | Built once for `claim_record`, shared by display, provenance and draw exclusions. Recover the original use, with uncertainty explicit |
| Access-controlled bank query for a declaration's applications | Small | Reuses the bank's exposure, reservation, sealing and holdout logic; the corpus holds no case references |
| Loogle self-index | Medium, if needed | Only if extended pattern search proves insufficient; uses existing Loogle infrastructure |
| Ranked word search over names, glosses, docstrings and statement constants (no model-written readings or embeddings), and an explicitly invoked historical search over returns (labelled history; sealed material excluded; a successor's own predecessors' lead openings excluded for that successor and for specialists acting for it, kept for Will, the companion, recovery and preservation) | Small–medium | |
| Conversion tooling (dispositions, grouping, fidelity workers) | Medium | Temporary; reuses CE-35's recovery map and CE-36's mapping |

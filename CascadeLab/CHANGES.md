# CascadeLab changes

## 1.19.0 — `cascadelab existing`: what already exists, listed in the capability index (2026-12-17; CE-36)

The repository has a read-only instrument that answers whether a definition or statement already exists under
another name, in adopted or research Lean, and where its family of equivalents stands:
`CascadeMemory/consolidation/existing.py`, reading the index committed at `CascadeMemory/consolidation/index/`. It
was not in the capability index, which is where instruments are looked for.

- **`cascadelab existing …`** (`cascadelab/existing.py`) passes its words to that script in the same checkout and
  returns the script's output and exit status unchanged: `name DECLARATION [--callers]`, `file PATH.lean...`,
  `family ID`, `residuals`, `coverage`. The Lab implements no lookup and holds no copy of the index, so the answer
  is the one `python_script` gives. The subcommand is taken before the Lab's own argument parser, so a leading
  option such as `--index` reaches the script.
- **Capability `existing`** (purpose `search`) with a checked example, its limits (the index is a stored snapshot
  that names its revision, build and date; a lead is something to read; nothing is changed) and its relation to
  `dir duplicates`.
- **Refusals.** A checkout without the index gets the script's refusal (standard error, exit 1), never
  `"matched": "none"`. A Lab with no such script beside it answers `"error": "unavailable"` and exits 2.
- **Tests** (`ExistingMathematics`): identity with the script on every subcommand, from another working directory
  and after a Lab option; an unknown name; a stand-in checkout without the index; a Lab without the script.
- **Index field `repository`** (optional): files outside the Lab that an instrument runs. In a Lab copy that
  lacks one of them beside it (a standalone Lab) the instrument's example is skipped as inapplicable.
- Not covered by the Lab's receipts: the script and the index. A receipt for `existing` says the pass-through
  works on the index of that checkout; the script's tests are `CascadeMemory/consolidation/tests/existing_test.py`.
- No existing instrument, format or exit code changed. The version changes the shared entry code, so each
  instrument's tested digest changes: `cascadelab freshness` reports `current` only from a receipt made on 1.19.0.

## 1.18.0 — The Toy Box and implementation trials (2026-12-15; CE-24, engineering issue #418)

Two tracks told apart by purpose (guide: `docs/TOYBOX_AND_TRIALS.md`; entrance in START_HERE §2):

- **`cascadelab toy`** (`cascadelab/toybox.py`). `toy determine` enumerates the situations over a small declared set
  of rows that are consistent with some evidence, and reports per target a determination or exact alternatives
  (each with a witness situation); with `find`, a witness accepted by a caller-supplied check, a certified
  obstruction, or `stopped` when a budget runs out. `toy witness` isolates the first disagreement of a saved
  `sql run` comparison with the raw rows on both sides. `toy keep` retains a run that supports a claim (inputs and
  the inputs a saved result names, verbatim, under a behaviour digest; refuses protected case-bank material);
  interpretations are kept apart and `toy reinterpret` adds another reader's.
- **`cascadelab trial`** (`cascadelab/trial.py`, `trial_driver.py`). A trial directory (`trials/<capability>/` or a
  workspace's `Research/Trials/<capability>/`) names demands (lawful inputs, reads, operations, continuations,
  success by equality, a caller check or kind; optional preconditions), an independent reference, versioned
  alternatives (Python or SQL), workloads (Lab fixtures by reference), regressions and grounds. Each run is recorded
  with the digests of everything it depended on; `trial status` reports a verdict only while they match, so a changed
  demand can never inherit a pass. `branch`, `retire`, `replay`, `witness` (minimal failing input and the disputed
  promise), `regress`, `grounds` (Lean evidence specific to an alternative, checked and recorded against the build;
  a change lists the affected versions for review), `find`, `new`.
- **`cascadelab/outcomes.py`**: the outcome kinds (determination, witness, alternatives, exclusion, bound,
  certified obstruction, stopped, error) and the judgement shared by both tracks. A stopped search is inconclusive,
  never an obstruction.
- Worked trials: `trials/counts-under-deletion` (SQL and function realizations; a counts-only shortcut that fails on
  the crossed family, its minimal witness as a regression, its narrowing with a Lean ground) and
  `trials/relation-from-counts` (distinct acceptable witnesses; a certified obstruction; an interrupted search).
- Trial `runs/` and `witnesses/` are evidence, outside MANIFEST.sha256 (like receipts).
- No existing instrument, format or exit code changed.

## Unreleased — structural trees from DeclTrace, opt-in (2026-12-15; Owner, structural indexing of Cascade)

- `DeclTrace.body.lean` writes two more fields per declaration **only when `CASCADELAB_STREE=1`** (set by the
  server's reference index, deploy step 55, and its experimental cache): `stree`, the elaborated type as a
  CASCADE-STREE-1 tree (instance arguments erased, universe levels dropped, at most 4000 nodes), and `unused`, a
  theorem's leading binders that its proof never uses and its statement does not otherwise mention (structure
  projections excepted). Without the variable the output is byte-for-byte as before, so `dir build` and every Lab
  instrument are unchanged. The trees feed the gateway's structural search (`search_theorems` match="pattern" and
  "related") and the deterministic sweep (CascadeServer/gateway/cascade_gateway/structure.py, sweep.py).

## 1.17.0 — A draw marks its families, it does not spend them (2026-12-09; Owner, after CE-11)

Owner rules, 9 December 2026: a case that has been used is marked with who used it, never disabled. Before 1.17.0
every family drawn in a Lab draw was excluded from every later evaluation draw by anyone, permanently; by CE-11's
close that was 254 of 1,346 families, and the small fields would have run out first.

- **Draw exclusion is scoped** (`workflow.draw_excluded_for`). A family drawn in a Lab draw is excluded from a later
  draw only where the later draw could not be independent of it:
  - the earlier draw is still open (held for everyone, as the sampler's reservation already did);
  - the two draws are in one line of work: either commission is the other's or one it continues (the research
    memory's `chain`, the same line within which reviews do not count as independent for a conclusion);
  - both name the same `claim_record`.
  Otherwise the family is drawable again. The earlier use stays in the ledger and in `bank_exposure`, and the new
  draw's provenance lists it (`earlier_drawn_families_drawable`, and a sentence in `usage_review.basis`).
  Families excluded by the scoped rule are listed in the select event (`draw_excluded_families`).
- **Where the line comes from.** The research memory's commission check returns `line` (the commission and every
  commission it continues); the gateway passes it to the bank as `commission_line`; the preregistration records
  it with the claim record, so each draw's scope is fixed when it is registered. A draw without a line (CLI, older
  callers) is its commission alone. The line is left out of the request fingerprint, so a retry of a request
  accepted before 1.17.0 still matches.
- **Fails closed.** The gateway refuses a commissioned draw when the research memory returns no line, rather than
  scoping it to the commission alone; the bank service refuses `commission_line` when its CascadeLab predates
  1.17.0; an earlier draw whose stored preregistration cannot be read is excluded from every draw
  (`claim_record_unknown`) rather than released. Provenance lists only families actually drawn earlier, not
  their split descendants. Reviewed independently before merge.
- **Earlier draws** are read under the new rule: their commission comes from their preregistration, and a claim
  record stored only in the preregistration file is read from it (`fill_draw_claims`). Past rules are unchanged:
  each records the exclusions it was drawn under.
- **Unchanged:** imports, reconciliations, recoveries and migrations keep their global exclusions (their context
  is unknown); collection batches not drawn by this Lab stay excluded everywhere; reference openings and searches
  stay scoped to their reader and commission; authored-origin exclusions; split families inherit a draw's scoped
  exclusion as they inherit everything else. `bank_status` adds `drawn_families`.

## 1.16.0 — Settings and a setting filter for draws; casebook draws pool small fields; family splits carry exposure (2026-12-09; Owner, CE-11)

- **Setting** (`living.setting_of`, `SETTINGS`; Owner: "a `setting` label with a draw filter"). A case is
  `residential` when every domain it carries is a house trade and `other` when it carries any other field; a case
  may state its own `setting` (`residential` or `other`), which then decides (a house trade outside a house, say).
  No stored case changes: the setting follows from the labels the bank already holds, so normalizing domains (CE-11)
  normalized settings too. A family is in a setting when any of its current cases is.
  `bank_draw(setting=…)` draws only families in that setting, from the whole bank or within a casebook; the rule
  records the population (`setting`, and `casebook` with its definition digest when one is named, and the families),
  so the draw reproduces from its rule. The casebook sampler accepts a setting population (re-pinned:
  `BANK_CASEBOOK_SAMPLER_SHA256`); earlier casebook rules validate unchanged. `bank_catalogue` shows each
  casebook's and the whole bank's families per setting.
- **Casebook draws pool small fields** (Owner, 9 Dec 2026). The 1.15.0 rule now applies to every draw: within a
  casebook, domains with fewer than 20 eligible families share one `other fields` slot. In a small casebook pooling
  usually leaves too few values, and the rule records `not_applied` and draws unpooled, as before. Rules recorded
  before 1.16.0 are untouched.
- **Splits keep their exposure** (issue #327). `bank_add` with `"split_of": "<case ID>"` moves a current research
  case into a family of its own: the reviewed text is added as a new case in a new family, the `add_case` event
  records `split_of` (the old case and its family), and the old case is retired with its correction chain.
  From then on the new family carries every exposure of the family it left: global exclusions (evaluation draws,
  reconciled history), each reference opening's scoped exclusion (for its reader and commission), reserved
  families and authored origins (marked `inherited_from_family`), transitively through later splits
  (`workflow.split_descendants`). Inheritance is conservative and permanent: exposure the old family gains after
  the split reaches the new one too, since the two shared variants until the split; the new family's own exposure
  does not flow back. `bank_exposure` lists `carries_exposure_of_families` for a split family's cases. A retry
  with the same request id completes what is missing (ledger record, retirement) and never splits twice; a
  recovered, interrupted add gets a `split_family` event. `split_of` is reserved: it is never stored on a case.
  A family split from one in an unclosed draw is held off the shelf (`bank_find`, surveys) with it.

## 1.15.0 — Small fields pooled in whole-bank draws; casebook revisions guarded; casebooks retirable; one domain vocabulary (2026-12-09; Owner, CE-11 brief)

- **Pooling small fields** (`workflow.rule_template(pool_below=…)`, `living.POOL_BELOW = 20`). A draw that names no
  casebook gave every domain value with ≥2 eligible families one slot, so a field of 5 families had the same
  chance of a slot as structure with 380; B007's 12-family draw (b007-banker1-exam-001) took 4 of the 23 new
  non-residential families, permanently spending them for evaluation. Now domain values with fewer than 20 eligible
  families share one `other fields` slot whose `where` lists them all; that slot competes for a place like any
  other value (by the same seed hash). The rule records `pooling` (threshold, pooled values, pooled family count)
  and `lab_strategy` says so, so every draw stays reproducible from its rule; draws before 1.14.0 are untouched
  (their rules were recorded). Casebook draws do not pool (the ruling is about undirected draws). If pooling would
  leave fewer values than the families asked for, the unpooled spread is used and the rule says `not_applied`.
  *The threshold.* With V values and k slots, each value loses k/V families per draw, whatever its size. At the
  bank's state on 9 Dec (17 values of ≥22 families, from water-quality 22 to structure 380, and 15 fields of 1-8
  families, ~33 families together), a 12-family draw took each small field with probability ~1/2, spending ~3.5
  non-residential families per draw against a proportional share of ~0.3. With the threshold at 20: every house
  trade and water-quality keep their own slot exactly as before; the small fields pool into one slot that a
  12-family draw includes with probability 12/18 (and a 5-family draw 5/18), spending ~0.7 families per 12-family
  draw: about twice proportional rather than ten times, and present in most large undirected draws. A field
  graduates to its own slot once it has 20 eligible families, the size at which one slot per draw still leaves it
  ~30 large draws of life; so undirected draws grow more diverse as the material grows. Eligibility is counted
  per draw (after the requester's exclusions), so a field depleted below 20 rejoins the pool.
- **A casebook revision names the revision it replaces** (issue #307). `catalogue()` shows each casebook's
  `revision` (12 hex digits of the SHA-256 of its title, description, sketches, coverage and retirement; members
  excluded). `define` on an existing casebook needs `expected_revision`; none, or a stale one, is refused with the
  current revision and its last writer, and nothing changes. Creating needs none. (In CE-06 banker-4's and
  banker-12's defines of layers-and-interfaces silently overwrote each other.)
- **Retiring a casebook** (issue #308). `retire(casebook, reason, merged_into=None, expected_revision)` withdraws a
  merged or mistaken casebook: it leaves the catalogue's list for a short `retired` list (who, when, why,
  successor), and drawing, reading, surveying, assigning, unassigning, revising and placing (`bank_add casebooks`)
  are refused with the reason and successor. Its ID is not reused. Its definition and members stay in the ledger's
  snapshots, so earlier draws from it remain reconstructible. `merged_into` must be a live casebook.
- **One domain vocabulary** (Owner: normalize labels). `living.DOMAINS`: the 17 house-trade values plus metrology,
  laboratory, experimental-physics, surveying, archives, health, law-and-regulation, field-science and
  social-research. The authoring brief lists them; `add` still accepts any value but returns
  `domains_outside_vocabulary` with a note, since draws spread by domain. The existing ad hoc labels are corrected
  in the bank (CE-11), not aliased here.

## 1.14.1 — The original population's documentation, readable through the bank (2026-12-09)

- `casebooks.documents(wd)` lists every member the frozen companion extracted into `WD/original/` other than the
  population itself (`cases/collection.json`, read through `find`), with size, SHA-256 and whether it is text;
  `casebooks.document(wd, path, start_line)` returns one member's text in pages of whole lines (40,000 characters).
  Both report the source identity (archive name, the ledger's archive digest and CascadeLab's pin) and say plainly
  that the material is historical: how the Gen 9 population was written and frozen, not current guidance.
  `catalogue()` lists the member paths under `population_documents`. Symlinks and anything outside `original/` are
  ignored; reading records nothing.
- **Fix: a case could be opened only once.** `open_case` stores exactly what it showed under a content-named, read-only
  file (`opened/case-<id>-<sha12>.json`). A second opening of an unchanged case rewrote that file, which the service
  account cannot do, so every repeat opening (by anyone, in any commission) failed with `500 internal error:
  PermissionError`. Found live in CE-06 on `CP11-PB-001` and `CP11-PB-001-c1`. The stored copy is now kept when it
  already exists (and its bytes are checked to match), as surveys and casebook snapshots already did. The tests run
  as root, which ignores the file mode; the new test checks that the stored file is not rewritten.

## 1.14.0 — SQL experiments (2026-12-09; CE-12, Owner-approved scope with corrections)

- **`cascadelab sql`** (`cascadelab/sql/`): experiments (`CASCADELAB-SQL-1`) that build several database realizations of
  a finite situation in SQLite, change them by steps, observe them at checkpoints and compare them. Raw results are
  kept as returned, each cell with its storage class. Comparisons choose structure (sequence · bag · set) and cell
  equality (typed · sql-distinct) separately and report every combination with witnesses; a sequence comparison needs
  a declared ORDER BY basis, checked on the returned rows, with ties compared as bags.
- **Information access is part of the experiment.** A step declares what each realization receives: its own database
  (`retained`), the payload, the source situation (attached read-only, reads logged by table), or facts the runner
  supplies from the source (recorded as such). The runner enforces this for SQL (attachments, bound parameters, an
  authorizer refusing ATTACH, DETACH, PRAGMA and transaction control). Custom Python encodings, updaters, decoders and
  references receive only their permitted inputs and are identified by digest; they are not confined, and results
  say so. Dependence on an available source is not tested.
- **Transactions.** Each step runs per realization in one transaction; a failing statement rolls the step back and is
  recorded as an outcome. rowcount is sqlite3_changes() per statement.
- **Interpretations** decode an observation (declarative or custom; the decoder receives the rows only) and compare it
  with a reference: a relational-algebra term over the situation (set or bag) or custom code. Assumptions are checked
  on the situation; a failed assumption gives `assumption_failed`, with the raw comparison kept.
- **`sql explore`**: every situation over a declared domain and every step word up to a length, each run from the
  initial state, with per-target initial-agreement selection; reports the shortest separating word and the first
  situation in a stated order. Exhaustive claims only for controlled experiments; a ceiling refuses oversize runs.
- **`sql replay`** checks the digests of the experiment, custom code and prebuilt databases and reruns from the
  initial state; **`sql diff`** compares two results part by part.
- Exit: 0 expectations met · 1 one failed · 2 execution failed or an expected comparison unperformed · 3 exploration
  refused · 4 invalid experiment. `not_compared` without an expectation never affects the exit.
- Promotion completes on `main` (PROCEDURE.md §3a): new workspaces start from `main` since 9 December 2026, and `research/book-iii` is frozen history.
- Worked examples (`examples/sql/`): a family stored whole or as its two halves under insertion and deletion (projection
  maintenance versus pair reconstruction; requested deletion versus a supplied actual-deletion fact; the
  diagonal/crossed contrast); a left join read under the inside identification; structure and cell equality.
  Full-answer fixtures and adverse controls in `SQLExperiments`.

## 1.13.0 — Casebooks; reading distinguished from examination; authoring records its origin (2026-12-08; Owner, "Cascade — Casebooks: response to engineering assessment")

- **Casebooks** (`cascadelab/bank/casebooks.py`). Collections gathered by intellectual concern over the one population,
  family identity and exposure ledger. A casebook has a title, a description of the situations it holds and why they
  repay thought, optional curators' sketches, and member families, each with an optional note on why it belongs. A
  family may belong to several. Every change appends a `casebook` ledger event naming an immutable definition snapshot
  (`casebooks/def-<sha12>.json`); snapshots travel in `bank export` and are checked on `restore`. `catalogue()` is
  metadata only (no case text, no family names, nothing about held families) and records nothing.
- **Casebook draws** (`cascadelab/bank/casebook_sampler.py`). The original Gen 9 sampler plus one feature: a rule may
  carry `population` = {casebook, definition_sha256, families}. Selection then considers only those families;
  everything else is the original's, and its 34 tests pass unchanged against it. Batches record new algorithm ids
  (`sha256-family-matching-v5-casebook-population` / `-claim-specific`); the rule carries the exact family list. The
  digest is pinned (`BANK_CASEBOOK_SAMPLER_SHA256`). Draws that name no casebook still run the original sampler
  unchanged; the original's `validate` accepts the new batches. `living.draw(casebook=…)` stratifies by domains
  within the casebook where the population allows.
- **Reading is not examination** (`shelf.find`). With a casebook and no topic it returns a random selection, one
  current case per family, seeded by the request (a retry shows the same cases); with a topic it searches within the
  casebook and matches curators' notes as well as case text; `read=True` returns the text. Results show casebook
  memberships and notes. Exposure is unchanged: a reading excludes the family only from evaluation draws by that
  participant under that commission. Topic-search ties are ordered by a hash of the asker and topic, so different
  investigators don't all see the same first cases.
- **Random reading from the whole bank** as well as a casebook (no topic, no casebook). The request id seeds it, so a
  retry shows the same cases. `variants=True` shows every current variant of each family; results always say how many
  variants a family has, since one variant need not show what the family offers.
- **Surveys** (`cascadelab/bank/surveys.py`): systematic reading while the bank changes. `start` fixes the scope's
  families (the whole bank or a casebook) in a hash order, as an immutable snapshot named in a `survey` ledger event;
  positions never move. A survey reading shows the families at fixed positions with all their variants; a family held
  in an open draw or reserved is deferred (only its position is reported) and returns through `remaining` once
  released. `extend` appends families added since, at the end, so assignments already made don't shift. Coverage is
  computed from the ledger. (Replaces an earlier draft of this release that paged a recomputed population by offset,
  which could skip or repeat families when cases were added or held mid-survey; review of PR #292.)
- **Repairs from the review of PR #292.** Casebook placement is validated completely before a case is saved
  (`casebooks.check_placement`), and `living.add(request_id=…)` finds a case an interrupted earlier attempt created
  (from its `add_case` event, or from the recovery of an interrupted one) and only completes what is missing, so a
  request never creates two cases; the service forgets a request that was refused before the ledger moved, so it can
  be corrected and retried under the same id. `rule_template` applies the claim-origin exclusions `select` applies,
  so stratification never builds a slot on families the selection will refuse (before, on a fresh synthetic bank, 7
  of 10 first draws naming an authored claim record failed and left a refused selection in the ledger).
- **From an independent review of the branch:** a retry now looks for an earlier attempt only after crash recovery
  has run, so a crash between a case's creation and its `add_case` event can't lead a retry to create a second case;
  such a recovered case gets an `authored_origin` event carrying its origin. Survey orders travel in `bank export`
  with casebook definitions and are checked on `restore`.
- **Coverage accounts and source conventions (from the CasePop population).** A casebook may carry `coverage`: what
  was sought, found, left thin or not searched, after the CasePop coverage tally. The authoring brief asks for the
  population's conventions: `source_channel` (documentation, literature, investigation, forum, model-variant for a
  constructed case) and a `source_ref` saying exactly what was read and what was not; it asks authors to keep
  measured or reported values, tabulated or standard values and stipulated ones apart, and to keep interpretations
  and disagreements that belong to the record, attributed.
- **Authoring records its origin** (`living.add`). The authoring commission is the real one (it was always
  `case-authoring`), so a case's author is kept from drawing it as evaluation in that commission; `developed_for` and
  `claim_record` are kept in the ledger (never in the case). `select` excludes families authored for the draw's
  `claim_record` (`workflow.authored_for`); every draw lists `authored_in_bank` origins for judgment. `casebooks`
  places a new case at once.
- The authoring brief welcomes any field of inquiry and asks authors to keep the situation and its questions, not
  conclusions, so a case can still teach something unanticipated.

## 1.12.0 — DeclTrace records private declarations and looks through matchers (2026-12-07; issue #245)

- **Private declarations are recorded.** `DeclTrace.body.lean` (behind `dir uses`, `dir used-by`, `dir find` and the
  server's reference index) now records private declarations under their own constant names
  (`_private.<Module>.0.<name>`), with `"private": true` and `user_name`. References to them use the same names
  (previously `private:<user name>`, which matched no declaration). In 1.0.1 that adds about 1,500 private
  constants. A `used-by` question no longer stops at a private lemma. The index's `aux` flag is computed on the
  user name, so a private declaration is not hidden as generated.
- **Generated auxiliaries are looked through by one rule.** That rule is the one the served reference index and
  `trace_dependencies` use: any component after the first that starts with `_`, is `match_<n>`, `proof_<n>` or
  `eq_<n>`, or is a number. Before, only names with a `_` component were expanded, so `T.match_n`, `T.eq_n` and
  `T.proof_n` appeared as references themselves (e.g. `choice_count_interval.match_1_1`). The docstring now says
  what the code does.
- **The interim guidance is withdrawn.** The lines in the formalizer and Phase B guidance that sent investigators
  to `trace_dependencies` until this release are removed. The server's private-declaration supplement in
  `deploy/ref_index.py` is removed in the same change; DeclTrace now covers it.

## 1.11.0 — `dir compare`: candidate comparison, Mode A (2026-12-06; deductive-analysis decision sheet B4, issue #236)

- **New instrument `dir compare ORIGINAL --file CANDIDATE.lean --candidate NAME [--equiv THM]`** (B4, Mode A). It
  compares a declaration of the selected foundation with a proposed replacement. The candidate is compiled alongside
  the original; nothing is substituted. One report, with each part labelled by how it is known:
  - **Established mechanically:**
    - the candidate file's elaboration and admission (errors, `sorry`, axioms outside the standard three);
    - the relationship, in four classes never merged: `identical` (alpha-equal, also modulo each declaration's own
      names and auxiliaries, by `dir duplicates`' tier-1 test), `defeq`, `proved` (a theorem named with `--equiv`
      whose type is `orig ↔ cand` or `orig = cand`, either order), and `unestablished`. Statements are compared for a
      theorem, the constants for a definition or opaque;
    - the axiom delta (`collectAxioms`);
    - the direct-reference delta, looking through generated auxiliaries.
  - **Located (B2):** each added library reference is placed by `dir position` from the original's module, at the
    original. A reference declared later in that module is flagged `later-in-module`.
  - **Predicted, never verified:**
    - route independence, by Cascade's own `Audit.reach`, `Audit.agreementTheorems` and `Audit.genericTheorems`:
      which watched theorem would reach which other agreement theorem;
    - downstream: every library declaration using the original, transitively and with its distance, and for each
      added axiom whether it already has the axiom or would newly gain it. Whether an axiom would be lost cannot be
      predicted.
  - **For a `def` or `opaque`:** "interchangeable" is never concluded in Mode A. The obligations are listed with what
    Mode A found: body definitional equality; `#eval` agreement (not checked); `implemented_by`, `extern`, `unsafe`,
    `partial` and `@[csimp]`, by Cascade's own audit rules; and cost lemmas (by name).
  - `isDefEq` returning false is reported with its incompleteness: equal recursive definitions with different
    auxiliaries need a proved equality.
  - Several comparisons against one file share one Lean run (`compare_many`).
- **Examples** (`examples/compare/Candidates.lean`):
  - `has_join` by its `Poss` copy (identical; a new, importable reference);
  - `lawsBelow` as `callsBelow`, with a funext proof (`proved`; obligations listed);
  - `intervalCounts_exact` through `familyCounts_exact`: an adverse control. Route independence would break, and the
    added references sit later in the original's module;
  - the same dependency hidden behind a helper declared in the candidate file: an adverse control. The comparison
    looks through the file's own declarations;
  - `lawsBelow` with a claimed equality that rests on `sorry`: an adverse control, which comes out `unestablished`;
  - `has_join` through `Classical.em`: the axiom delta. Every listed downstream declaration already has those
    axioms.
- **Tests** (`DirCompare`):
  - without Lean: the import split and the failure report;
  - with Lean, bound to 1.0.1: a full answer for the six examples and a missing original, in one Lean run (≈15 s).

  The targeted run on the server's 1.0.1 build takes ≈31 s. The other ≈15 s is the registry example, a second
  Lean run that `LabSource` makes for every instrument. Each run imports the whole library, which the downstream
  prediction needs; the routine fixture itself is within the 30 s budget.
- **Archivist promotion review (PROCEDURE §3a): promoted**, with these changes made before merge:
  - **`--equiv`.** The named theorem's axioms are collected. If it rests on `sorryAx` the class is `unestablished`,
    and the note says so; otherwise the note gives its axioms. The Markdown shows `sorry` both anywhere in the
    file and in the candidate.
  - **The candidate file's own declarations.** The reference delta looks through them, and they are listed
    (`candidate_local_declarations`). `Audit.reach` already follows them, because Cascade's `ownModule?` counts
    the current file as `Audit`.
  - **Incomplete information.** It is reported under `incomplete` in each case:
    - `Audit.reach` unfinished on a watched theorem;
    - reference traversals that ran out of fuel in the downstream scan (`scan_unfinished`);
    - the candidate's reference traversal or `Audit.reach` traversal running out.
  - **Downstream wording.** It reads "k of the N listed", and the users beyond `--downstream-limit` are counted as
    not checked. The cost-lemma search is stated to cover listed users only.
  - **Unlocated references.** Added references outside the foundation's index (Mathlib, core, the candidate file)
    are listed as not located.
  - **`limits` and `cites`.** `limits` now states that the comparison run imports every library module and pastes
    in the candidate's body. `cites` adds Cascade's import-rule scripts and `modules.toml`.
  - **Faster scan.** The downstream scan reads only library modules' constants.

## 1.10.0 — `dir position` and `dir duplicates` (2026-12-06; deductive-analysis decision sheet B2 and B3, issue #236)

- **New instrument `dir position NAME --from MODULE [--at DECL]`** (B2). It reports where a declaration of the
  selected foundation stands relative to the place it would be used:
  - statuses: `available`, `importable`, `downstream` and `circular`, `boundary`, `private`, `later-in-module`;
  - the facts behind each status;
  - what an added import would do: which of Cascade's import rules it would newly break, and which modules would
    move between Book I, Book II and combined.

  The rules are not re-implemented: the foundation's own `scripts/check_imports.py` and `scripts/book_partition.py`
  run on the compiled import graph with the extra edge, against a cached baseline. Nothing is suppressed, and every
  status is reported as an implication to weigh, not a prohibition. `dir find TERM --from MODULE` adds the same
  annotation to each hit.
- **New instrument `dir duplicates`** (B3). Same-kind declarations whose compiled types hash alike, plus any pairs
  named with `--pair`, are each decided in Lean (`Duplicates.body.lean`), never by hash:
  - **tier 1 exact:** alpha-equal after the declarations' own names and own auxiliaries are renamed (statements,
    with `same_proof`; definitions: signature and body);
  - **tier 2 verified:** `isDefEq` within a heartbeat budget;
  - **tier 3 heuristic:** only under a renaming named with `--rename`.

  Tiers are never merged, and the Audit controls are reported apart. Every named pair is reported with its verdict,
  `different` included. Groups larger than `--max-group` are listed, not paired. `--named-only` skips the candidate
  search, and `--markdown` prints the report. Exit 2 when a named declaration is missing. A Prop-valued `opaque` is
  compared by statement, as a theorem is.
- **Tests** (`DirPositionDuplicates`, 7 tests, 24 s on the server):
  - without Lean:
    - statuses on a made-up import graph, with the rule scripts replaced, including a failing script reported as
      unchecked;
    - tiers, groups, large-group listing and Markdown on made-up reports;
  - with Lean, bound to 1.0.1:
    - a full answer for position: Run C's law-supply question (`Organization.Atoms.admissible_iff` from
      `Inquiry.Revision`: importable, no rule broken, no book move); the adverse control (`witnessSpecBy_join` from
      `Cascade.Standin.Presence`: downstream, circular, R6 named); and two declaration-order cases;
    - a full answer for duplicates on seven named pairs: exact with identical proofs; an exact definition; a defeq
      pair; the fsem/fsemA pair under its renaming (different); a related-but-different adverse pair; the Audit
      control (exact statements, different proofs); and a missing name;
    - tier 3's positive path: `InputA.candOf_addCandidate_sup` and `Inquiry.candOf_addCandidate_sup` are `renamed`
      under the three renamings that identify `InputA` with `Input`, and `different` with one renaming short;
  - with Lean: an exhausted budget gives `undecided`, not a crash, and `--budget 0` is refused (Lean reads 0 as no
    limit).
- **Archivist promotion review (PROCEDURE §3a): promoted**, with these changes made before merge:
  - **Exhausted budget.** `defeq` uses `tryCatchRuntimeEx`: `try` re-throws runtime exceptions, so an exhausted
    budget had aborted the whole run. The old form was confirmed to crash in the 1.0.1 build.
  - **Failed rule scripts.** A rule script that fails, or classifies no module, makes the question `checked: false`
    ("unchecked, not passed") for the baseline and the modified graph alike. Before, it could read as a pass or put
    the crash under `rules_broken`.
  - **Violation counts.** `check_imports.py` lists at most 200 violations, so position reports `violations_total`
    before and after, and `truncated`.
  - **Book tags.** `target_book` and `from_book` are renamed `*_book_tag`: they are `modules.toml` tags, not the
    computed partition that `book_moves` compares.
  - **Renaming wording.** The tier-1 wording now says that every constant under each declaration's name is
    renamed, its auxiliaries and namespace members alike, and that each is checked recursively.
  - **New count.** Unnamed statement candidates that differ are counted (`same_type_hash_only_statements`).
  - **Research link.** `dir-duplicates` now cites `2026-12-06-lawsbelow-equals-callsbelow`, in place of the Owner's
    design-intent note.
  - **Tier 3 test.** The positive-path test above was added.
- **Evidence beyond the fixture:** the whole 1.0.1 library in 61 s, giving:
  - 6,639 candidate pairs from 573 groups;
  - 16 exact statement groups, 38 exact definition groups and 15 verified groups;
  - 0 undecided;
  - four groups over 40 listed and not paired.

  The report went to the Owner for triage. Engineering triages nothing.

## 1.9.0 — `relational-fuzz`: the CL-01 critic's fuzzer, promoted (2026-12-06; issue #216, CE-02 Ruling 3.2)

- **New instrument `relational-fuzz SEED0 COUNT [--plant SEED] [--no-lean]`.** It draws seeded relational specs
  and asks every one through N's `Cascade.askWith` in a single Lean file. Each reply is compared with
  `relational-enum`: N's `invalid` refusal against `well_typed`, and its outcome and possible-set against the
  enumeration's. The output reports counts by outcome and route, digests of the specs and of the enumeration, every
  disagreement, and result-level warrant. `relational` had `tests: []`; it now shares the `RelationalFuzz` tests.
- **Generator** (`finite/relational_gen.py`): the critic's draws unchanged, except that open tuples are
  de-duplicated. Over seeds 0–4999 this leaves 3,644 specs byte-identical to the critic's; the other 1,356 differ
  only in duplicate open tuples, which `validate_spec` refused and which crashed the critic's batches.
- **Lean batching** (`lean.relational.lean_batch_source`): the prelude is written once, and each reply is printed
  as `LAB {"i", "reply"}`. This replaces the script's string surgery on the prelude and the marker. `lean_source`
  is unchanged (byte-identical on 212 specs).
- **Tests** (`RelationalFuzz`):
  - full answer on seeds 0–39 (`tests/fixtures/relational_fuzz/seeds_0_40.expected.json`; N on the server's
    1.0.1 build: 17 agree by route, 23 `invalid` on ill-typed specs, none bad);
  - two planted adverse controls, one on a typed seed and one on an ill-typed seed, each reported;
  - every kind of disagreement detected without Lean;
  - the generator never repeating an open tuple over 3,000 seeds.
- **Archivist promotion review (PROCEDURE §3a): promoted**, with these changes made before merge:
  - `status` is `incomplete`, not `agree`, when N's replies are missing (exit 2);
  - the refusal wording is corrected: a non-`invalid` refusal on an ill-typed spec is a disagreement;
  - `cites` now includes N's validation check `Cascade.Answer.validateRelational` (`Answer/Relational.lean`) and
    `RelationalFamily.denote`;
  - `research` now points to the archivist's two records of 6 December. They note that the generator never reaches
    the implication route or an outright decline.
- `contract-review` / `freshness`: an instrument missing from the latest review because it was added after the
  move now says so, instead of claiming it "cites no Cascade module".
- **Evidence beyond the fixture:** seeds 0–1999 on the same build gave 799 agreements (375 listed, 290
  extremal, 134 enumerated), 1,201 `invalid` refusals on ill-typed specs and no disagreement, in 89 s.

## 1.8.1 — the protected-bank test starts from the REAL ledger (2026-12-06; Owner ruling on issue #215, option B)

- `CL03Ledger.test_real_bank_initial_state_unresolved_and_exploratory` no longer rebuilds the initial state from
  `KNOWN_PRIOR_DRAW_METADATA.json`, which no protected venue holds. It reads the REAL ledger the venue holds
  (`$CASCADE_BANK_LEDGER`, or the newest `CascadeBank_Ledger_REAL_*.json` in `$CASCADE_HOME/protected/` or
  `INPUTS/`; `workflow.real_ledger_candidates`). The ledger must verify against the companion
  (`validate_snapshot`). Before any draw, it must hold the history import (23 offered, 23 noted, exit 0), with 80
  families excluded and the default unresolved items at that point; a restored copy's export must carry no
  narratives and validate as real. A held companion without a REAL ledger is a failure.
- `cascade-admin lab-protected-receipt` passes the bank's REAL ledger from `/srv/cascade-bank/inputs/`. Before
  merging, the test was run on the server as `cascade-bank` against the companion and the 3 December REAL ledger,
  and it passed.
- `bank-portable`/`bank-roles` `trust`: the sentence now says where the test runs, and that the test is unverified
  for any source without a passing receipt from there.

## 1.8.0 — the Owner's CE-02 follow-up rulings (2026-12-06; commission CE-02)

- **Ruling 1: the protected-bank test.** `CL03Ledger.test_real_bank_initial_state_unresolved_and_exploratory`
  may be recorded as Skip only on a copy that doesn't hold the bank companion. Its grounds are not inapplicability
  (the question applies everywhere) but that this venue doesn't hold the protected input, so it skips with its own
  prefix, `PROTECTED INPUT ABSENT:`, which receipts honour only for the tests in `receipts.PROTECTED_TESTS`. "Holds
  the companion" now means wherever the bank code looks (`$CASCADE_BANK_ARCHIVE`, `$CASCADE_HOME/protected/`, the
  Lab's `INPUTS/`), not `INPUTS/` alone. Where the companion is held the test runs, and missing prior-draw metadata
  (now also found through `$CASCADE_BANK_METADATA` and `protected/`) or a digest mismatch is a failure.
  `freshness` reports `bank-portable` and `bank-roles` as `current` only when a receipt for their exact source shows
  that test **passing**, and their `trust` sentences say the test is unverified until then. Receipts record
  `environment.protected_inputs.bank_companion_present`. A targeted receipt of python-only instruments no longer
  needs `--lean`, so the venue that holds the companion (the research server's bank: `cascade-admin
  lab-protected-receipt`) can make one. Tests: `Receipts.test_protected_bank_test_needs_a_pass_where_the_companion_lives`,
  `Receipts.test_skip_grounds_and_combination`, `Receipts.test_receipt_requires_lean`.
- **Ruling 2: `nchecks` is required in CI's release tier**, where the scratch tree is built, and not on the research
  server. `scripts/cascade-verify.sh release` exports `CASCADE_VERIFY_TIER=release`, and the README checks run inside
  the receipted `selftest --lean` as `NChecksRelease`, replacing the unreceipted `native_readme_checks` step;
  `cascade-release-verify.yml` now prints the receipt. Everywhere else the entry is Skip with the grounds "required
  only in CI's release tier" (index field `required_in: ci-release`). If a run outside that tier is attempted with
  the tier set, its incomplete checks fail.
- **Ruling 3: the approved follow-ups.**
  - `observability` gives a **failing-side certificate** whenever it answers *no*: a vector of its reported
    unobservable basis, scaled to integers, with O·v = 0 through the horizon and F·v ≠ 0 (or v ≠ 0 for the state
    question), checked exactly before it is returned. The five fixtures' expected answers gained only this field
    (hand-checked: the Jordan target's v = (0,1,0), basis vector 1, reads 0 at every step and has target 1). The
    300-system test checks every certificate independently.
  - The `validate_spec` question for `fuzz_rel.py` is answered in `docs/critic_scripts/README.md`.
  - (Server) `source_read`/`source_list` serve commission and recovery `.py` files to the archivist.
- **Ruling 4 notes.** `ask`, `book1-diff`, `book1-fuzz` and `relational` now say in `lean_boundary` that 1.0.1's
  compiled code runs Lean 4.36's `T.ctorIdx` `implemented_by` an unsafe `T.ctorIdx._impl`. No instrument text
  asserts an axiom set for the seven cone theorems, so nothing needed changing for the axiom footprint. The
  clearances themselves are data, in `contracts/`.

## 1.7.3 — `nchecks` follows the foundation's README (2026-12-05; CE-02, found by contract review)

The first real contract review (1.0.0 → 1.0.1) flagged `nchecks` because `NATIVE/README.md` changed. The change
mattered: 1.0.1's README added `tests/CtorIdxGenuine.lean` and six `controls/CtorIdx*.lean` (Lean's generated
constructor-index pairs and their lookalikes), and `nchecks` ran a list hard-coded from original N, so it silently
skipped all seven. It now reads the test files and the control loop from the selected foundation's README, refuses
if it can't find them, and keeps `tests/DocExamples.lean` as an explicit Lab addition. On N and N-r2 the lists are
unchanged. Also fixed: on the research server, `check_docs`/`check_order` ran from the mounted build's parent,
where `tools/` doesn't exist, so they failed instantly and their two must-fail plants passed vacuously; they now run
from the scratch `NATIVE/`, and a missing tool script is a failure, never a rejected control. Recorded as `contract-updated` in `contracts/1.0.0+lean4.35.0__1.0.1+lean4.36.0.json`. Test:
`NChecksLists`.

## 1.7.2 — the archivist's custodial repairs to `observability` (2026-12-05; commission CE-02 step 4)

Index only, from the archivist's promotion review (CE-02 return `001-archivist-1-ce02-archivist-instruments-001`):
- `files` now names all five fixture pairs, so editing any of them makes the instrument `unchecked` (before, only one
  pair was inside its tested digest).
- `trust` no longer overclaims: the experimental Lean (B3-A06, B3-A09, on 1.0.0) proves the kernel criterion, the
  stabilization the invariant route stops on and the sufficiency of horizon n, not the PBH state criterion over
  the algebraic closure (standard, argued) and none of the computations.
- `cites` names what reading an answer as Cascade's `Resolves`/`SuffOn` goes through (`Cascade.Observation.Resolves`,
  `resolves_iff_factor`, `Cascade.Sufficiency.SuffOn`, and their modules), so its contract state means something.
- `origin` credits each part to who made it; `research` adds the records behind its limits.

## 1.7.1 — full-answer fixtures for `oracle` (2026-12-05; commission CE-02 step 7)

Fixtures only; no code change. `tests/fixtures/oracle/`: the Book I demo (five polar questions) and a `which`
question with a contradicted polar query and a `request` query that N's parser refuses (`not_evaluated`, with N's
own message). Each expected file is the oracle's complete output generated against N's parser on
`1.0.1+lean4.36.0` (`make_expected.py`) and checked by hand line by line. The comparison (`OracleFullAnswer`, a
`--lean` test) covers every field but the incidental `file` path, and the exit status.

**Order for the rest** (one instrument per Lab change, as ordinary Lab maintenance after CE-02 closes): `ask`,
then `relational`, then `history`, then the others as they're touched. Substring-only examples remain the index's
smoke checks; the full-answer fixtures are what establish an instrument's output.

## 1.7.0 — contract review at release moves (2026-12-05; commission CE-02 step 6)

- `cascadelab contract-review snapshot [OUT]`: in a workspace on a build, records each instrument's cited
  declarations with their typeHash and module, the transitive cone of Cascade declarations they reference (types and
  values, from the directory's own reference tracing), and every native module's byte digest.
- `contract-review compare OLD NEW [--write]` flags an instrument **review needed** when a cited module's bytes, a
  cited declaration's type, or the type of a declaration in its cone changed or vanished. Byte changes in modules
  reached only through the cone are listed as advisory, not flagged, to keep false alarms workable. Reviews go to
  `CascadeLab/contracts/<old>__<new>.json`.
- `contract-review clear REVIEW ID --judgment meaning-unchanged|contract-updated --reason … --by …` records the
  judgment that clears a flag. A passing self-test never does.
- `freshness` now fills its contract column from the review for the active build. While a review is outstanding,
  the row's `use` reads "use with an outstanding contract question" and names the question (rule 4).
- Limits, documented here, in `contracts.py` and in the runbook: it detects changes and guarantees nothing; typeHash
  covers types, not bodies; Mathlib is outside the cone; anything uncited is invisible.
- Tests: a fake release move that changes a cited module flags exactly the instruments citing it; a fake
  declaration change, directly or through the cone, flags exactly its citers; a cone-only body change is advisory;
  freshness shows execution current with contract review needed, until a recorded judgment clears it.
- `contracts/` is evidence, outside `MANIFEST.sha256`.
- Fix: in a server job, `--foundation ID` overwrote the mounted build's path (`$CASCADE_FOUNDATION`) with an id, so
  an explicit selection never used its mounted build and fell back to fetching Mathlib (found running the 1.0.0
  snapshot). The path is now kept before the selection (`CASCADELAB_SERVER_FOUNDATION` for children).

## 1.6.0 — exact linear observability, promoted from B3-A06 (2026-12-05; commission CE-02 step 4)

A new instrument, `observability` (`cascadelab/finite/observability.py`), standard library only and exact over Q.
It takes B3-A06's machinery (`COMMISSIONS/B3-A06/observability/check.py`: exact rank, observability matrix, PBH)
into the Lab, and adds independent routes so each answer is cross-checked:

- **State observability** by four routes: the rank of the stacked observability matrix (B3-A06's route); the
  largest A-invariant subspace inside ker C, by iteration, without forming that matrix (the independent route);
  **exact PBH at every eigenvalue**, including irrational and complex ones, by elimination over Q[x]/(g) with g the
  square-free characteristic polynomial, splitting g by gcd at zero-divisor pivots (B3-A06's structural search
  used floating-point eigenvalues here); and a bounded integer witness search that can only refute.
- **Target recovery** of a linear F at horizon N by rank, by invariant subspace and by witness, with a recovery map
  R (R·O_N = F) when it exists. The row-space PBH condition for F is shown only as a diagnostic, because it passes
  B3-A06's Jordan target that no history resolves.
- **Result-level warrant** on every answer: cross-checked (with the kind of each examination) or disagreement
  (no answer; exit 1), the shared modeling assumptions, and why nothing is Lean-certified. `environment` names the
  Lab, the build and the instrument's tested digest.
- **Fixtures:** five full-answer fixtures (B3-A06's snapshot/history pair, the Jordan adverse control, an
  irrational-mode case, an observable rotation), each checked by hand. Comparison ignores only `environment`.
  Adverse control: the Jordan target. Property test: 300 seeded random rational systems, with routes agreeing and
  every recovery map checked exactly.
- This is the precedent for result-level warrant. Existing instruments add it as they are maintained, with no
  wholesale migration of output formats.

## 1.5.0 — custody fields in the index (2026-12-05; commission CE-02 step 3)

Index content only, plus a receipt fix. No instrument's behaviour changes.

- Every entry now has `origin` (commission, author, source path at the commit that introduced it), `trust` (one
  sentence of grounds, naming the kind of examination behind any agreement), `cites` (the Cascade modules, as paths
  under `NATIVE/`, and the fully qualified declarations it relies on; modules are required because declaration
  fingerprints miss changes to definition bodies) and `research` (CascadeResearch record ids). `CAPABILITIES.md`
  renders them.
- Where Lean certifies each result rather than the instrument (`relational --kernel`), and where results are
  compiled evaluation of proved-sound code (`ask`), the `trust` sentence says so. No entry is a Lean-certified
  instrument.
- Tests: every entry has the four fields in shape, every cited module is in the selected foundation's manifest, and
  (with `--lean`) every cited declaration is in the foundation's directory index. Pinned entries' cites are checked
  only on their own foundation.
- Research links are forward only (instrument → record). Existing records keep their bodies (the record format
  preserves them), and relations join records to records, so no record is edited to point back.
- Receipts now find the checkout commit without `git` (the server sandbox has none) by reading `.git` directly.

## 1.4.0 — receipts and `freshness` (2026-12-05; commission CE-02 step 2)

Engineering. No instrument's mathematics, input format or output changes.

- **Receipts.** `cascadelab selftest --lean --receipt [PATH|-]` writes a receipt (schema `CASCADELAB-RECEIPT-1`):
  the Lab version, the exact build (`$CASCADE_BUILD_ID` on the server; elsewhere the registered build matching the
  foundation and Lean in use), the Lean, Mathlib and Python versions, the CascadeRuntime kit and checkout commit,
  whether the Lab manifest verified, and for each instrument one release-rule outcome (pass · skip · fail) with
  every test behind it and its **tested digest**. Default location: `CascadeLab/receipts/<build>/`. A receipt
  needs `--lean`. Owner exceptions are recorded with a release, never by a test run.
- **Tested digest.** It covers an instrument's own files (index `files`), every Lab module they import,
  transitively, and the shared entry code (`bin/cascadelab`, `cascadelab/__init__.py`, `cascadelab/cli.py`). An edit
  to shared code changes the digest of every instrument that imports it.
- **`cascadelab freshness [ID...] [--receipts DIR] [--brief]`** derives execution compatibility from receipts and
  `VERSIONS.json` alone: current · unchecked · incompatible · historical (needs a declared `pin`). The latest receipt
  wins, and only receipts for the exact source in use count. Each row also carries a contract state, kept beside
  the execution state and never merged with it (filled in by contract review, step 6).
- `receipts/` is evidence, not Lab source: it is outside `MANIFEST.sha256`.
- CI's routine verification writes a receipt and uploads it with the report.
- Found by running the suite on original N (for the `cl03-traces` historical receipt): a trace's relative
  `lean_file` is now also found from the Lab root (the digest still binds it), so the worked traces validate from
  the repository root; the index-drift test is inapplicable when a foundation other than the active release's is
  selected, since the committed index describes the active one.

## 1.3.0 — a self-test you can trust on the server (2026-12-05; commission CE-02 step 1)

Engineering. No instrument's mathematics, input format or output changes.

- **Scratch source on the server.** A fresh research-server workspace has its compiled build mounted but no scratch
  copy of the foundation's source, so `lab selftest --lean` failed before testing anything (`verify-n`, the
  directory and the worked traces read the scratch copy). `env.ensure_scratch()` now extracts it from the
  foundation's exact archive and verifies every native file. It runs automatically in server jobs for commands that
  read the foundation, and at the start of every self-test. It never overwrites or builds, and it reports a copy
  that does not verify rather than repairing it.
- **Examples run from the repository root.** The `lab` tool runs there, so the index's examples now say
  `cascadelab … CascadeLab/tests/fixtures/…` and work verbatim; single-command examples also show the `lab(args=…)`
  call. A standalone Lab tests them from a stand-in root.
- **One verdict per instrument.** `test_registry_examples_run` runs one `subTest` per instrument, so one failing
  example no longer hides the rest; a directory-build refusal fails its own test class instead of ending the run.
- **Instrument ids and targeted runs.** Every index entry has an `id`, the tests that exercise it (`tests`) and
  its own files (`files`). `cascadelab selftest [--lean] ID...` runs just those instruments' examples and tests.
- **Skips mean inapplicable.** A skip is valid only on documented grounds that don't depend on the outcome (release
  rule 1); such grounds now start `INAPPLICABLE:`. Pinned entries (`pin`) are skipped on other foundations.
- **New entry `cl03-traces`**, pinned to original N: the CL-03 worked inheritance traces, split from the general
  `trace` instrument, which works with any foundation.
- **Documentation.** `CAPABILITIES.md` regenerated (it still said 1.2.0, N-r2 and Lean 4.35); a test and CI now fail
  if it, or `VERSION`, differs from the code. `START_HERE.md` front matter no longer names a release or Lean
  version by hand. Historical records (assessments, critiques, logs, earlier change notes) are unchanged.

## 1.2.2 — the expected Lean follows the foundation in use (2026-12-04; for the Owner's adoption on merge)

Engineering, before Cascade 1.0.1 (Lean 4.36.0) can become the active release (handoff T-3). Nothing about
instruments, the bank or records changes; only which Lean the Lab accepts.

- `env.expected_lean()`: in a research-server job, the registered toolchain (version, commit) and Mathlib of the
  mounted build (`$CASCADE_BUILD_ID` in `VERSIONS.json`); otherwise the selected foundation's runtime lock; a
  standalone Lab, or a foundation without a lock, keeps the Lab's own pins for original N (Lean 4.35.0 `eb6cafb7`).
- Every check that compared with the fixed 4.35.0 pins (`lean_bin_dir`, `lean_version`, the directory builder's
  compiler check, the capability index's version string, the Lean client's error) uses it. A Lean of any other
  version or commit is still refused, never used.
- `status` reports `expected_lean`, `expected_lean_commit`, `expected_lean_from` and `expected_mathlib`.
- Verified: original N and N-r2 still expect 4.35.0 `eb6cafb7`; a job on `1.0.0+lean4.36.0` expects 4.36.0
  `611c117b` and Mathlib `fc4f59e5`; a release workspace (no registered build) falls back to the foundation's lock.
  `tests/run_tests.py`: 125 pass, 1 environment failure (no extracted N), unchanged from 1.2.1.

## 1.2.1 — exclusion only where a reader could be tested (2026-12-04; adopted on merge by the Owner)

Owner rules, 4 December 2026: recording where a case has been seen, shown or written is history, not exclusion;
telling a person about a case does not make it unusable. Nothing single-case excludes for everyone any more.

- **Outside use** (`note_use`) and **authoring** (`add_case`) are kept in the ledger exactly as before, and
  `exposure` lists them under a new kind, `noted`. Neither adds the family to any exclusion set.
- **1.1.0 openings** are read under the 1.2.0 rule for openings: they exclude the family only from evaluation
  draws by their reader under their commission, and are reported as `reference`. A 1.1.0 opening that recorded no
  commission excludes nothing and is reported as `noted`.
- Exclusion is derived from the ledger at every draw, so the released families are drawable from the next draw.
  Past draws are unchanged: each `select` event keeps the exclusions it was made under.
- Unchanged: evaluation draws exclude for every later evaluation draw; imports, reconciliations, recoveries and
  migrations keep the families they record; 1.2.0 openings and shelf searches stay scoped. The `global` exposure
  kind is kept, always empty, for readers of 1.2.0 output.
- No ledger schema change, no new event kind, nothing mathematical.

## 1.2.0 — sealed claims and the reference shelf (adopted by the Owner 2026-12-04)

Commissioned by the Owner on 2026-12-03 (`BANK_REQUESTS.md` items 2 and 3). Built on 1.1.0 and rebased on 1.1.1 at adoption. Nothing mathematical changed, and none of the 1.0.0 or 1.1.0 instruments changed. The
ledger schema is unchanged (`CASCADELAB-BANK-LEDGER-2`): 1.2.0 adds event kinds only, so a 1.1.0 ledger loads as it
is, with every exclusion it derived.

- **Sealed claims** (`bank/sealed.py`):
  - `seal` keeps a claim in the bank's protected store (`WD/sealed/`) and returns only a `seal_id`. The ledger
    records who sealed it, the commission and a salted digest, `sha256(nonce + "\n" + claim)`. The salt keeps a
    short claim from being recovered from a displayed ledger. The nonce is recorded at unsealing.
  - A draw is tied to a seal with `draw(..., seal_id=…)`. The preregistration carries the `seal_id` and the seal's
    digest, never the claim. The seal must belong to the draw's commission.
  - `register_answers` stores a draw's blind answers. They are immutable: the same answers again are a no-op, and
    different ones are refused. Their digest goes into the ledger.
  - `unseal` is refused unless answers are registered for that draw **and** for every other draw tied to the seal.
    A tied draw whose every selection attempt failed doesn't block. Each unsealing is recorded after the answers.
  - Once a seal is unsealed, no draw tied to it can be registered, selected or opened for the first time.
  - `amend` appends a dated note to registered answers and records whether it came after the unsealing. It never
    replaces them.
  - `seal_order` reports the order from the ledger alone, including events a reconciliation imported (placed at
    that reconcile). An isolated branch that answered after the main ledger unsealed is reported as `VIOLATED`.
- **Reference shelf** (`bank/shelf.py`): `find(topic, commission, participant_id, purpose)`.
  - It searches only families in no unclosed draw and not recorded as reserved. Retired and superseded cases are
    excluded.
  - It returns case IDs with one-line descriptions taken from the returned case alone, and nothing about anything
    else. The search and exactly what it showed are recorded.
- **Scoped reference exposure** (Owner rule and decisions, 2026-12-03):
  - A 1.2.0 single-case opening (`open_case`, now requiring `commission`), and every family a search returned,
    exclude that family from evaluation draws only by that participant under that commission. The ledger keeps the
    opening permanently.
  - Outside uses (`note_use`) and authoring (`add`) stay global.
  - Openings recorded under 1.1.0 stay global. They are recognized by having no `exclusion` field.
  - `select` adds the participant's scoped exclusions to the evaluation rule and records them
    (`scoped_excluded_families`).
  - An opening that was interrupted and later recovered from the journal is recorded as in 1.1.0, so it stays
    global. The journal doesn't say which version wrote it, and global is the conservative reading.
- **Exposure** (`living.exposure`): each case lists `exposure_by_kind`, with `reference`, `evaluation` and `global`.
- **Reconciled branches**: `state()` now also reads the single-case events (openings, outside uses, authoring) and
  the 1.2.0 events inside a reconcile's imported branch events. In 1.1.0 a branch's single-case openings were not
  carried into exclusions after reconciliation. The set can only grow.
- **Snapshots** (`bank/portable.py`): sealed claims, answers, amendments and shelf views are protected artifacts.
- **Everyday commands**: `bank find`, `seal`, `answers`, `unseal`, `amend`, and `draw --seal`. `bank open` requires
  `--commission`.
- Tests:
  - `SealedClaims` (6 tests), `ReferenceShelf` (8 tests) and `LedgerCompat110` (1 test);
  - the fixture `tests/fixtures/bank_1_1_0/`, a ledger written by 1.1.0 with the script that made it;
  - `LivingBank.test_open_records_exact_view_and_excludes_family` now opens under a commission and checks the
    scoped exclusion.
## 1.1.1 — the foundation follows the active release (2026-12-04; approved by the Owner)

Engineering maintenance, built from the foundation-selection work of PR #53 and reconciled with the
release registry. No instrument's mathematics, no test expectation about mathematics and no native source
changed. Compatible with original N (`023f045e…`) and N-r2 (`4af9ec4a…`); the full `selftest --lean` passes on both.
- **One foundation context** (`cascadelab/foundation.py`): in the repository the selected foundation comes from
  `VERSIONS.json` through `scripts/foundation.py`: by default the source of `cascade.active_release`, the one
  pointer (there is no separate `adopted` key); global `--foundation ID`, propagated to
  CascadeRuntime and child processes). A standalone Lab keeps original N from `INPUTS/`.
- **Source-bound locations:** scratch source `$CASCADELAB_WORK/foundations/<id>-<manifest16>/` (was `work/N`);
  `CASCADELAB_N` overrides the location only. `verify-n`, `setup` and `up` use the selected archive, manifest and
  file count; `up` passes the foundation's runtime lock to CascadeRuntime. In the repository the work and runtime
  homes default to `$CASCADE_HOME` as in `scripts/env.sh`.
- **Directory:** a foundation's own index is a `native` assembly named by its id (`N-r2-3d348586…`); indexes and
  later assemblies of another foundation are refused with the option that selects it; foundation ids are reserved.
- **Traces:** an omitted `assembly` means the selected foundation; a trace naming another foundation is validated
  only with it selected. The CL-03 worked traces pin N's bytes and run under `--foundation N`.
- **Records** (`run.record`) stamp the foundation id, archive and manifest in force.
- **N README checks** (`nchecks`) first check the selected foundation ships the files they use (`incompatible`
  otherwise; N-r2 ships all of them).
- **Bank:** the companion is looked for at `$CASCADE_BANK_ARCHIVE` or `$CASCADE_HOME/protected/` (outside any
  checkout) before `INPUTS/`, and a missing companion is named; `bank restore --branch` is refused instead of being
  silently ignored (use `bank branch`).
- Tests: `FoundationSelection` (default and explicit selection, cross-foundation refusal, records, bank fixes).
- **Bank:** `close_batch` records an optional `note` with the closing (the research server's `bank_close` now takes
  `outcome` ∈ completed/failed/withdrawn plus free-text `note`; free text in `outcome` always failed in the sampler).
- **Lab installed apart from its repository** (the research server): `$CASCADE_VERSIONS_JSON` names the
  repository whose registry decides. A `$CASCADE_FOUNDATION` that is a path (the server's built foundation inside a job
  sandbox) is not a selection and is ignored; only a registered id selects.

## 1.1.0 — the living case bank (2026-12-03; candidate, Owner adoption pending)

The Gen 9 bank becomes a living collection. The starting state is the Gen 9 companion and the current ledger; case IDs, families, original wording, corrections and exposure history are preserved. Every change still runs through the ORIGINAL sampler (`add`, `open-case`, `note-use`, `select`, `open-batch`), under the portable ledger's journal and hash chain. Nothing in the 1.0.0 instruments or in any mathematical meaning changed.

- **Everyday commands** (`bank/everyday.py`; `cascadelab bank` lists them): `draw families N`, `open ID`, `add` (alone: the authoring brief; with a JSON case: save it and return the new ID), `note`, `flag`, `retire`, `exposure`, `status`. They use the research server's authoritative bank when `CASCADE_LAB_URL`/`CASCADE_LAB_TOKEN` are set, or a local working directory through `CASCADELAB_BANK_WD`. The lower-level ledger commands are unchanged (`cascadelab bank --help-ledger`).
- **Operations** (`bank/living.py`):
  - A new family, a sibling in an existing family, or a correction (`corrects`, which keeps its family). IDs are assigned by the bank; optional fields are never backfilled. Authoring is recorded as the author's exposure.
  - Single-case openings store exactly what was shown, with its digest in the ledger.
  - Retirement withdraws a case and its correction chain from future draws; the case stays openable.
  - Flags are recorded in the ledger. Exposure reports list known uses, flags, corrections and the ledger's unresolved history.
  - Draws are stratified by `domains` when feasible, and otherwise unstratified; the strategy is recorded.
- **Ledger** (`bank/workflow.py`): single-case openings, outside uses and authoring now exclude their family from evaluation draws. Interrupted additions are recovered like other mutations.
- **Snapshots** (`bank/portable.py`): a snapshot of a grown bank records its added cases by digest. Their texts travel with the protected artifacts (`added_cases.json`); `validate-snapshot` and `restore` take `--protected`. `use` is portable, so retirement survives snapshots. Single-case views are protected artifacts.
- Tests: `LivingBank` (4 tests).

## 1.0.0 — adopted (2026-12-01)

The Owner formally adopted CascadeLab and CascadeRuntime on 2026-12-01 and set both to 1.0.0. CascadeLab 1.0.0 is
the CL-03 candidate 0.3.0 (repository commit `125602a`) with only its version strings and adoption labels changed:
no instrument, test or mathematical meaning changed. Record: `COMMISSIONS/CL-03/ADOPTION.md` in the repository.
Adoption does not lift the Version N lock or the Book III hold.

## 0.3.0 — CL-03 candidate (2026-12-01; adopted as 1.0.0)

Built on 0.2.1, which is recoverable as the exact CL-02 return (`3beb25f8…`). Compatible with exact N `023f045e…`
only. No N file and no mathematical meaning changed. Procedure followed: `PROCEDURE.md` §3, verbatim.

**Portable case-bank ledger** (`bank/workflow.py`, new `bank/portable.py`; `docs/PORTABLE_LEDGER.md`)
- Ledger schema 2: header plus hash-chained events. All state is derived from the events. Writes are atomic.
- A journal around every collection mutation: an interrupted command never loses an exposure.
- Mutation is refused on any of:
  - a broken chain;
  - an out-of-band collection change;
  - a pending journal;
  - a handed-off WD.
- Snapshots: `export [--handoff] [--protected-out]`, `restore [--trust]`, `validate-snapshot`, `checkpoint`.
  A snapshot carries a non-narrative collection delta, reproduced byte for byte. Restores are atomic.
- Branches and reconciliation: `branch`, `reconcile`. Every exposure is kept. Duplicate families, batch-ID and
  preregistration collisions are flagged. Mutual exclusion is never certified.
- Draws by role: `role`, `participant_id`, `purpose`, `repair_of`, `regressions`. Also new: `bank rule` (metadata-only
  stratified slots), `reader-packet` (originals + neutral questions only), `record` (frozen records; record-first
  ordering in `status`).
- Unresolved history:
  - `history-from-collection` and `history-evidence` derive evidence from a maintained collection;
  - `review-retirement` needs a different participant;
  - labels always stay `exploratory`.
- `bank migrate` converts CL-02 v1 ledgers, keeping them verbatim. `import-history` is idempotent and reports
  conflicts.
- The real initial snapshot ships in the return (not in the Lab tree).

**Source-bound directory and traces** (new `directory/`; `docs/INHERITANCE_REVIEWER.md`)
- `dir build|check [--deep]|find|show|module|uses|used-by|cites|same-type|passage|assemblies`.
- Generated from N's own DeclMap, `modules.toml` and `docslib`/`gen_docs`, executed from verified bytes. A Lab-owned
  `DeclTrace.lean` adds locations, docstrings and direct type/value references.
- The index lives outside N and is bound to the N manifest, compiler commit, pins and file digests; a stale index is
  refused. N's own `INDEX.md` is recomputed by N's rule and compared.
- Later assemblies: `dir build --assembly ID --status provisional|canonical`. Same-name conflicts are reported, never
  merged.
- `trace validate|render|template` (schema CASCADELAB-INHERITANCE-TRACE-1) checks identity only. Checked statuses
  need compiled Lean linkage. Worked examples are in `examples/traces/`.

**Repairs of inherited defects (found in CL-03)**
- `bin/cascadelab lean`: axioms used to be parsed from output the file controls, so a `sorry` could be reported as
  `kernel_checked` (investigator). Axioms now come from a separate Lab-generated importer. `--no-verify-axioms` gives
  the old speed and labels the result UNVERIFIED.
- `nchecks`: the sorry warning in Lean 4.35 uses backticks, so the old check never fired. It now matches both forms.
- `nchecks`: a Lean negative control now passes only with an error located in the control file itself. An
  environment failure is not a rejection (CI supplement).
- `verify-lab`: protected inputs (bank companion, prior-draw metadata, the CL-02 real-ledger log) may be withheld
  from shared copies. Their absence is reported, and a present copy must match.

**Independent review**
- Investigator: three traces, a Lean check, 15 adverse cases (`docs/INVESTIGATOR_CL03.md`).
- Critic: 4 blocking, 6 important, 7 minor findings (`docs/CRITIQUE_CL03.md`), each disposed with a test.
- Critic re-check (`docs/RECHECK_CL03.md`): B4, I3 and I6 were only partly closed. Now repaired — later trace
  identifiers must belong to the later assembly; only a `--handoff` snapshot restores as writable main (others
  restore read-only; a duplicated handoff is reported by reconcile); `uses` answers per assembly on a name conflict.

## 0.2.1 — returned for adoption (CL-02, 2026-12-01)

0.2.0 plus the repairs found by the CL-02 paired round. The round itself measured 0.2.0 frozen
(`PREVIOUS/CascadeLab_0.2.0_frozen.zip`, SHA-256 `f69ea557…`).
- `lean` / `lean.client` now parse the axioms of theorems whose names contain a prime. The T5 Lab-arm investigator
  found that `ext_S_S'` was silently missing. Each declaration also gets an `axiom_status`: kernel_checked,
  compiled_evaluation, uses_sorry or nonstandard_axioms. Test: `test_E1_axiom_parsing_primed_names_and_status`.
- Removed a duplicate (shadowed) test definition and the empty, unreferenced `lean_templates/` directory. The T4 Lab
  arm had looked for templates there.
- Documentation: the CL-02 critique and disposition, `INVESTIGATIONS/CL02/` (protocol, sealed briefs, raw outputs,
  re-execution, economics), the Book III integration guide (compatibility plan for the N repair), the docket and the
  math return.

## 0.2.0 — candidate (CL-02, 2026-12-01; frozen for the paired round)

The previous version is recoverable in `../PREVIOUS/CascadeLab_0.1.1_Candidate.zip`, the exact CL-02 input with
SHA-256 `28d30624…`. This release is compatible with exact N `023f045e…` only. No N file and no mathematical
meaning was changed. Separately versioned execution resources now live in **CascadeRuntime 1.0.0**, a sibling kit
that the Lab can use but does not require. 65 tests pass with Lean, up from 45.

**Native parse authority (M9, closed).**
- `book1/authority.py` runs N's own CLI on the exact file and records, for each query, one of `accepted`,
  `parser_boundary`, `file_rejected`, `missing_reply` or `execution_failed`.
- `oracle` evaluates only the queries N accepted. Every other query is `not_evaluated` with N's message, and the
  command exits 4. `--unvalidated` keeps exploratory use and labels every reply.
- `book1-diff` gates the oracle the same way. Rejected files are counted as failing (`authority:*`), and the user's
  exact bytes are what gets tested.
- `ask` reports `file_status` for each file in a batch: processed, fatal or unprocessed.
- Adverse fixtures in `tests/fixtures/m9` and `tests/fixtures/cl02` cover: floats, exponent forms, booleans,
  negatives, 2^70, duplicate keys, malformed JSON, parser-boundary kinds, and batches with a fatal middle file.

**Environment.**
- Lean must match the version and commit `eb6cafb7…`, and Lake must report the same Lean.
- The CascadeRuntime home toolchain is discovered automatically.
- `bin/cascadelab up` is a one-command start: N, Lean, Mathlib and N's build, from bundles or `--network`.
- `verify-n` refuses unlisted files under `NATIVE/`.
- N's Python tools run with `-I -B -X pycache_prefix=<empty>`. This works around F1/O-1; it is not the canonical
  repair.

**Independent CL-02 critique (`docs/CRITIQUE_CL02.md`, disposition appended).**
- All six important findings (I1–I6) and all ten minor ones (m1–m10, m10 being documentation) were repaired; m5 and m7
  have no dedicated test because their triggers need a real sampler HOLD or a damaged N copy.
- Areas covered for the first time: `history` (validation, truncation → `not_compared`, exit codes), `relations`
  (domain check) and `legacy-convert` (index-keyed sidecar, output precheck, exit 4).
- Other repairs: ledger `unresolved` fixed in code; `relational --kernel` exits 2 when the kernel check is unperformed
  and compares validity with N; run directories keep same-basename inputs; a crashed control is not an expected
  failure.

**From CL-01 friction (docket X-1).** `book1-diff --rows OUT.jsonl` writes one flat row per (document, query, mode).

## 0.1.1 — candidate for adoption (2026-12-01)

Previous version recoverable: `CascadeLab_0.1.0_investigation_snapshot.zip` (the version the paired
investigations used). Delta in `cascadelab/`: +722 / −212 lines; `tests/`: +176 / −1 (44 → 45 tests
with Lean; one test per critic finding). Compatible with exact N `023f045e…` only; no N file, no
mathematical meaning changed. Total Python now 3,790 lines incl. tests.

**Repairs from the independent critique (`docs/CRITIQUE.md`, disposition appended there)**
- Bank: absolute working paths (relative WD silently skipped the sampler); every sampler failure
  propagates (exit 3) and nothing is recorded as done; ledger lock around read–run–write; select
  uses the stored, re-hashed preregistration bytes; exclusions also from the collection's batches;
  the `exploratory` label is written into the sampler's own batch record (`rule.lab_label`);
  import provenance records the sampler's actual `usage_notes_added` and full batch metadata.
- Relational: specs validated before either side runs (naturals only; no `int()` coercion; key
  collisions and duplicate open tuples rejected → exit 4); Lean failure/timeout/env → exit 2 with
  `execution_failed` and kernel `unperformed`; Python cap → `not_compared`; Lean source SHA-256
  recorded with every kernel claim; distinct interpretations counted.
- Differential: replies paired by position, names only checked; base/transform execution failures,
  missing replies, inapplicable transforms all counted and fail the command; `--reference` compared
  through verdicts (exhausted/unsupported not compared); resource changes under a transform are
  `resource_change`, not `CHANGED`.
- Transforms: bijection over every named bearer (incl. `exists`/`refIs` atoms; `offset` removed);
  loud refusal on structurally invalid inputs; docstring corrected (policy order not shuffled).
- `ask` keeps policy and timings and preserves raw output in a run directory; exact command and cwd
  printed. Lean 4.35.0 enforced; bytecode in the Lab tree fails `verify-lab`; `nchecks` fails tests
  that use `sorry`; registry examples must exit 0.
- New: `book1.fuzz` full-grammar generator independent of the oracle (critic's design) →
  `book1-diff --fuzz SEED0:COUNT`.

**From the paired investigations (contributed or requested by investigators)**
- `history.key_classes_agree(group=…)`, `history.coarsest_partition` (T3 Lab arm, with test).
- `relational --trace` / `ask_relational(trace=True)`: N's validation, then each route's own
  answer/decline (T2 Lab arm; validation gate added here).
- Explicit transform maps (`NAME:map:OLD=NEW,…`), `client.normalize_answer`, relational `--entry ask`,
  `lean.relational.kernel_snippet`, UTC run directories, documented "no kernel route for Book I",
  encoding-vs-semantics caveat, strict `selftest --lean`, START_HERE order (manifest then selftest).
- Environment: `PYTHONDONTWRITEBYTECODE=1` for every subprocess (N's README checks otherwise mutate a
  manifested `.pyc`; MATH_RETURN O-1).

## 0.1.0 — investigation snapshot (2026-12-01 10:35:53Z)

First working candidate: N CLI wrapper, Book I oracle/generators/transforms/differential, legacy
converter, relational Lean adapter with kernel check, relational/relations/history finite
instruments, Gen 9 bank workflow, N README smoke checks, manifests, 30 tests.

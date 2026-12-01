# Gen 9 mathematical recovery and inheritance — return

**Commission:** "Cascade — Gen 9 Mathematical Recovery and Inheritance" (Owner, 2026-12-01).
**Investigator:** Claude (lead), with five recovery and five evaluation sub-investigators, 2026-12-01.
**Branch:** `research/gen9-recovery`, based on `cl03/deployment` @ `62cca74` (the branch that carries CascadeLab 1.0.0,
CascadeRuntime 1.0.0 and the Version N archive). Nothing is merged; nothing is adopted; Version N is untouched
(`cascadelab verify-n`: 374 files).
**Baseline:** Version N of Books I–II, archive SHA-256 `023f045e…5e91`, native manifest `554151c1…34d2`; Lean 4.35.0,
Mathlib `56a00585`.
**Status:** returned for assessment. Not self-accepted. This does not release Book III and adopts no mathematics.

## Where things are

| path (under `RESEARCH/gen9-recovery/`) | what |
|---|---|
| `REGISTER_INDEX.md`, `records/{A,B,C,D,E}/` | **111 register records**, staged for the Cascade Research Register (see "Register" below) |
| `HISTORICAL_BOOK_ARCHITECTURE.md` | the Owner's and the project's earlier thinking about later books, by version, with an evaluation against N |
| `proposals/N_POSSIBLE_DEFICIENCIES.md` | possible deficiencies in N, for Owner adjudication only |
| `lean/` | new Lean over N: 14 modules, 166 theorems, built and axiom-audited (`lean/build.sh --axioms`) |
| `historical/gen9-final-lean/` | the final Gen 9 Lean state as sources, with `PROVENANCE.md` |
| `evaluation/eval_{A..E}.md` | one disposition row for **every** recovered item (287), with verified N declaration names |
| `recovery/{A..E}_*.md` | phase-1 source-bound recovery (287 records with Gen 9 `path:lines`), plus the two briefs |
| `evidence/` | build and audit logs; hashes of the rebuilt Gen 9 tree |

## 1. Sources investigated and gaps

Investigated: the whole Gen 9 folder on the Owner's Mac except the case bank — 1,910 text files (8.4 MB of prose, 407
Lean files): `CURRENT.md` (the 116 KB live version, queue items 1–44), `FUTURE_PLANNING.md`, `governing/`, `coverage/`,
`commissions/`, `work/`, `series/`, `sources/` (planning, Book IV experiment, migration, shared), `lean/`.
Letters: A = MathTest01–09; B = Book I line (1March); C = Book II line (2March); D = later books and planning;
E = coverage matrices, checkpoints and the Repeal/definitions work.

Gaps (nothing was reconstructed for them):
- **Not in the folder:** MathTest10–14, 1March02, 1March05 and 2March06 returns; steward accounts for 1March07/08/10 and
  the definitions work (reconstructed from freezes and reviews only); the Fable Book III first draft; the ChatGPT
  Library documents and the Governor packets from which queue items 1–23 were composed
  (`Gen9_BookI_Candidate_Sets.zip`, `Gen9_Record_Qualifications.zip`, …).
- **Not opened:** ten ZIP archives in the folder (five earlier returns under `Claude outputs/`, the launch package and
  Setup01 return, three Governor-assessment archives under `commissions/InferenceCoverageSystem01/basis/assessments/`).
- **Deliberately excluded:** `cases/` (the bank), CasePop work, draw and exposure files, `DISPOSITION/`. Case modules of
  the Gen 9 Lean tree and `OrderUse.lean` are withheld from this repository; five case ids were removed from the
  recovery text.
- **Not available in the repository:** `RESEARCH/README.md` and the Research Register itself (no CL-04 branch exists),
  N's carried-forward registers (`CARRY_FORWARD/LIVE_MATHEMATICS.md`, `OBLIGATIONS.md`), and the Book III Formalization
  and Research Register. So no search for pre-existing register records was possible.
- Sub-investigators read N's two books and the relevant Lean, not all of N; "not found in N" is a search result. Every
  N declaration name cited in a record (390 distinct) was checked to exist in the directory index.

## 2. What was recovered

287 source-bound items, each with origin (Owner / Governor / Steward / reviewer / unclear) kept apart. The most
consequential, by theme:

- **Owner intentions that were never met.** The 2026-11-18 directive on populated higraphs (six inquiries);
  the "operation `K`" for a distinction, which no source declares; his five candidate meanings of account, witness,
  record, question and distinction; "a possible bearer outside the register"; the rebuilt-versus-preserved test for
  later-book results; the Cascade 4.0.0 running correspondence; Book II hypotheses on adjacency/connection and
  composites; the Book III sequence of formulations (see the architecture account).
- **Mathematics Gen 9 named and never built**, several now provable: port-summary factorization; minimal sufficient
  observation sets; finite support of an exclusion; the relational form of introducing a distinction; composition of
  correspondences; a lifting premise weaker than fibre connectedness; matching grades (admissible / possible /
  warranted); the planning leads on necessary observations, repeated changes, rejoining views; the entropy control.
- **Informative failures kept with their countermodels.** Attribution as necessary for a warranted conclusion; the
  2March03 adjacency definition (defeated on a three-point path); `supports_real` (an interpretive licence forcing
  physical reality); the feature-gated register that is always satisfiable; directness stable under neither splits
  nor merges; the recurring "premise is the query" pattern in case models; the one-point-fibre junction premise that
  relocates what it claims to derive.
- **Drawn evidence about "where".** In every Gen 9 draw that needed adjacency, it came from direct, metric or
  sided-boundary observation and never from grouping.

## 3. Research Register changes

**The register is not yet in the repository**, so no existing record was amended, consolidated or retired. As the
commission provides for that case, 111 compatible records are staged in `records/`, one Markdown file each with
front matter (`id`, `kind`, `status`, `classification`, `books`, `origin`, `gen9_sources`, `recovery_records`,
`n_evidence`, `recovery_lean`, `depends_on`, `importance`) and three sections that keep the historical observation,
the present assessment against N, and the residual question apart. Ids are `G9R-<letter>-<nn>`; re-key them on
integration. They follow no `RESEARCH/README.md`, because none exists; CL-04 should treat the format as provisional.

| kind | n | | classification against N | n |
|---|---|---|---|---|
| recovered-result | 32 | | obtainable from N | 31 |
| open-question | 24 | | established in N | 18 |
| later-book-intention | 16 | | later book | 16 |
| conjecture | 13 | | needs new construction | 13 |
| opportunity | 9 | | genuine opportunity | 10 |
| obligation | 5 | | genuine obligation | 7 |
| limitation | 8 | | conservative extension | 6 |
| amendment-proposal | 3 | | uncertain placement | 6 |
| counterexample | 1 | | possible deficiency in N | 2 |
| | | | superseded / unnecessary | 2 |

Status: 55 partially resolved, 38 open, 8 resolved by this recovery, 6 deferred, 4 resolved in N.
The seven records classified as genuine obligations are all Owner-originated (G9R-A-19, B-01, B-04, B-05, B-09, D-04, E-01); no obligation was created
from an agent's idea. Items with no record (established in N with nothing residual, process-only, superseded) keep a
row and a reason in `evaluation/`.

## 4. Intended later books

`HISTORICAL_BOOK_ARCHITECTURE.md`: summary, chronology table (ten versions, 2026-10 to 2026-11-19), per-book intended
subjects, evaluation against N, and the origin of queue items 1–26.

## 5. Lean

New mathematics over N, in `lean/Gen9Recovery/` (imports N; N is never written). Build:
`. scripts/env.sh && scripts/provision-session.sh --full && RESEARCH/gen9-recovery/lean/build.sh --axioms`.
Result (`evidence/LEAN_BUILD_AND_AUDIT.log`): 14/14 modules compile; **249 constants, 166 theorems; axioms only
`propext`, `Classical.choice`, `Quot.sound`; no `sorry`** (the audit fails on `sorryAx`). N's oleans were restored from
the verified runtime cache, not re-checked by the kernel in this session. `--full` is needed because three modules
import Mathlib files outside N's closure.

| module | recovers | main results |
|---|---|---|
| `Statuses` | the Gen 9 four statuses | they are N's answer field of a yes/no question (`entailed_iff`, `mixed_iff`, `statuses_eq_of_field_eq`); `DeterminesOn` is `Observation.Resolves` |
| `Introduction` | 1March10 regularity and no-information laws | hold for every answer type from two field laws; yes/no questions suffice and the `Extends` premise is derivable (`polar_fields_eq_iff_image`, `statuses_iff_image`); relational form and composition (`fields_eq_iff_img`, `img_comp`) |
| `EvidenceSupports` | 1March06 minimal sufficient records | resolving observation sets are N supports on answer-separated pairs (`resolves_iff_excludes`, `exists_minimal_resolving`) |
| `FiniteSupport` | Owner directive, finite support | `finite_support_of_finite_rivals` over N catalogues |
| `NecessaryObservations` | planning lead (000/110/101) | irredundant ⇔ a separating witness per observation ⇔ inclusion-minimal; minimal ≠ minimum |
| `RepeatedChanges` | planning lead (four-state cycle) | sufficiency along command sequences ⇔ refining indistinguishability; N's `Respects` suffices; the cycle |
| `FiniteViews` | planning lead (parity triple, eventually-false) | `rejoin` is a closure operator; finite views do not recover a non-closed family |
| `Matchings` | queue items 16, 19 | traced pair warranted with the matching open; pooling invents a matching unless the family is cut out by a relation (`pooled_within`, `Rotations.pooled_invents`) |
| `Discrimination` | queue item 28(b) | a record through an observation is all-or-none on the family ⇔ the observation is constant there |
| `KnowledgeDeterioration` | queue item 25 | breach chance rises while entropy rises then falls (`entropy_rises_below_half`, `entropy_falls_above_half`); the answer field alone cannot see it |
| `PortSummary` | Book II draft 6.3 | reach factors through port summaries (Mathlib only, not over N's definitions) |
| `Transfer` | 2March05/07 correspondences; lifting | field transfer along a relation; readability as cofibre constancy; entry-to-exit premise sufficient for lifting, strictly weaker than fibre reach |
| `Correspondences` | coverage rows B1-R30, R32, B2-R39 | single-family commuting-reading criterion; readability along composites; coarse exclusion ⇒ fine exclusion |
| `LaterBooks` | Book IV outline, planning leads | ATMS label members are N supports; hold/slip theorem for port relations over an ordered ring (not over N) |

Historical verification: the complete final Gen 9 Lean state (pinned Cascade 3.0.0 + Books I–II candidate through
2March08 + Orders + Distinctions r1 + probes; 58 modules) was rebuilt under the pinned toolchain: all compile, 1,943
theorems, standard axioms only (`evidence/GEN9_FINAL_TREE_BUILD.log`). That is a compile check of unaccepted
candidates, not an acceptance.

Not formalized, with the obstruction recorded in the relevant record: the compactness form of finite support
(G9R-B-04); transport of forced/possible pairs to N's presentations (G9R-A-02, argued only); a part law between
"point" and "open" (G9R-A-20, needs a construct N lacks); every Book IV statement with existence of operating points
(needs an ordered field, not ℤ); Moore-type depth bounds for `RepeatedChanges`.

## 6. Relationships between Gen 9 and adopted Cascade

1. **The status calculus is the yes/no case of N's answer field** (proved). Most Gen 9 Book I theorems then become
   corollaries of four field laws; a whole Gen 9 chapter (minimal sufficient records) becomes three corollaries of
   N's support theory.
2. **Gen 9's `Extends` / `CoversOld` are literally N's restricting / conservative acts** (`Cascade.Supply`). The Gen 9
   necessity proof sharpens N: two-valued questions already suffice.
3. **N answers questions Gen 9 left open**: exact coarse-to-fine lifting (`Cascade.Relational.zoom_exact_iff`); the
   interface summary Gen 9 could not build (`Cascade.Excursion`); composition of correspondences
   (`Organization.Grain`, a module no book chapter cites); presence versus attribution, through report policies;
   the X-04 interface-incidence trigger, which is N's profile criterion.
4. **N's occurrence structures (ordered ends) are an unexamined candidate for the sidedness that the last Gen 9 draw
   said adjacency needs** (G9R-C-19). Gen 9 had no occurrence layer; N defines no adjacency.
5. **Will's last Book III formulation is expressible as an N expansion**, and N's conservativity and rectangularity
   theorems then decide two of his own separating questions. This is the evaluator's reading, not his (G9R-D-07).
6. **Gen 9 evidence bears on N's stated limits**: unlisted bearers, the uneven surfacing of the exhaustiveness
   premise, the totalisation of non-denoting names, no declaration between "point" and "open", and the Book II §4.1
   matching text (verified: the prose says injective, the definition is bijective, Hall's theorem is a third thing).
   See `proposals/`.

## 7. Obstructions and recommendations

1. **Ask the Owner what "operation `K`" is** (G9R-E-01). Candidates found: the question kernel of the inherited
   Book I draft, Definition 2.1 (`commissions/1March01/basis/BOOK_I_Records.md:70`), which no Gen 9 search cited;
   reading at a key level (`Cascade.Determination.readAt`); or a definition in packets that are not in the folder.
   The intake holds the Governor's paraphrase, not his words.
2. **Supply the missing sources** if they matter: MathTest10–14, 1March02/05, the queue packets, the Fable Book III
   draft, N's carried-forward registers. Their absence limits attribution of queue items 1–26.
3. **Integrate the staged records when CL-04 delivers the register**; reconcile against N's own `OBLIGATIONS.md`,
   which this recovery could not read.
4. **Adjudicate the possible N deficiencies**; two can be tested on N inputs first (G9R-C-17 non-denoting names,
   G9R-A-06 scope report on junction declarations). Neither was run.
5. **Before Book III**: the adjacency/connection question is still open and the Owner's last instruction puts it first;
   the cheapest next discriminators are N's occurrence incidence (G9R-C-19) and the profile-criterion test per case
   (G9R-E-14).
6. **Independent review has not happened.** The evaluations are single-pass by one investigator each; the Lean is
   machine-checked, the correspondences between Gen 9 and N definitions mostly are not (each record says which).

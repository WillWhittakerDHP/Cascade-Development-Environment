# Research Register — migration receipt

One-time record of how `records/` was populated. **Not** a second living list: the records are the working register
and Git history is its log. Phase 1 (CL-04, 2026-12-01) was a partial recovery. Phase 2 (CL-05, 2026-12-02) imported
the three principal originals the Owner then supplied. Phase 3 (CL-05, 2026-12-02) recovered every entry that phase 2
left unmatched, from four further archives the Owner supplied, and checked each against Version N's actual Lean.
Phase 4 (CL-05, 2026-12-02) reconciled the last four originals, recovered by ChatGPT's review of PR #6: the Book II
docket (`OPEN_QUESTIONS`), the formal obligations (FO), the later-book obligations (LBO), and Gen 9 intake revision 16.
Nothing here retires, resolves or narrows an item because a source was missing. Every `resolved` status names the
Version N declaration, or the kernel-checked research proof, that discharges it.

## 1. Sources

| source | identity | used |
|---|---|---|
| N return `DETACHED/LIVE_MATHEMATICS.md` | sha256 `914122ae01256f5fa6589a6321d3d5c2e70a74c3631123b898c4870ae542d973` (N return `d9b142fa…2be1`) | phase 2: all 38 rows of §3 |
| N return `DETACHED/OBLIGATIONS.md` | sha256 `b62cc07518368cdba388ec6060f51b2fc6c0169024c54610dd1c5362149d1433` (same return) | phase 2: all 27 entries |
| Book III pre-Phase-A `OPPORTUNITIES_AND_OBLIGATIONS.md` | sha256 `7cfe5b1c5a9dc51ebf51e5e1af1a72a172cae8d5da7381eadc53a794019d100a` | phase 2: all 46 questions; its source coverage ledger (503 table rows) for the unmatched analysis |
| N native `BOOK/technical/09_limits_and_open_questions.md` §9.3–9.4 | archive `023f045e…5e91`, native manifest `554151c1…`; file `89a5894c…02c5` | phase 1: 18 + 1 records |
| N closeout findings (F1, C1–C5) | CL-04 packet copy, sha256 `f0a21b9e…3c38` | phase 1: 6 records |
| CL-01/02 `CascadeLab/docs/MATH_RETURN.md` (O-1…O-4), T2 brief, `research/gen9-recovery` `2cd287f62f22` | Lab 1.0.0; repository | phase 1: 6 records |
| Foundation Register v6, `REGISTER/FOUNDATION_REGISTER.json` / `.md` | Book I final stabilization return, archive `f2354e6a…49ef7`; JSON `4ed84d11…6a87`, MD `8a287f48…6b22`. The Book II Phase A preparation copy (archive `2619add8…71a3`) is identical for every entry used | phase 3: the 47 §4 obligations and the §9 paper arguments |
| Second Assembly `DETACHED/OPEN_MATHEMATICS.md` | return archive `aca8a772…f235`; file `efd01faa…cbf4` | phase 3: docket items 1, 3, 3a, 3b, 4, 9, 9a, 13, 15a, 15b |
| Version M `DETACHED/VERIFICATION/MIGRATION.md` §3 | return archive `0c8716de…ac0b`; file `4ff42f4f…dffed` | phase 3: the third-assembly → live mapping (`L-…`) |
| Gen 9 Hypothesis Intake, revision 15 | sha256 `2b83184f…7cf1`, in the Owner's Gen 9 folder (`commissions/Repeal_Checkpoints_Definitions01/basis/`) | phase 3: entries H, I, J, R (superseded by revision 16) |
| Gen 9 Hypothesis Intake, **revision 16** (the revision Book III cites) | sha256 `4435fccb342ad9cfd9ed7b4a3e3da7953b2dbd81f29e265b10c7ffaa6cb7094f` | phase 4: H, I, J are identical to revision 15; R corrected |
| `OPEN_QUESTIONS.md`, Book II docket after Commission 01, 2026-11-24 (N's "OQ") | sha256 `862e568f0b040db9cf7c98fef01b277b7c1ab2a69d479e9860d79b8b1afac71d` | phase 4: Q23, plus the residues of Q05, Q13 and Q22 |
| `01_FORMAL_OBLIGATIONS.md` (N's "FO") | sha256 `2556cc15c983ddd32e940ffd3884f6fd64bd79c5f5436939961490de666d3b20` | phase 4: 19 IDs |
| `Later_Book_Obligations.md`, 21 November 2026 (N's "LBO") | sha256 `7dc67680df7470657742aaa6a7923a9ad30c82440baebaf6c27107e6dde5f4bd` | phase 4: 18 IDs |

The three phase-2 originals were supplied by the Owner (`CL04_Register_Sources.zip`). They are **not** in public Git:
they contain case-draw detail. Byte-identical copies are in the Owner's restricted Drive store, folder
"Cascade Protected Ledger Store (restricted)" → "Register originals (CL-05, 2026-12-02)" (sizes 15 118 / 37 023 /
189 733 bytes, matching the digests above). Every record cites its row by these digests.

## 2. Protected detail kept out of the records

Public records carry each row's mathematics: the question or contract, residuals, next steps, discriminators,
source IDs and Lean anchors. Removed, and replaced by `[restricted: …]` or `a case draw [restricted]`:
- case-draw identifiers (the `…-CASES-E…` labels) and the draw write-up paths;
- per-draw outcomes and counts (questions, replies, mismatches, over-marks) and quoted wording from case records;
- the evidence lists of the 46 Book III questions ("Evidence and scope"), which are not copied at all (they mix Lean
  anchors with draw outcomes); each record points to the original instead.

Where a removed sentence also stated mathematics, the mathematics was kept or restated generically (SOURCE-SPLIT;
CELL-SCOPE residuals (a)–(c) are intact). PA-F01 states the frozen recorder claim at the level of the Book III question
and carries a protected-ledger note; D1/D2/D3 appear only as names already public in `ledger/README.md`. A scan of
all records for draw labels, write-up paths, counts and quoted record wording finds none.

## 3. CL-05 phase 2 mapping (141 records)

| source rows | records | relation |
|---|---|---|
| N live §3: B1–B2, P1, P1′, P1″, P2–P4, E1–E5, I1–I5, V1, X1–X4, S1–S6, C1–C4, O1–O5 (38) | `R-20261202-n-live-*` (37) + `R-20261201-correlated-supply-without-listing` (S2, updated) | one-to-one; alias `N:LIVE_MATHEMATICS:<id>`; kinds F/X → obligation, Q → idea, O → opportunity; all `open` |
| N obligations (27) | `R-20261202-n-obl-*` (23) + `R-20261201-n-obl-{state,time,persist,obs}` (updated) | one-to-one; alias `N:OBLIGATIONS:<id>`; F/X → obligation, Q → idea; all `open` (several are met at a stated scope with an open residual; the body says which) |
| Book III PA-A01 … PA-G05 (46) | `R-20261202-b3-pa-*` | one-to-one; alias `BookIII:<PA-id>`; all `obligation` (each states a remaining obligation); standing open/partial/pending → `open` (standing kept in the body), downstream (6) → `deferred`; "Depends on" → `requires` |
| N §9.3–9.4, closeout, MATH_RETURN, gen9 (phase 1) | 30 `R-20261201-*` records other than the five above | unchanged in substance; links added |

**Reconciled against the 35 phase-1 records.**
- Replaced their one-line intake summaries with the original rows, keeping IDs and aliases: STATE, TIME, PERSIST, OBS, S2.
- `R-20261201-n-oq-edge-element-meaning`: ORG-EDGE is now readable. It is the *contract* (a member-level reading must be
  supplied as a lift with a proof); §9.4.3 is the *open question* (is a uniform element-level reading adequate?).
  They are distinct, so the records are linked, not merged. The unverified identity note was removed.
- `E3` (beyond implication constraints) is its own record, linked to S2. It is not merged.
- No phase-1 record turned out to duplicate an original row, so none was retired. Close pairs are linked `related`.
  Examples: closeout C1–C5 ↔ CELL-SCOPE and P1″; per-report retraction ↔ PA-E02; distinct bearers ↔ PA-A01 and PERSIST;
  kernel checker ↔ S6; admission cost ↔ C3.
- Same short IDs in different sources stay distinct through qualified aliases: live `C1`–`C4` versus closeout `C1`–`C5`;
  live `O1`–`O5` versus MATH_RETURN `O-1`–`O-4`.
- 134 typed links in total: `requires` from Book III dependencies; `related` where both sources state the connection,
  or where the topic is plainly shared. Third-assembly IDs cited by N OBLIGATIONS (`L-A1`, `L-A2`, `L-E1`, `L-E2`)
  are linked by content to S1, S2, X2 and X3. That mapping table (Version M return, `MIGRATION.md` §3) was not supplied,
  so the correspondence is not asserted as identity.

Counts after phase 2: 141 records. After phase 3: **178 records**. By kind: 52 idea, 25 opportunity, 101 obligation.
By status at the phase 3 return: 153 open, 13 deferred, 11 resolved, 1 retired. It had 194 typed links. Section 7 gives the combined total.

## 4. Not imported as records (closed or historical)

- N live §1–§2: twelve items that Versions N and M settled. They are history, not live work; they remain in the original.
- N live §3's pointer paragraph on case draws. It is case administration, and its items are entered elsewhere (P1, P1′,
  P1″ and the obligations).
- N obligations §3: the one-time reconciliation table of older identifiers (FO, LBO, FR OPP-01…14, OQ). Each live residue
  is carried by the obligation it names. Its single unhomed residue is listed in §5.
- Book III coverage-ledger rows closed at their source: discharged, discarded, superseded, provided, satisfied, removed
  at source, historical or a standing practice (e.g. FR OPP-06, OPP-13, CP-4, X-3, SI-9/member-cap, INT-2, I-01, I-02,
  B1, B2, H-II, and the §2.10 "native/satisfied/dropped" rows). The ledger's 34 parent rows and 67 open children all
  reach PA questions, and all 46 questions are reached.
- Phase 1 omissions still stand: D1 (review material), the closeout nit, and Lab engineering items (the docket).

## 5. Phase 3: the entries phase 2 left unmatched, each settled

Each entry was read in its original and then checked against Version N's source. An entry whose subject N now proves
is `resolved`, citing the N declaration. A limitation of a stabilization-era route is recorded as that route's
**condition of use**, or as an opportunity, never as a fresh obligation on the books. Live residues are linked to
their successors. Every original ID is a qualified alias, so `research-register.py show FR:OP-3` (for example) finds its
record. Check: all 95 targets (47 + 2 + 10 + 4 + 1 + 31) resolve to a record.

**Foundation Register, 47 obligations → 26 records** (alias `FR:<id>`):

| original IDs | record | standing in Version N |
|---|---|---|
| QP-5, SR-5, R3, PUB-1, PUB-4, PUB-6, PUB-7, OP-2, OP-7, OP-6.b, SUM-2, R9, R9-E | `fr-counted-direct-path-conditions` | **conditions of use** of the counted direct-path bound (relative to annotations, word size, uncounted general route, 62-variable masks, unmeasured fields never 0); live umbrella COST, residual X3 |
| B3 | alias on N obligation **COST** | the original of COST (N §3: B3 → COST) |
| SR-1 | alias on N obligation **ORG-SUFFICIENCY** | that contract restricted to supply-kind reductions; `Cascade.Family.field_view` active |
| ADM-3 | alias on `n-oq-admission-cost` (N §9.4.17) | same gap: `checkWF` is exponential on DAGs; the polynomial `wfC` is proved equal but not used by the core |
| PUB-2 (+ docket 9a) | `fr-fast-organization-check` | open; refines §9.4.17 |
| OP-1.a, OP-1.c, OP-1.d, OP-1.e, SR-12 | `fr-direct-path-class-extensions` | opportunities. Outside the class N answers exactly through the general route, so these are not correctness gaps |
| SR-4, OP-1.b | `fr-settlement-by-inference` | open |
| OP-1.f | `fr-class-check-completeness` | open (only `Ops.classB_sound` is proved) |
| OP-6.a, OP-6.c | `fr-direct-path-plan-quality` | open |
| OP-3 | `fr-redundant-route-removal` | refuted as stated; the residual idea is kept |
| OP-4, SUM-3, CP-3 | `fr-route-summaries-composition` | open (`glue_interval` has an unchecked premise; no `glue`) |
| SUM-1 | `fr-summary-round-cap` | open |
| OP-5 | `fr-conditional-bidirectionality` | obligation of a supplying book |
| SR-11, OP-8.a | `fr-hierarchy-reduction` | open |
| SR-3 | `fr-conjoining-hyperedge-supply` | open |
| SR-6 | `fr-narrow-frontier-links` | open |
| QP-9 | `fr-add-participant-operation` | open; linked to Gen 9 R |
| SR-8 | `fr-pre-grounding-reduction` | **resolved** by `Inquiry.closureRun_sound` (polar, acyclic) |
| XW-1 | `fr-configuration-membership-atom` | **resolved** (`member` atom; `Spec.root_meaning_empty_iff`, `root_const_not_member`) |
| XW-3 | `fr-separator-message-passing` | **resolved** for tree-structured listed families (`Cascade.TreeFamily.Tree.separator_at`, `eval_local_at`); residual live I4 |
| XW-4 | `fr-input-renaming-theorem` | **resolved by a new Lean proof** (see below) |
| XW-7 | `fr-incomponent-collapse` | open (`inComponent_coarsen` still requires partitioning) |
| CP-5 | `fr-forward-reaches` | deferred (no consumer) |
| SI-2 | `fr-standin-applicability` | open (`Cascade.Standin.Outcome` has no inapplicable or malformed case) |
| SI-4 | `fr-listed-organization-guards` | open (`Cascade.Alternatives.runF`: `k` passed with the call; per-alternative budget) |
| SI-9 | `fr-capped-families` | open (conjecture; executed only) |

**Paper arguments (§9).** CP-5 and XW-4 are as above. FORM-9 and X-4 → `fr-least-length-summaries`, **retired**:
the stabilization discarded the proposal, and the live question is necessary reuse conditions (N §9.4.6).

**Second Assembly docket** (alias `SecondAssembly:docket-<n>`). Each of the seven earlier "probable" correspondences was
confirmed or rejected against N's Lean:

| item | verdict | record |
|---|---|---|
| 1 parametric procedures over atom suppliers | the **probable match S1/S5 is rejected as an identity**. N provides docket 1 itself (`Organization.Supplier`, `Cascade.Org.decider_decides`, `semanticAnswer_tabulate`); S1 and S5 are its successors | `sa-certified-atom-supplier` (resolved) |
| 3 polynomial classes beyond polarity | **confirmed for E3 as the residual, rejected for E4**. N carries out the docket's next step (`Language.Implication`, `Horn`, `crossing_no_decider`); E4 asks a different question | `sa-polynomial-classes-beyond-polarity` (resolved) |
| 3a converse preservation | **confirmed identical to E1**; still unproved (`Canonical.lean` header) | alias on live E1 |
| 3b one source for two-search and extremal decision | resolved natively: `Cascade.Bracket`, with both principles proved from it | `sa-common-source-two-search` |
| 4 bottom half of the sandwich | resolved natively: `Completions.possNo_iff_of_hom` | `sa-sandwich-bottom-homomorphism` |
| 9 instrumented costs | **probable match COST/X3 rejected as an identity**. Assembly costs are still modelled (`ifaceCost_le`, `shareCost_le`), and neither COST nor X3 names them; a distinct open instance under COST | `sa-assembly-route-costs` |
| 9a fast exact organization check | **probable match rejected as an identity**. It is stronger than §9.4.17 (`refines`) and related to C3; it shares a record with PUB-2 | `fr-fast-organization-check` |
| 13 one isomorphism for cells | **confirmed as met** under ORG-CARRIER: `Spec.listedIso` | `sa-one-isomorphism-for-cells` (resolved) |
| 15a product meaning | **confirmed as met**: `Spec.prod_wellFormed_iff`, `Spec.root_meaning` | `sa-product-meaning-every-classification` (resolved) |
| 15b listed versus general cells | resolved natively: `Spec.generalCells` | `sa-listed-versus-general-cells` |

The Book III ledger §2.10 residues of OM-6, OM-10 and N-2 point to dockets 13 (resolved), 9 (open) and 1 (resolved).

**Gen 9 intake** (alias `Gen9:2026-11-19-<letter>`): H → `g9-adjacency-connection-switch`; I → `g9-account-distinction-route`;
J → `g9-reopen-book-i-primitives`; R → `g9-joint-distinctions-participants`. All four are open ideas. Owner hypotheses,
Advisor controls and Owner corrections are kept distinct. Gen 9 terms (account, distinction `K`) are flagged as
needing Version N counterparts before the hypotheses can be stated over N.

**Third-assembly identifiers.** Version M migration §3 is now read, so the content-based links of phase 2 are
confirmed. All 31 `L-…` IDs are aliases on their live rows (`ThirdAssembly:L-A1` → S1, …; `L-C1` → I1; `L-F2` → P1,
with residual P2).

**New Lean.** `RESEARCH/register-recovery/lean` (research tree over Version N; it changes nothing in N). It proves
XW-4 for the whole language: `RegisterRecovery.semanticAnswer_ren`. A simultaneous renaming of candidate referents, the
organization's model and the bearer literals of constraints, laws and the question preserves `semanticAnswer`. The proof
runs via the supplier-generic `semanticAnswerA_ren` and `Org.atoms_ren`. 38 theorems; the axiom audit allows only
`propext`, `Classical.choice` and `Quot.sound`. Build: `. scripts/env.sh && RESEARCH/register-recovery/lean/build.sh --axioms`.

## 6. Unrecoverable at the phase 3 return

The phase 3 gaps (Q23's wording, Gen 9 revision 16, the FO, LBO and OQ originals) were closed by the phase 4 originals; see §8. What still remains is in §9.

## 7. Parallel Gen 9 intake

The public recovery at `cea985d0b9ab17075c0abd266d73eba9daf8d266` staged 111 records in its own format. This intake uses their mathematical observations and the existing CL-04 register at `eb35e88966dec830d664f1e7e58410de6e21605c`. All 111 source IDs are searchable in the register. They have 85 destinations, comprising 80 new records and additions to five earlier records. At the Gen 9 intake return the register contained 115 records. To trace an individual source, use `python3 scripts/research-register.py list --status all --text G9R-C-03` with the desired ID. A source reference preserves the original observation without asserting identity between every claim it discusses.

The historical return is evidence. An open record can identify a residual even when the recovery proves one subclaim. The matching record identifies a concrete discrepancy in the native sources. The K record retires an unsupported Owner assignment on the public evidence. The research question about distinctions, witnesses and records stays open. The architecture entry retains the provisional titles and the conflicting placement of laws.

The recovery's published audit reports 14 modules and 166 theorems with cached Version N imports. The historical 58-module build refers to a larger tree than the published historical subset. Register validation covers record structure and links. Mathematical correspondence review and the ten archives listed as unopened remain outstanding in that return. CL-05 subsequently supplied the three original registers described in §1.

The merged Gen 9 and phase 2 intake at `8ed0298` contained 221 records. All 111 staged Gen 9 IDs retain their destinations. All 38 N live-mathematics aliases, 27 N obligation aliases and 46 Book III question aliases retain theirs. For STATE, TIME and PERSIST, the original N row gives the obligation and the Gen 9 passage gives an independently sourced question or proposed test. The distinct-bearers record retains both its Gen 9 test and its N and Book III links. A recovered proposal can motivate a test while the obligation stays open.

Together with the 37 new records from phase 3, the register now contains 258 records. Use `python3 scripts/research-register.py list --status all` for the current inventory.

## 8. Phase 4: the last four originals

**Formal and later-book obligations (FO, LBO).** All 37 IDs are now qualified aliases on the N obligation that carries
each contract, following N's §3 table. Every placement was checked against the original:

| FO | LBO | record |
|---|---|---|
| O2.1 … O2.5 | O2-01 … O2-05 | ORG-CARRIER, ORG-PARTICIPATION, ORG-EDGE, ORG-SUFFICIENCY, ORG-VARYING |
| B4 | — | ORG-VARYING (closed candidate lists and denotation ⇒ existence remain conventions) |
| — | OC-03 | ORG-SUFFICIENCY (N's table does not place OC-03 individually; its content is this contract) |
| OS, OT, OL, OP | OS-01, OS-02, OL-01, OP-01, OP-02 | STATE, TIME, LOC, LAW |
| OM.1–OM.3, OM.4 | OM-01–OM-03, OM-04 | OBS; SUPPLY |
| OC.1, B3 + OC.2, OC.3 | OC-01, OC-02, OC-04 | ROUTES, COST, CASES |
| CONS | — | CONS |

Two originals carry conditions that N's condensed contracts do not state, and these are now appended to the receiving
records. **OP-02:** a question-sufficient region per law class, including cross-boundary dependencies, or else a
restricted fragment (added to LAW). **OM-03:** a stated objective or partial order of improvements, and discrimination
for bounded `which` questions (added to OBS). Book III's ledger routes the same IDs to its questions, which carry the
research side. Closed, with no record: FO B1 (superseded) and B2 (met by the audit); LBO I-01 (superseded) and I-02 (a
standing practice); the reopening triggers (FO §6, LBO §VII), none of them triggered per N, held by Book III PA-F03.

**Book II docket (OQ).** N's §3 table supersedes Q01–Q24 as a docket, carrying residues for Q05, Q22 and Q23. The
original statuses confirm those three, plus one residue the table does not name:
- **Q23**, now recovered. "Interface incidence remains a rival (2M09); the symmetry obstruction is scoped to one
  organization's automorphisms and its chosen representation. Neither is carried." Each residue already has a live
  record from the merged Gen 9 intake: interface incidence is `R-20261201-interface-adequacy` (G9R-E-14), the 2March08
  obstruction is `R-20261201-symmetry-obstruction` (G9R-C-18, with its 2March09 single-organization scope correction).
  Both now cite OQ Q23. The Q23 record keeps the docket alias and is retired as a redirect, so no third copy is created.
  Neither residue is carried in Version N. N treats `Organization.Incidence` and `Organization.Occurrence` generally;
  it has isomorphism invariance (`Cascade.Language.Iso.answer_eq`) but states no automorphism obstruction.
- **Q05** (adjacency representation unaddressed) → alias on ORG-EDGE, linked to LOC, the hyperedge record and Gen 9 H.
- **Q22** (several organizations sharing candidates, unaddressed) → alias on ROLE, linked to Gen 9 R.
- **Q13** (open organization, unaddressed at the Harel level) → alias on ORG-VARYING. N's table does not name it; its
  residue matches that contract's "no native carrier for varying σ/π".

The other twenty questions ("beginning of an answer" or "answered") stand as N superseded them; they were not
re-verified one by one.

**Gen 9 intake revision 16.** H, I and J are byte-identical to revision 15. **R differs.** Revision 16 withdraws the
revision-15 "Owner correction" about an established operation `K` as a Governor error falsely attributed to the Owner,
and states that no identity between `Distinction σ ρ` (= `σ → ρ`), `K_r`, `Records.Qualification` and `Selection` is
established. The R record repeated the misattribution and is corrected; all four records now cite revision 16.

**Research Lean build.** `RESEARCH/register-recovery/lean/build.sh --axioms` had two faults. It printed a failed
audit but exited 0, and it audited a committed `Audit.lean` that was never regenerated, so a module added to
`MODULES.txt` escaped the audit. It now regenerates the audit from `MODULES.txt` into the output directory on every
run, exits with the audit's nonzero status when it fails (the exit fix was made in parallel as `ebbb5d1`; this
phase adds the regeneration and the status lines), and reports `[ok]`, `[FAIL]` or `[skipped] axiom audit`. Control: a scratch copy
with a planted `theorem planted : False := sorry` module listed in `MODULES.txt`. The old script compiled it, reported
`AUDIT OK` and exited 0. The new one reports `AUDIT FAILED … (RegisterRecovery.planted, sorryAx)` and exits 1. The real
tree was rebuilt into a fresh output directory: both modules `[ok]`; `AUDIT OK` (48 constants, 38 theorems; propext,
Classical.choice, Quot.sound); exit 0. Lean emits deprecation warnings only (`if_neg` → `ite_eq_right`).

**Renaming (G9R-B-18 and FR XW-4).** The Gen 9 record `R-20261201-token-renaming` asks for (i) the family-level
renaming corollary, extended to structural atoms, and (ii) a countermodel. Part (i) is the phase 3 Lean result
(`semanticAnswerA_ren`, `semanticAnswer_ren`). The record now says so and links `fr-input-renaming-theorem`; it stays
open for (ii).

**Counts.** Phase 4 adds no records; the register stays at 258 (one more retired, the Q23 redirect).

## 9. Remaining source limitations

- **Q23's sources.** The Commission 01 inventory §3 and the 2M09 return were not supplied. The obstruction's content
  comes from the Gen 9 recovery's reading of the 2March08/2March09 Lean (G9R-C-18), not from the docket.
- **The remaining docket questions** (Q01–Q04, Q06–Q12, Q14–Q21, Q24) rely on N's statement that they are superseded;
  they were not re-checked individually.
- **The bearer–blob commission (BB, 25 Nov) and the ADD document**, which N's obligations also cite as originals, were
  not supplied. Their rows reach the register only through N and Book III.
- **Provenance:** the four phase-4 originals are identified by digest only, not by a containing commission archive.

# Research Register — migration receipt

One-time record of how `records/` was populated. **Not** a second living list: the records are the working register
and Git history is its log. Phase 1 (CL-04, 2026-12-01) was a partial recovery; phase 2 (CL-05, 2026-12-02) imported
the three principal originals the Owner then supplied. Nothing here retires, resolves or narrows an item because a
source was missing. No item was marked resolved in phases 1–2. Section 6 records the parallel Gen 9 intake and its reconciliation with CL-05; section 7 records the later public-memory reconciliation and its source-qualified historical resolutions.

## 1. Sources

| source | identity | used |
|---|---|---|
| N return `DETACHED/LIVE_MATHEMATICS.md` | sha256 `914122ae01256f5fa6589a6321d3d5c2e70a74c3631123b898c4870ae542d973` (N return `d9b142fa…2be1`) | phase 2: all 38 rows of §3 |
| N return `DETACHED/OBLIGATIONS.md` | sha256 `b62cc07518368cdba388ec6060f51b2fc6c0169024c54610dd1c5362149d1433` (same return) | phase 2: all 27 entries |
| Book III pre-Phase-A `OPPORTUNITIES_AND_OBLIGATIONS.md` | sha256 `7cfe5b1c5a9dc51ebf51e5e1af1a72a172cae8d5da7381eadc53a794019d100a` | phase 2: all 46 questions; its source coverage ledger (503 table rows) for the unmatched analysis |
| N native `BOOK/technical/09_limits_and_open_questions.md` §9.3–9.4 | archive `023f045e…5e91`, native manifest `554151c1…`; file `89a5894c…02c5` | phase 1: 18 + 1 records |
| N closeout findings (F1, C1–C5) | CL-04 packet copy, sha256 `f0a21b9e…3c38` | phase 1: 6 records |
| CL-01/02 `CascadeLab/docs/MATH_RETURN.md` (O-1…O-4), T2 brief, `research/gen9-recovery` `2cd287f62f22` | Lab 1.0.0; repository | phase 1: 6 records |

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

## 3. CL-05 mapping at its return (141 records)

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

At the CL-05 return: 141 records. By kind: 33 idea, 16 opportunity, 92 obligation. By status: 129 open, 12 deferred (F1, C1–C5,
six downstream Book III questions), 0 resolved, 0 retired.

## 4. Not imported at the phase-2 return (closed or historical)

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

## 5. Rows unmatched at the phase-2 return

This section preserves the phase-2 gap report; the later recoveries and current exposure are recorded in section 7. At phase 2, CL-05 could not match these rows in its three originals. A related Gen 9 topic can suggest a comparison. Source identity or mathematical equivalence still needs evidence before moving a row from this list.

| source row(s) | what is known | why unmatched |
|---|---|---|
| Book III ledger §2.2, Foundation Register §4, status `not_provided`: SR-1, SR-3, SR-4, SR-6, SR-8, SR-11, SR-12, OP-1.a–f, OP-2, OP-3, OP-6.a, OP-6.c, OP-8.a, R9, R9-E, SUM-1–3, CP-3, CP-5, XW-1, XW-3, XW-4, XW-7, PUB-2, PUB-4 (31); SI-9 (1) | routed "Outside Book III: Book I execution, cost or stewardship" / "stand-ins" | Book III read these only at table level; the Foundation Register texts were not supplied |
| same, `delivered_in_part`: QP-9, OP-4 | same routing | same |
| same, `condition_of_use`: QP-5, SR-5, OP-5, OP-6.b, OP-7, B3, R3, PUB-1, PUB-6, PUB-7, ADM-3, SI-2, SI-4 (13) | conditions of available Book I uses | same; they are standing caveats rather than open work, but none is recorded |
| ledger §2.4: CP-5 (forward counterpart of `reaches`, unbuilt); XW-4 (input-level bearer renaming theorem); FORM-9 and X-4 (least-length interface summaries) | Book I items | no N row covers them |
| ledger §2.9 (Books I–II library open docket): 3b (one source for the two-search principle and extremal decision); 4 (the bottom half of the sandwich as a homomorphism); 15b (listed versus general cells, as an equation) | Book I/II | no N row covers them |
| ledger §2.16 (Gen 9 hypothesis intake): H (adjacency, connection and a converting feature, apart from the "ordered switch" reading, which PA-C06 holds); I (four account/distinction/route formulations); J (Book II may reopen Book I primitives); R (distinctions in joint organization and disclosed participants) | Book I/II | routed outside Book III with no row |
| N obligations §3: OQ Q23 (interface incidence), "residue Q" | occurrences now native | the table gives no destination |

**Probable matches, by content only.** These are not asserted as identities and not linked. Confirm or reject each before relying on it:
- ledger §2.9 docket 1 (parametric procedures over atom suppliers) → live S1 or S5;
- docket 3 (polynomial classes beyond polarity) → live E3 or E4;
- docket 3a (converse preservation theorem) → live E1;
- docket 9 (instrumented costs) → COST or live X3;
- docket 9a (fast exact table-based organization check) → `n-oq-admission-cost` or live C3;
- docket 13 (one isomorphism for cells) and 15a (product meaning) → ORG-CARRIER, which reports both as met (`Spec.listedIso`, `Spec.prod_wellFormed_iff`);
- the ledger §2.10 residues of OM-6, OM-10 and N-2 point to dockets 13, 9 and 1 above.

**Matched through N's own table:** FR OPP-05 and OPP-14 → REUSE; OPP-07, OPP-08 and OPP-12 → COST (OPP-12 also → ROUTES). The
Book III ledger routes these outside Book III; the records now cite that routing.

**Unmapped third-assembly ID:** `L-C1` (cited for OPP-02, gated assembly). Book III homes OPP-02 in PA-B03.

**Older originals not supplied:** FO, LBO, FR, OQ, BB, ADD and the Version M return. Their live residues reach the
register through N and Book III rows. Rows of theirs that neither carried are invisible to this receipt.

## 6. Gen 9 intake and the combined register

The public recovery at `cea985d0b9ab17075c0abd266d73eba9daf8d266` staged 111 records in its own format. This intake uses their mathematical observations and the existing CL-04 register at `eb35e88966dec830d664f1e7e58410de6e21605c`. All 111 source IDs are searchable in the register. They have 85 destinations, comprising 80 new records and additions to five earlier records. At the Gen 9 intake return the register contained 115 records. To trace an individual source, use `python3 scripts/research-register.py list --status all --text G9R-C-03` with the desired ID. A source reference preserves the original observation without asserting identity between every claim it discusses.

The historical return is evidence. An open record can identify a residual even when the recovery proves one subclaim. The matching record identifies a concrete discrepancy in the native sources. The K record retires an unsupported Owner assignment on the public evidence. The research question about distinctions, witnesses and records stays open. The architecture entry retains the provisional titles and the conflicting placement of laws.

The recovery's published audit reports 14 modules and 166 theorems with cached Version N imports. The historical 58-module build refers to a larger tree than the published historical subset. Register validation covers record structure and links. Mathematical correspondence review and the ten archives listed as unopened remain outstanding in that return. CL-05 subsequently supplied the three original registers described in §1.

At the combined intake return, the register contained 221 records. All 111 staged Gen 9 IDs retain their destinations. All 38 N live-mathematics aliases, 27 N obligation aliases and 46 Book III question aliases retain theirs. For STATE, TIME and PERSIST, the original N row gives the obligation and the Gen 9 passage gives an independently sourced question or proposed test. The distinct-bearers record retains both its Gen 9 test and its N and Book III links. A recovered proposal can motivate a test while the obligation stays open.

## 7. Reconciliation of the public research memory

On December 2, 2026, the register was reconciled from `main` at `fc1451f6abf436d397178a66ee7686dedc6950cc` and the B3-A03 handoff at `e0ef129380630292ab5f72163cc8bba8048bc5bc`. They shared 224 record paths but differed in the current Book III evidence. The handoff's reviewed B3-A02/B3-A03 refinements were retained, including the broad bearer and state hypotheses, the successful anchor rival, and the limits of native invisibility, support summaries and role separation. PA-E02 now describes its second support as source-labelled, not established independent evidence.

Three published returns held records absent from both starting trees:

| Recovery source | Material reconciled into the same register | Standing retained |
| --- | --- | --- |
| [CL-05 phases 3–4, PR6 at `aba3ab3`](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/aba3ab3de51e8530b5d931f64f941f01a23e64be/RESEARCH/MIGRATION.md) | 37 additional records; historical aliases and consequential conditions added to existing records | Original-N resolutions keep their demonstrated scope and residuals. The input-renaming proof remains a provisional, source-reported research result. |
| [Gen 9 coverage, PR7 at `1c8cc4a`](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/1c8cc4acdbfe6d76b01153f3d2d5f59a92554c7d/RESEARCH/gen9-coverage/COVERAGE.md) | 12 additional records and the material refinements to existing records | Recovered attributions and inherited results remain source-qualified. Lean checks are reported by that return, not rerun by this documentation reconciliation. |
| [Stage composition, PR11 at `3bfa883`](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/3bfa883183bfeaffa834bfd9d786cd35e542da75/RESEARCH/records/R-20261202-b3-stage-composition.md) | Will's cyclic/acyclic, multi-step, missing-step and unknown-beginning questions | The order of state and stage inquiry remains open. The earlier Book III hold is historical. |

The reconciled snapshot has 274 records. Existing IDs and source anchors were reused. Newer native repairs and B3-A01/A02/A03 evidence were not replaced by older branch snapshots. In particular, the source-qualified history of rejected state formulations does not veto Will's current foundation hypothesis; a retained key's sufficiency does not define every possible state theory. The recovered Q23 redirect keeps both interface incidence and the symmetry obstruction live in their existing records.

Two proposed tests were clarified during reconciliation. Pairing sufficient keys on one common family preserves the pair of answers; the open combination question concerns differing contexts or admissible families. The preparation's stage-persistence theorem needs nonempty linearly ordered stages and forward-persistent links; ordering occasions alone does not exclude recurrent states.

During this reconciliation, [B3-A03 returned in PR20 at `3249e60`](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/3249e6089cd673153286d4f22c29ca9b22ca4c83/COMMISSIONS/B3-A03/identity/README.md). Its five proposed changes to co-reference, token merge, PA-A01, bearer foundations and intended/observed attribution were exposed as **newly returned and awaiting mathematical review**, with immutable links to the received proposals. The reviewed A02 limits and later maintenance remain intact. No lifecycle status changed, no proposed discharge was accepted, and no new record was needed; the total remains 274.

No provisional Lean, runtime code, source archive or mathematical adoption was imported with these record changes. Evidence links for provisional commissions and recovery proof trees use immutable public commits so they work from `main` as well as the research handoff. The historical receipts above remain the detailed mapping evidence; their old record totals and work holds describe their own returns. Outstanding source limitations in those receipts, including unavailable inherited Lean, qualified consumer-source standing and originals identified only by digest, remain qualifications on the corresponding records.

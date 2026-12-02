# Research Register — initial migration receipt (CL-04, 2026-12-01)

One-time record of how `records/` was first populated. **Not** a second living list: after acceptance, the records
are the working register and Git history is its log. This intake is a **partial recovery**: the principal original
registers were not available to CL-04 (§3). Nothing below retires, resolves or narrows an item because its source
was missing.

## 1. Sources

| source | identity | available? | used for |
|---|---|---|---|
| N native `BOOK/technical/09_limits_and_open_questions.md` §9.3–9.4 | inside archive `023f045e…5e91`, native manifest `554151c1…`; file sha256 `89a5894c…02c5` | **yes** (exact) | 18 open questions + 1 "not established" item |
| N closeout `FINDINGS_FOR_ADJUDICATION.md` (F1, C1–C5, D1, nit) | CL-04 packet copy `INPUTS/N_CLOSEOUT_FINDINGS.md` sha256 `f0a21b9e…3c38`; closeout archive identity not supplied | copy only | F1, C1–C5 |
| CL-01/CL-02 `MATH_RETURN.md` (O-1…O-4) | `CascadeLab/docs/MATH_RETURN.md`, Lab 1.0.0 (manifest `4789a058…`), commit `7947b53` | **yes** | O-1 (= F1), O-2, O-3 (split T2/T3), O-4 |
| Lab `EXTENSION_DOCKET.md` | same Lab | yes | cross-reference only (X-9 ↔ O-2); engineering items stay in the docket |
| T2 frozen brief | `CascadeLab/INVESTIGATIONS/briefs/T2_BookII.md` | yes | citations of `ORG-EDGE`, `S2`, `E3` |
| HISTORICAL_INHERITANCE_AND_FRONTIER (intake guide) | CL-04 packet, sha256 `4d73dcea…d50b` | yes (a guide, not the register) | one-line descriptions of N obligations STATE, TIME, PERSIST, OBS; group map PA-A…G |
| `research/gen9-recovery` branch | commit `2cd287f62f22` (unreviewed, unadopted) | yes | one opportunity record |
| **N return `DETACHED/LIVE_MATHEMATICS.md`** (= closeout `BOOK_III_CARRY_FORWARD/LIVE_MATHEMATICS.md`, byte-identical per closeout) | identity in the N return `d9b142fa…2be1` | **NO** | — |
| **N return `DETACHED/OBLIGATIONS.md`** (same) | same | **NO** | — |
| **Book III pre-Phase-A `OPPORTUNITIES_AND_OBLIGATIONS.md`** (46 questions; 34 parent rows, 67 obligation children; PA-F04 unexamined ranges) and its packet (544 files) | not supplied to CL-04 | **NO** | — |
| Book II recovery / OPP dockets and dispositions; Book I Phase L outstanding OPP; Phase B returns (Third/Second Assembly, M, N) | not supplied (CL-03 handoff §3 lists them as missing) | **NO** | — |

Searched without finding them: this repository (all branches), the CL-04 packet, the Owner's Google Drive (nothing
Cascade-related after August 2026), and the Owner's Mac `~/Downloads` and `~/Documents` (granted read-only for this
search; only runtime assets and a pre-Gen7 archive are there).

## 2. Source-row → record mapping (35 records)

| source rows | record(s) | relation |
|---|---|---|
| N §9.4 items 1–18 | `R-20261201-n-oq-*` (18), alias `N:tech09:9.4.<n>` | one-to-one; kinds assigned on the stated content (7 idea, 9 opportunity, 2 obligation), all `open` |
| N §9.3 "One universal representation" | `R-20261201-n-universal-representation` | one-to-one. The other §9.3 items are covered by records above (settlement/progress/reuse: 9.4.6–8) or are standing limits stated in the guides (truth of supplied interpretations, empirical adequacy, type membership of equipment, determined answers on demand, unformalized hardness) — not separate records |
| intake: N obligations STATE, TIME, PERSIST, OBS | `R-20261201-n-obl-{state,time,persist,obs}`, alias `N:OBLIGATIONS:<NAME>` | one-to-one, **partial source** (one-line description only; marked in each record) |
| closeout F1 + MATH_RETURN O-1 | `R-20261201-n-f1-pycache-manifest` | many-to-one (same property; closeout and CL-02 say so); `deferred` to the N repair |
| closeout C1, C2, C3, C4, C5 | `R-20261201-n-c{1..5}-*` | one-to-one; `deferred` to the N repair |
| MATH_RETURN O-2 + docket X-9 | `R-20261201-kernel-ask-checker` | many-to-one |
| MATH_RETURN O-3 | `R-20261201-t3-rival-log-semantics`, `R-20261201-matching-encoding-hypothesis` | one-to-many (two distinct issues) |
| MATH_RETURN O-4 | `R-20261201-json-adapter-spec` | one-to-one |
| T2 brief: `S2` (+ `E3`) | `R-20261201-correlated-supply-without-listing`, alias `N:LIVE_MATHEMATICS:S2` | partial source; `E3` not merged (may be distinct) |
| T2 brief: `ORG-EDGE` | added as a source of `R-20261201-n-oq-edge-element-meaning` | shared subject; identity **not asserted** (no alias) until the original row is seen |
| `research/gen9-recovery` | `R-20261201-gen9-recovery-over-n` | one record for the branch's claims (unreviewed) |

Counts (records, not source rows): 35 — by kind 9 idea, 12 opportunity, 14 obligation; by status 29 open,
6 deferred (F1, C1–C5), 0 resolved, 0 retired. Recompute with `python3 scripts/research-register.py list --status all`.

## 3. Omitted, with reasons

- **D1** (detached critics README misdescribes a hunk): review-material accuracy, not mathematics; preserved in the
  closeout. **Nit** (`ans_of_ans_bot` proof description): no claim changes, per the closeout critic.
- **D3 / PA-F01** (pending frozen recorder test) and D1/D2 draws: case-bank administration; stays in the protected
  ledger (`ledger/README.md`). Not opened, not named as a challenge.
- Lab docket X-2…X-16: engineering; linked from records only where a mathematical need exists (X-9).
- Owner-conversation ideas not in project documents: not imported (commission scope).

## 4. Gaps and their effect on coverage

- **N's `LIVE_MATHEMATICS.md` / `OBLIGATIONS.md`:** every row except the five names above is unrepresented. Names
  known only from the intake, with no description: `SUPPLY`, `BOUNDS`, `PROVENANCE`, `REPORT-POLICY`, `GRADE`,
  `QUANT`, `LAW`, `ROLE`, `LOC`, `SOURCE-SPLIT`, `CELL-SCOPE`, `EXTENSION-ENTRY`; also `E3`. N §9.4 probably overlaps
  part of these registers, but overlap is unverified and no record is treated as a substitute.
- **Book III register (46 questions, PA-A01…PA-G05; 34 parents, 67 children):** not represented row by row. The
  intake's group map (meaning/reference, organization, values/time, observation, revision, case testing, downstream)
  is in the packet only. Until the original arrives, `OPPORTUNITIES_AND_OBLIGATIONS.md` remains the authoritative
  Book III working list **outside** this register, and its commissioner should keep using it.
- **Book II / Book I OPP dockets and Phase B returns:** unrepresented; no disposition from them is assumed.
- **Effect:** the register is usable now for N's stated open questions, the N closeout findings and the CL-01/02
  mathematical returns. It is **not** a complete Book III frontier. The next Book III commissioner should read the
  Book III register alongside it until migration is completed.

**To complete it:** supply the three files above (the N closeout return or N return archive gives the first two;
the Book III packet gives the third). Import then follows the same rules: original IDs as qualified aliases, rows
mapped and reconciled against these 35 records (several partial-source records get their original text), no
retirement inferred from absence.

## Gen 9 intake

The public recovery at `cea985d0b9ab17075c0abd266d73eba9daf8d266` staged 111 records in its own format. This intake uses their mathematical observations and the existing CL-04 register at `eb35e88966dec830d664f1e7e58410de6e21605c`. All 111 source IDs are searchable in the register. They have 85 destinations, comprising 80 new records and additions to five earlier records. The register now contains 115 records. To trace an individual source, use `python3 scripts/research-register.py list --status all --text G9R-C-03` with the desired ID. A source reference preserves the original observation without asserting identity between every claim it discusses.

The historical return is evidence. An open record can identify a residual even when the recovery proves one subclaim. The matching record identifies a concrete discrepancy in the native sources. The K record retires an unsupported Owner assignment on the public evidence. The research question about distinctions, witnesses and records stays open. The architecture entry retains the provisional titles and the conflicting placement of laws.

The recovery's published audit reports 14 modules and 166 theorems with cached Version N imports. The historical 58-module build refers to a larger tree than the published historical subset. Register validation covers record structure and links. The mathematical correspondence review, the ten archives the recovery listed as unopened, and the original-register migration described above remain outstanding.

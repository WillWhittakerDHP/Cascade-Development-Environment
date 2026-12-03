# B3-A11 return — diagnostic

**Source:** supplied by Will in the managing discussion on December 3, 2026. The diagnostic below is preserved as supplied; its factual assertions are assessed separately in the repair proposal. No adoption or reissue follows from preservation.

**Subject:** the B3-A11 integrative-synthesis return, [PR #41](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/41), branch `research/b3-a11-investigation`, from issued base `11eba418`.
**Purpose:** separate what the investigator did wrong from what the environment, practices and commission text allowed or caused, so that all three can be fixed.

## 1. What was delivered

- Seven Lean modules plus an independent critic's module. All pass the N-r2 research runner, with axioms limited to `propext`, `Classical.choice` and `Quot.sound`.
- A teachable synthesis, Book I/II proposals, a ports record and verification notes.
- Seven updated research records.
- Mathematical content:
  - the excursion theorem turned toward hidden interiors, and given weights;
  - part substitution;
  - exact "bench-test" quotients for three classes of exterior question;
  - a drain criterion computed from an organization graph;
  - A09/A10 retention identified with Book I's existing `Agreement`;
  - A08/A10 formation unified.
- The critic changed the headline, the drain and trap claims, and the architecture: the carrier is primitive and state is derived.

The work is verified. It is also much narrower than the commission asked for, and it skipped required practice.

## 2. Shortfalls against the commission

| Required by the brief or guidance | What happened |
| --- | --- |
| Read every return, A01–A10 (A01's three investigations included), and judge each against its own brief; challenge the reviews | Only A05, A08, A09 and A10 were used substantively. A01–A04, A06 and A07 were known only through reviews or the owner-proposals file. |
| Build normalized ports and shared modules across the returns, resolve module identities, and provide an integrated entry point | Lean covers only A08 `Formation`, A10 `Revision`/`Ladder` and two ported A09 definitions. Most of the "patch, assemble and relate" work is missing. |
| Develop withdrawal, recutting, replacement, source identity, designation, support and provenance, including possible Book I homes | Not done. No inquiry issue (withdrawal, provenance and the like) was proposed as a Book I contribution. |
| Uncertainty, cost, possibility and probability; independence; provenance | Not done. Only a few sentences of prose. |
| Stored capacities, tolerances, feedback, current behaviour versus behaviour under intervention | Not done. The critic touched restricted contexts only. |
| Learn related established theory (control, automata, compositional semantics…) and compare actual definitions | None was searched. A06's control-theoretic observability was never engaged, although several results are likely special cases of known theory: the Kalman decomposition and minimal realization, observability over output histories, Kron reduction / Schur complement, the algebraic path problem over semirings, and Willems' behavioural interconnection. |
| Relate to earlier returns' findings | A08's XOR / parity work (prime atom; the coordinate change `u = x XOR y`) was rebuilt without citation in `State.parity_not_coordinate`. `Whole.not_partwise` ignored A08's read-once decomposition tree. |
| Use CascadeLab instruments (`dir find/uses`, `history`, `trace`, `gen`, `relational`) | Not used. `dir find` would likely have found Book I's `Agreement.view` before it was reinvented. No trace records were made for the claimed links. |
| Independent case assessment / draws | None made, and the return never said so. The drain and trap prose reads as applicability claims that no record tested. |
| Develop open questions; let the investigation change its map | It mainly proved tidy results. Open questions were listed rather than developed, and the critic did more open-question work than the investigator. |

## 3. Causes

### A. Investigator process (the main cause)

1. **Early, unreviewed narrowing.** Within minutes the exterior-traversal junction was chosen as the centre, because it was tractable. After that, reading followed that plan instead of the brief.
2. **Reading assignments were seen and not followed.** `SOURCES.md` line 7 assigns `GUIDANCE/PHASE_A.md`, and its table lists every return with a note on what to read it for. The investigator read that file and did not act on it.
3. **Reviews substituted for returns,** contrary to the brief's "judge the returns… challenge the reviews".
4. **No re-check against the brief.** Early tool output, including the reading list, scrolled out of working context, and the brief was never reopened before delivery.
5. **Verified Lean was treated as the measure of progress.** The brief explicitly rejects that ("no quota…", "not satisfied by…").
6. **Build time was spent writing, not reading.** About 30 minutes of foundation build went to Lean instead of the unread sources.
7. **Unnecessary `--full` provisioning.** This meant a 13 GB fetch where the minimal bundle (about 5 GB) was probably enough; `plan` and minimal-first were skipped.

### B. Environment and tooling

1. **The case bank is not where the owner expects it.** The owner's intent is that the bank lives in CascadeLab. `cascadelab bank` defaults to "this Lab's INPUTS copy", but `CascadeLab/INPUTS/` contains only `bank_sampler/`, and `ledger/README.md` says the bank archive lives in the owner's restricted Drive folder. Docs, tool and intent all disagree.
2. **Draws require an owner checkout** (`CURRENT_HEAD.txt` writer line) that no commission arranges in advance, so an investigator cannot draw on its own.
3. **CascadeLab covers original N, not N-r2.** `R2_SETUP.md` limits Lab to "discovery", with original-N provenance, so the instruments that matter most for Book III (`dir` especially) are not indexed for the locked foundation.
4. **There is no prebuilt N-r2 foundation.** Every fresh session recompiles 438 modules (about 15 minutes). The setup script caches original N only, and nothing was cached in this session.

### C. Practices and guidance text

1. **Draws are conditional on paper.** `GUIDANCE/PHASE_A.md` says "A technical or abstract proof investigation need not manufacture a draw", and `SOURCE_AND_EVIDENCE.md` says to draw in Phase A "when a claim depends on what an original record warrants". The owner's intent is that draws are unconditional.
2. **No required coverage plan or coverage report.** Nothing makes an investigator declare, before building, what it will take from each source, or account afterwards for what it did with each.
3. **Tool use is advisory.** CascadeLab use and trace records are described, not required, so they can be skipped silently.

### D. Commission text

1. **The breadth is stated as aspiration, not as deliverables.** "Big, broad, wide-ranging" with "no quota" let a narrow, deep return look compliant.
2. **The draw clause is hedged:** "where it can test the claim" and "without… turning every theorem into a case exercise".
3. **Required elements are spread across prose sections.** Ports for every return, withdrawal and provenance as Book I candidates, established-theory comparison, and use of the uncertainty section are never gathered into a checklist the return must answer item by item.
4. **No intermediate checkpoint.** Nothing asks the investigator to stop after reading and planning and post the plan for checking before building.

## 4. Recommended fixes (for ChatGPT to develop)

**Environment**
- Put the frozen Gen 9 bank archive where `cascadelab bank` expects it (or point the default at its real location), and reconcile `ledger/README.md` with that.
- Define how a session gets a writable or branch ledger without a live owner action. For example: pre-issued branch snapshots per commission, reconciled at return.
- Publish a prebuilt N-r2 foundation cache beside the runtime bundles, and make the setup script provision N-r2 for Book III sessions.
- Index N-r2 for `cascadelab dir` (with its own source identity) so discovery works on the locked foundation.
- Make `research-lean.py plan` recommend `--minimal` or `--full` based on the actual imports.

**Practices and guidance**
- Make draws unconditional for Phase A returns (at least one inquiry claim and one organization claim), with a required recorded "no draw possible because…" when they cannot be made.
- Require a **coverage plan** before any Lean: every source in the guide, what will be taken from it, and where it lands. Require a **coverage table** in the return.
- Require Lab `dir` lookups before declaring any construction "new", and `trace` records for claimed reuse, specialization or recovery links.
- Require a mid-course re-read of the brief against the plan, recorded in the return.

**Commission writing**
- End every broad commission with an **acceptance checklist**: each required source family, each named junction, each required practice (draws, Lab, traces, theory comparison, ports for every return). The return must answer each item: done (with pointers), partly done, or not done with a reason.
- State breadth as concrete obligations ("every return A01–A10 appears in the coverage table and in at least one port, bridge or explicit rejection").
- State draws unconditionally and say where the bank is and how to obtain a ledger.
- Add a checkpoint: post the coverage plan to the PR or thread before building, so it can be checked.

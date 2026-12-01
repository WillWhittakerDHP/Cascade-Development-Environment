# Post-CL-03 handoff to the research-guidance investigation (actual features, evidence, gaps)

> **Owner / ChatGPT commissioner — action required after assessing the CL-03 return.** Issue the bounded
> historical research-guidance investigation described in
> [`GUIDANCE/POST_CL03_HANDOFF.md`](POST_CL03_HANDOFF.md) (moved here in CL-04). CL-03 did **not** perform that historical
> synthesis and has not pre-written its final commission. This file lists only what CL-03 actually delivered,
> where it is, what was verified, and which historical sources exist or are missing.

## 1. What exists and works (verified in CL-03)

All paths are in the repository on branch `cl03/deployment` (draft PR #2) unless marked "return".
Identities: N archive `023f045e…`, manifest `554151c1…`; Lab 0.3.0 (`CascadeLab/MANIFEST.sha256`; adopted as
1.0.0 after this handoff, see `ADOPTION.md`); Runtime 1.0.0 (lock `f677f22b…`; adopted).

| capability | entry point (run from the repository root) | evidence | limits |
|---|---|---|---|
| select / check the baseline | `VERSIONS.json`; `. scripts/env.sh && scripts/session-check.sh` | routine tier run from the checkout | — |
| provision without compiling | `scripts/provision-session.sh` (private release → `cascadelab up --bundle --minimal`) | 37–46 s offline from verified artifacts | needs the release; `--full` for Mathlib outside N's closure; cached restore does not re-check N's proofs |
| Lab self-test | `python3 -I -B CascadeLab/bin/cascadelab selftest --lean` | 101/101 pass, offline (return `EVIDENCE/lab/`) | 1 real-bank test UNPERFORMED where the bank archive is withheld |
| native README checks with diagnostic-aware controls | `cascadelab` nchecks via `scripts/cascade-verify.sh release` | 29/29; 11 Lean controls each fail with an error in the control file | not the N closeout |
| full kernel replay of N | `CascadeRuntime/bin/cascade-runtime verify --replay <all modules>` (release tier) | exit 0, 1,285 s on 2 shared cores | imports (Mathlib) trusted |
| find earlier mathematics | `cascadelab dir find/show/module/uses/used-by/cites/same-type/passage` | 22,284 declarations; N's `INDEX.md` recomputed by N's own rule: agrees | string hits are leads; references are direct only |
| inheritance traces | `cascadelab trace template|validate --run|render`; examples `CascadeLab/examples/traces/` | 3 worked traces valid; 17 adverse promotions refused | identity only, not truth |
| Lean file with trustworthy axioms | `cascadelab lean FILE.lean` | a forged "no axioms" line is ignored | +6 s for the separate axiom check |
| independent draws by role | `cascadelab bank prereg/select` (role, participant, repair_of); `bank rule`; `bank reader-packet`; `bank record` | synthetic demo transcript (return) | the Lab does not judge neutrality or faithfulness |
| portable ledger | `bank export --handoff`, `bank restore --trust`, `bank branch`, `bank reconcile`, `bank validate-snapshot` | real snapshot `1b2a495d…` (return `LEDGER/`); relocation offline | 3 history gaps open (D1/D2, D3, Mac); all draws exploratory |
| routine CI | `.github/workflows/cascade-integration.yml` | see the return's `DEPLOYMENT.md` for the actual run IDs | not a proof re-check |
| canonical CI | `.github/workflows/cascade-release-verify.yml` (also on push to `verify/canonical/**`) | see `DEPLOYMENT.md` | Mathlib from its official cache |

Not delivered (do not assume):
- phrase/section passage search (docket X-15);
- nanoda independent kernel (X-13);
- D-record converter (X-14);
- batched Lean asks (X-11);
- nondeterministic `history` (X-12);
- an integrated editable book tree in git: the Owner's decision, sketched in the README.

## 2. Practices CL-03 can testify to (evidence, not a synthesis)

- **Independent adverse review paid off.**
  - The critic found 4 blocking defects in a design the builder had tested (out-of-band overwrite, unbound snapshot
    fields, crash-in-reconcile exposure loss, forged checked traces).
  - The investigator, *using* the tools on real mathematics, found a defect that had survived since 0.2.x: Lean
    axiom reports could be forged.
  - Neither would have come from more builder tests. Both reports and dispositions are in
    `CascadeLab/docs/CRITIQUE_CL03.md` and `INVESTIGATOR_CL03.md`.
- **Source-bound lookup changed a mathematical conclusion quickly.** `dir used-by` showed that N's Book II graph
  theorem re-proves, but never uses, Book I's `push_comp_eq_of_back`. The honest trace therefore needed the
  investigator's own Lean proof (`examples/traces/CorrespondenceCheck.lean`).
- **Identity binding prevented silent reuse.** Old indexes, stale traces, a different N, a withheld archive and
  missing release assets were all refused visibly, including on GitHub (routine run exit 3 before the release
  existed).
- **Costs that remain** (CL-02 economics unchanged):
  - The Lab's measured economics are still those of CL-02: no positive token or time saving was shown.
  - CL-03's benefit is continuity: runtime transfer, portable ledger, lookup and CI. That is not measured efficiency.

## 3. Historical sources: located and missing

Located (available to the next investigator):
- CL-02 commission and return. The return holds the Lab 0.2.1 docs, both CL-01 and CL-02 paired-investigation
  protocols with sealed briefs, raw outputs and re-executions, and both critiques.
- `INDEPENDENT_CASE_DRAW.md` (Phase A draw requirement) and `PHASE_B_CASE_DRAW_PROTOCOL.md` (standing Phase B
  protocol, 30 Nov 2026), both in the CL-03 commission package `INPUTS/CONTEXT/`.
- `INHERITANCE_AND_FRONTIER.md` and the Book III Formalization and Research Register (pre-Phase-A preparation, 544
  files, including historical replay Lean).
- N itself: `BOOK/` (Books I/II, CASES, OPERATIONS, PRIOR_ART, technical/), the native registers carried forward
  (`CARRY_FORWARD/LIVE_MATHEMATICS.md`, `OBLIGATIONS.md`) and the bank companion's `reference/CASEPOP_FREEZE.md`.
- The repository's README, GUIDANCE and COMMISSIONS (commit `feb0bc7`, integrated in PR #2).

Missing from what CL-03 received; the next investigation must request them rather than reconstruct them:
- original Books I–II Phase A commissions and returns;
- Phase B convergence commissions and returns: the Third Assembly, Second Assembly retrospective, Version M and
  Version N returns. Only their digests appear, in `KNOWN_PRIOR_DRAW_METADATA.json`;
- N's closeout / LOCK_RECORD with the C1–C5, D1 and F1 qualifications (referenced; not in the CL-03 package);
- Gen 9 governance documents;
- the maintained Mac ledger.

## 4. Suggested scope boundaries for the guidance investigation (not its commission)

- Work from the repository and this return: README policy, `GUIDANCE/ENVIRONMENT.md`, the Lab docs above, and the
  PR #2 evidence.
- Recover practice from the missing historical sources once supplied.
- Keep outputs as short linked guides plus README refinements, with practical commissioning examples that use
  only the commands in §1.
- Avoid new gates, quotas or compulsory roles (README policy).

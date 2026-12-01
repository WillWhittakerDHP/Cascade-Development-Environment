# Cascade Development Environment

Private development environment for Cascade's mathematical books, CascadeLab, and CascadeRuntime. **This README is the authoritative entry point for shared development and canonical-source policy.** It orients investigators and commissioners; it does not replace the mathematical assignment, the native books and Lean sources, or the Owner's judgment.

## Current status and starting work

- Books I–II: exact adopted Version N (2026-12-01), archive SHA-256 `023f045e45a3603fd3925efcbc02cd70dac1260d7e9bbb3f71edf159da025e91`; native manifest SHA-256 `554151c131ae7bf823ec2376f4d99ca79223685dcffcee4654b50722497934d2`. The existing lock and detached verification qualifications remain in effect pending the separately authorized bounded repair and Owner decision. Book I Phase L remains an earlier milestone.
- CascadeLab 0.2.1 and CascadeRuntime 1.0.0 are candidates; CL-03 is completing integration, portable research records, mathematical inheritance support and deployment. Do not claim adoption or a working cloud deployment until demonstrated and accepted.
- Book III B3-A01 remains on hold. Infrastructure work does not authorize substantive Book III research.
- A commission identifies the mathematical question, relevant phase, exact source commit/release, appropriate tools and any special constraints. Read this README and only the relevant guidance, native sources and instrument descriptions. Work from the assigned source, not a moving branch head by assumption. Consult the Owner if an ambiguity materially changes the authorized mathematics or baseline; routine research choices do not need approval.

## Research and mathematical development

Cascade is a cumulative mathematical theory. Each book develops its own subject while inheriting and, where warranted, extending earlier results. Lean is authoritative for the formal mathematics; CascadeLab supports discovery and testing but is not an alternative mathematical authority. Experimental agreement is not proof. Use actual definitions, premises, proofs, counterexamples and executable contracts; distinguish record warrant from supplied modeling choices and mathematical consequences.

### Phase A — discovery

Investigate substantive mathematical questions with room for rival formulations, provisional constructions, independent experiments and meaningful failures. Agents may work independently and disagree. Seek executable discriminators and formal statements when appropriate; preserve consequential counterexamples, open questions and opportunities/obligations. Consult earlier mathematics when useful, without making prior formulations a compulsory intellectual starting point. Use case families and generated experiments for their distinct purposes. The decision to converge follows the mathematical maturity of the work, not a fixed number of commissions or completed forms.

### Phase B — convergence

Integrate the discoveries into a coherent theory: reconcile rival formulations; establish relationships, generalizations and separations; choose natural names and locations; simplify public exposition and interfaces; preserve substantive mathematics and limitations; remove obsolete duplication only with evidence. Check dependency and proof obligations, execution and readability. A major book release deserves this intellectual work. Ordinary corrections and bounded improvements do not require another full Phase B.

### Canonical sources, stability and versioning

Keep the books in one integrated library with sensible module boundaries and imports. Use research branches for independent discovery, proposals and repairs, not permanent disconnected branches for each book by default. A branch is movable; an exact commit identifies a source state. The intended role of `main` is accepted integrated work, while a commission may pin an earlier release or commit. Name significant adopted milestones with tags/releases; protect important references against unintended replacement, retain authoritative archives/manifests, and bind compiled artifacts and generated directories to their source identities. Git identity does not by itself discharge proof or verification qualifications.

Stability means reproducible access to accepted mathematics, not permanent immobility. Earlier books may receive new theorems, stronger characterizations, improved organization and corrected definitions. Once the shared development environment is accepted and the Owner authorizes the transition from the existing N lock, use ordinary versioned improvements and review instead of recanonizing the whole library for each change. Preserve the adopted baseline; never silently edit its archive, replace its tag or move an active investigation to a new foundation.

- Editorial/documentation fixes: use small identifiable commits; review proportionate to impact.
- Added theorems and conservative extensions: show the proof, scope, relevant preservation and affected tests.
- Changed foundational definitions, interpretations, or public mathematical contracts: identify dependent consequences, obtain substantive independent review and explicit acceptance of the amendment.
- Major integrated editions: Phase B convergence, appropriately comprehensive verification, and deliberate adoption of a named release.

Push provisional work to research branches. Review changes against their actual base and integrate only accepted work. Owner acceptance can be a concise decision on a PR; it need not be a ceremony. Do not merge mathematics or change an adopted baseline merely because tests pass. Small authorized documentation/tooling changes need not be treated as canonical mathematical amendments. The current N lock is a specific existing decision, not a rule for all future development.

### Independent criticism and mathematical inheritance

Use meaningful independent assignments rather than a mandatory hierarchy of roles. Critics should challenge assumptions, interpretations, proofs, execution, adverse cases and alternative formulations. An inheritance reviewer has a distinct mathematical purpose: seek direct reuse, specialization/transport, extension/generalization, composition, separation, narrowly warranted earlier-book amendments, and recurrent phenomena deserving a name. Ordinarily compare provisional results with earlier mathematics while there is time to revise; investigators may also consult earlier books during discovery. Use source-bound lookup, actual premises, Lean proofs and counterexamples where warranted. A similar term, import or lookup hit does not establish a theorem relationship. An inheritance trace is useful evidence, not a mandatory form for every result.

### Case bank and independent draws

Preserve the original Gen 9 population and sampler, the independently maintained portable ledger, source-bound exposure/reservation records and historical qualifications. Use the current authoritative checkpoint; coordinate reservations before opening, reconcile independent copies, and never infer unseen status from missing history. The Mac is not a required host. Migrate its historical records when available without inventing or erasing use.

Lead investigators, distinct mathematical investigators, critics and substantive reviewers are entitled and encouraged to draw their own independent families when useful. A practical starting batch is 4–5 distinct families across domains; a major lead/critic/reviewer effort may use 12–15 distinct families in total, not a quota. Shared cases test treatment of the same evidence; fresh cases challenge the choice of problem, assumptions and applicability. A technical critic may need no draw. Preregister consequential claims and neutral questions before opening; read the record first, account for what was supplied, retain adverse/inconclusive results and use changed cases as regressions with different families for repair discrimination. Additional purposeful batches need no routine approval; do not select until a desired answer appears. Keep generated experiments and native Lean regressions distinct from independent record-based draws. Preserve blind-reader boundaries and access controls.

### CascadeLab, runtime and verification

Find existing instruments through the delivered capability directory and minimal examples before rebuilding them. Invoke certified native operations rather than recreating their semantics where possible; use independent methods when they discriminate. Patch or extend the Lab in small need-driven steps under its existing procedure. Lean 4.35.0, the exact Mathlib/dependency pins, runtime assets and compatible compiled builds are independently identifiable; reuse verified caches and fail visibly on identity mismatch. Do not make the native mathematics depend on the Lab.

Use automated GitHub verification for routine builds, tests, integrity checks and adverse controls when the workflow is demonstrated. Distinguish cached research/integration checks from independent source-bound release verification; report failures and limitations rather than equating successful CI with mathematical truth. Preserve the original closeout qualifications until actually resolved. No unnecessary full rebuilds, repeated downloads, manual gigabyte attachments or parallel implementations solely for diversity.

## Repository navigation

The following is the intended functional organization, not a claim that these paths are already populated. CL-03 should reconcile names with the actual delivered repository and link directly to the tested commands and sources. Keep the root README as the canonical policy/starting point; linked guidance provides practical detail rather than independent rules.

| Area | Intended location and purpose |
| --- | --- |
| Mathematical library | `CASCADE/` — integrated books, native Lean sources, source identities and native index |
| Research tools | `LAB/` — independently versioned CascadeLab, capability directory, patch procedure |
| Execution | `RUNTIME/` — runtime lock, asset references, bootstrap and verification; large binaries in approved private persistent storage, not ordinary Git blobs |
| Research guidance | [GUIDANCE/](GUIDANCE/README.md) — short selective Phase A, Phase B, versioning, commissioning, inheritance and Lab guides as justified by the historical investigation |
| Assignments | `COMMISSIONS/` — concise mathematical briefs and deployment addenda |
| Automation | `.github/workflows/` — hosted verification, separately identified smoke and native checks |
| Protected research records | separately controlled bank and portable ledger; repository privacy is not per-file or blind-reader access control |

[CLAUDE.md](CLAUDE.md) and [AGENTS.md](AGENTS.md) point back here. The actual new-session bootstrap and native verification quickstart will be linked after CL-03's deployment evidence. Do not infer that an illustrative path or proposed command works. Use only the delivered, verified entry points.

## Commissioning and continuous improvement

A good commission primarily describes a mathematical problem, its baseline, expected mathematical evidence and a useful stopping point. Adapt the approach to the problem; independent agents and reviewers may be commissioned where they add discrimination. The guidance is a resource for judgment, not a Gen 9-style governance system. No routine ceremony, rigid sequence, mandatory agent quotas or duplicated instructions. Preserve the intellectual history separately where useful, rather than making the current books or public mathematics narrate their development.

**Pending after CL-03:** assess the actual return and commission the repository-ready historical research-guidance investigation in [GUIDANCE/POST_CL03_HANDOFF.md](GUIDANCE/POST_CL03_HANDOFF.md). The resulting guidance should be concise, grounded in actual earlier practices and delivered features, and improve this README by explicit reviewed documentation changes, not create a parallel authority.

## Access, rights and safety

Keep this repository and research records private; use scoped authorized access, do not commit secrets, and preserve third-party licenses/notices. No public/open-source license for Owner material is granted by this README. Keep sensitive bank material, blinded case assignments and mutable ledger state in appropriately controlled storage. Large binaries belong in verified private release assets or another approved persistent store. The Owner's Mac may serve as an optional local workspace, not a dependency of the shared environment.

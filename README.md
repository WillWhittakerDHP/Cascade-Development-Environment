# Cascade Development Environment

Development environment for Cascade's mathematical books, CascadeLab, and CascadeRuntime. **This README is the authoritative entry point for shared development and canonical-source policy.** It orients investigators and commissioners; it does not replace the mathematical assignment, the native books and Lean sources, or the Owner's judgment.

## Current status and starting work

- Books I–II: exact adopted Version N (2026-12-01), archive SHA-256 `023f045e45a3603fd3925efcbc02cd70dac1260d7e9bbb3f71edf159da025e91`; native manifest SHA-256 `554151c131ae7bf823ec2376f4d99ca79223685dcffcee4654b50722497934d2`. The existing lock and detached verification qualifications remain in effect pending the separately authorized bounded repair and Owner decision. Book I Phase L remains an earlier milestone.
- CascadeLab 1.0.0 and CascadeRuntime 1.0.0 are **adopted** (Owner decision, 2026-12-01; [record](COMMISSIONS/CL-03/ADOPTION.md)). Adopting the tools does not lift the N lock or the Book III hold. Their deployment state (what is verified, partially verified or blocked) is recorded in [GUIDANCE/ENVIRONMENT.md](GUIDANCE/ENVIRONMENT.md#deployment-status); do not claim more than it says.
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

## Repository navigation (actual layout)

The selected sources, Lab and runtime are named in [`VERSIONS.json`](VERSIONS.json) of the branch or commit you were
given. Your commission names your baseline; when it does not, `VERSIONS.json` is the default, and
`scripts/session-check.sh` confirms the environment is bound to it.

| Area | Location | Identity / entry |
| --- | --- | --- |
| Mathematical library (adopted Version N) | [`sources/N/`](sources/N/) — the exact canonical archive, never edited; working copies are extracted and verified into `$CASCADE_HOME` (scratch) by the tools | archive `023f045e…`, native manifest `554151c1…` (374 files); native `BOOK/INDEX.md` and Lean sources inside |
| Research tools | [`CascadeLab/`](CascadeLab/START_HERE.md) — Lab 1.0.0: [capability index](CascadeLab/CAPABILITIES.md), [patch procedure](CascadeLab/PROCEDURE.md), [portable ledger](CascadeLab/docs/PORTABLE_LEDGER.md), [inheritance reviewer](CascadeLab/docs/INHERITANCE_REVIEWER.md), [Book III integration](CascadeLab/docs/BOOK_III_INTEGRATION.md) | `CascadeLab/MANIFEST.sha256` (`cascadelab verify-lab`) |
| Execution | [`CascadeRuntime/`](CascadeRuntime/START_HERE.md) — runtime kit 1.0.0 (byte-identical to CL-02); artifacts are the release [`cascade-runtime-1.0.0`](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/releases/tag/cascade-runtime-1.0.0), not git blobs | lock `f677f22b…`; `BUNDLE.json` `b11d7e14…` |
| Session and CI scripts | [`scripts/`](scripts/) — `env.sh`, `session-check.sh`, `provision-session.sh`, `fetch-runtime.sh`, `cloud-setup.sh`, `cascade-verify.sh` | — |
| Automation | [`.github/workflows/`](.github/workflows/) — `cascade-integration` (routine), `cascade-release-verify` (canonical, manual), `lean-smoke` (separate toolchain smoke) | see [verification tiers](GUIDANCE/ENVIRONMENT.md#verification-tiers) |
| Research guidance | [`GUIDANCE/`](GUIDANCE/README.md) — [environment and sessions](GUIDANCE/ENVIRONMENT.md); further guides follow the post-CL-03 investigation | — |
| Assignments | [`COMMISSIONS/`](COMMISSIONS/) — briefs and addenda | — |
| Protected research records | **not in this repository**: bank companion (narratives), prior-draw metadata and the authoritative ledger snapshot travel separately ([`ledger/README.md`](ledger/README.md)) | real ledger checkpoint `1b2a495d…` (CL-03) |

Deviations from the provisional `CASCADE/ LAB/ RUNTIME/` names are deliberate and small: the delivered `CascadeLab/`
and `CascadeRuntime/` trees keep their own manifests and self-references, and the canonical books stay an exact
archive under `sources/N/` until the Owner decides how the integrated library should live in git (next section).

## Quickstart (verified commands)

```sh
. scripts/env.sh && scripts/session-check.sh          # what is ready and bound to VERSIONS.json
scripts/provision-session.sh                          # only if told: verified minimal runtime → N → directory (~1–2 min)
L="python3 -I -B CascadeLab/bin/cascadelab"
$L capabilities | grep -B1 -A3 "<purpose word>"      # find an instrument by purpose (construct, vary, search, compare,
                                                      #  execute, audit, case bank) — or open CascadeLab/CAPABILITIES.md
$L relational CascadeLab/examples/relational_implication.json --kernel   # a kernel-checked Lean result about N
$L dir show Organization.Correspondence.cback_graph_iff --source-lines 12  # earlier mathematics, source-bound
$L lean my_check.lean                                 # your own Lean file against N (axioms checked separately)
$L selftest --lean                                    # the Lab's own tests (~3–4 min)
```
A cached restore does not re-check N's proofs; the canonical tier does ([verification tiers](GUIDANCE/ENVIRONMENT.md#verification-tiers)).

### Keeping exact source states while earlier books keep improving

What exists now: the adopted Version N is an **exact archive** (`sources/N/`, digest pinned in `VERSIONS.json`), and
every derived thing is bound to it — the compiled build by the runtime's build key, the mathematical directory by
the native manifest digest, inheritance traces by declaration type pins. A change of source therefore shows up as a
new identity and a refused stale cache or index, never as a silent substitution.

What the Owner decides (not yet done, and not authorized by this README): whether and when to lift the existing N
lock and keep the integrated books as an editable source tree in git. If so, the smallest workable mechanics are:
- import the native tree once, verified against N's manifest, and tag that commit as the adopted release (tags are
  created by the Owner; Claude sessions cannot push tags) with tag protection on `main`/release tags;
- targeted improvements (new theorems, conservative extensions, corrections) on research branches → routine CI and
  proportionate review → Owner acceptance on the PR → merge; a **named release** (tag + archive + manifest) only for
  milestones that commissions should pin;
- each release gets its own `VERSIONS.json` entry, runtime build key and directory index; older releases stay
  reproducible from their own archive and keys; investigations keep the release they were commissioned on.

## Commissioning and continuous improvement

A good commission primarily describes a mathematical problem, its baseline, expected mathematical evidence and a useful stopping point. Adapt the approach to the problem; independent agents and reviewers may be commissioned where they add discrimination. The guidance is a resource for judgment, not a Gen 9-style governance system. No routine ceremony, rigid sequence, mandatory agent quotas or duplicated instructions. Preserve the intellectual history separately where useful, rather than making the current books or public mathematics narrate their development.

[CLAUDE.md](CLAUDE.md) and [AGENTS.md](AGENTS.md) point back here.

**Pending after CL-03:** assess the actual return and commission the repository-ready historical research-guidance investigation in [GUIDANCE/POST_CL03_HANDOFF.md](GUIDANCE/POST_CL03_HANDOFF.md). The resulting guidance should be concise, grounded in actual earlier practices and delivered features, and improve this README by explicit reviewed documentation changes, not create a parallel authority.

## Access, rights and safety

**This repository is public** (Owner decision, 2026-12-01; [record](COMMISSIONS/CL-03/VISIBILITY.md)). Everything committed, attached to a release, or written in an issue, pull request or workflow log is readable by anyone. Visible is not licensed: no public/open-source license for Owner material is granted by this README or by visibility; preserve third-party licenses/notices. Never commit or attach case narratives, the bank archive, prior-draw metadata, blinded case assignments, ledger snapshots, exposure records, or any secret; keep them in Owner-controlled storage outside this repository. Use scoped authorized access. Large binaries belong in verified release assets or another approved persistent store. Changing visibility is an Owner decision, recorded where this paragraph links. The Owner's Mac may serve as an optional local workspace, not a dependency of the shared environment.

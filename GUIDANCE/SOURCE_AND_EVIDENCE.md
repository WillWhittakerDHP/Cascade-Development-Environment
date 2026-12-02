# Source and evidence reference

[Repository front door](../README.md) · [Environment](ENVIRONMENT.md) · [Phase A](PHASE_A.md) · [Phase B](PHASE_B.md)

This reference collects the source, evidence and record-handling detail previously in the root README. Use the sections relevant to the work. The commission supplies the mathematical question and scope; these notes add no approval or reporting layer.

## Public and protected material

**The Owner chose public visibility on 2026-12-01.** Commits, release assets, issues, pull requests and workflow logs are publicly readable. Keep the case bank, blinded assignments, prior draws, exposure records, ledger snapshots and reader packets in the [restricted store](../ledger/README.md). Keep credentials out of repository content and logs. Use scoped access and verified release assets for large binaries. Preserve third-party licenses and notices. The Owner retains rights to the project material and decides any future visibility change. [Visibility decision](../COMMISSIONS/CL-03/VISIBILITY.md)

## The foundation and the tools

Books I–II for Book III use [locked N-r2](../COMMISSIONS/B3-A01/FOUNDATION_LOCK.md). The 1.0.0 environment default reproduces original N; use the [r2 source and build instructions](../COMMISSIONS/B3-A01/R2_SETUP.md) for Book III. Book I Phase L and original N retain their historical identities.

CascadeLab 1.0.0 and CascadeRuntime 1.0.0 are adopted ([decision](../COMMISSIONS/CL-03/ADOPTION.md), December 1). See [deployment status](ENVIRONMENT.md#deployment-status) for demonstrated and outstanding capabilities, not the adoption label alone. [VERSIONS.json](../VERSIONS.json) identifies the selected default source, Lab, runtime and pins. Runtime [release assets](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/releases/tag/cascade-runtime-1.0.0), rather than Git blobs, hold the pinned runtime bundle.

Lean and the native books/declarations are the formal mathematical source; a prose claim must agree with its formal support. CascadeLab challenges or executes that mathematics and never supplies an alternative authority. Native Lean must not import Lab code. Read the actual statement, body and consequential dependencies; inspect legitimate and adverse instances, hidden premises, actual consumers and scope. A kernel theorem establishes its typed claim, not the adequacy of an encoding.

Compiled evaluation, bounded independent agreement, timing, resource counters, refusal, parser rejection and execution failure have different meanings. State the target independently of the implementation and the actual construction/check/use path. A restored cached build is not fresh proof verification. The [environment guide](ENVIRONMENT.md) gives session commands and verification tiers.

Find instruments through [capabilities](../CascadeLab/CAPABILITIES.md), [Lab start](../CascadeLab/START_HERE.md) and the [extension procedure](../CascadeLab/PROCEDURE.md). Use independent methods when they discriminate; no compulsory redundant implementation or universal benchmark. The [inheritance guide](../CascadeLab/docs/INHERITANCE_REVIEWER.md) and source-bound `dir`/`trace` help discover actual relationships. A lookup hit, import, same printed type or valid trace is a lead or identity check, not a mathematical relationship. Prove the relationship or separate it. Earlier books should describe available capabilities and requirements for use, not dictate later books' agenda.

## Research freedom and its record

Phase A discovers and tests mathematics; Phase B develops its relationships and coherent presentation. These describe emphasis. Phase A can produce complete proofs and useful constructions; Phase B can expose missing foundations, reopen a rival, or change the allocation and formulation of earlier material. Follow the mathematical question within the authorized scope.

A commission should preserve the Owner's actual question alongside its technical interpretation, identify what is available and what remains, supply relevant sources and constraints, and give an intelligible stopping point. Let investigators choose ordinary internal steps. Use independent investigators, critics or inheritance readers when they can materially change the result, not as permanent institutional roles. Critics work against the actual candidate and may reach different conclusions. Make the one meaningful next decision apparent in the return; do not create a new approval for already authorized work.

Use the [research register](../RESEARCH/README.md) to preserve ideas, opportunities and obligations tied to specific claims. In Phase A, consult the few entries that might change the experiment and update the ones the result changes. In major Phase B work, the critic challenges claimed discharges, hidden premises and missed uses of earlier mathematics. A separate register reader is useful when a fresh reading could change a conclusion. Keep the register outside the locked source and protected case evidence outside the public register.

## Independent records and cases

Every substantive Phase B assembly tests one consequential inquiry claim and one consequential organization claim on an independent draw of 4–5 eligible Gen 9 families across domains. [Phase B draw practice](PHASE_B.md#challenge-the-assembled-work-fairly) covers registration, blind reading, comparison and repair. In Phase A, use a draw when a claim depends on what an original record warrants. An abstract proof or small editorial correction can proceed on its own evidence. Investigators, leads and substantive critics or reviewers may request separate draws. Reviewing a shared batch answers a different question about the same evidence.

Maintain one authoritative writable ledger, with checkpoint outside the file, centrally reserved draws or reconciled branches, and all exposure preserved. Do not describe unresolved history as unseen; D1/D2, D3 registration/reservations and post-freeze Mac history remain unresolved until evidenced. Current real draws are labeled exploratory. No new draw in a pure documentation task. Keep blind readers' material separate from encoder/lead conclusions. Use the [portable ledger instructions](../CascadeLab/docs/PORTABLE_LEDGER.md) and [protected storage entry](../ledger/README.md).

## Stability, amendments and adoption

A branch is movable; a commit identifies a source state. The accepted integrated library belongs on `main`, with work on research branches and exact release or commit pins for investigations. Keep original adopted archives and their manifests immutable; significant milestones get protected tags/releases. A Git commit does not replace an archive digest, native manifest or proof qualification.

Bind toolchain, Mathlib pins, source-dependent build keys, generated directories and inheritance traces to the selected source; refuse stale artifacts. Preserve previous release entries and assets. Never silently move an investigation to another foundation. Tags and releases are created by the Owner; Claude sessions cannot push tags or publish releases through their GitHub proxy.

Once the Owner explicitly authorizes transition from the existing N lock, earlier books can grow by reviewed changes in one editable library. A small editorial correction needs a small review; added theorems or conservative extensions need scoped proof/preservation and affected checks; foundational or public-contract changes need explicit amendment review and acceptance; major integrated editions deserve Phase B convergence and independently verified release. No full recanonization for every theorem. No merging provisional mathematics by virtue of a green CI run. A concise Owner decision on a PR is enough; routine authorized work proceeds without repeated permission.

The editable integrated native source tree remains a proposed transition, not a claim that it exists. Its proposed layout and verified dry run are in [CL-04 source arrangements](../COMMISSIONS/CL-04/SOURCE_TREE.md). Until the Owner decides, the adopted canonical archives remain under `sources/`, including original N and locked N-r2; delivered CascadeLab and CascadeRuntime retain their own manifests and self-references. Preserve and verify the starting identity and agree placement before switching active source selection. Keep meaningful historical evidence outside the reader-facing mathematics.

# Cascade Development Environment

Cascade is a cumulative mathematical theory. This README is the shared entry point for research guidance and source handling. It is not a second mathematical authority, a governance hierarchy, or a substitute for the particular mathematical question. Investigators should have freedom to discover, disagree, be provisionally wrong, and repair errors. The object is mathematics that can be understood, proved, used and challenged. Source attribution and inheritance analysis support correct use and reuse; historical novelty is not a research objective, an acceptance criterion, or a required assessment.

**The Owner chose public visibility on 2026-12-01.** Commits, release assets, issues, pull requests and workflow logs are publicly readable. Keep the case bank, blinded assignments, prior draws, exposure records, ledger snapshots and reader packets in the [restricted store](ledger/README.md). Keep credentials out of repository content and logs. Use scoped access and verified release assets for large binaries. Preserve third-party licenses and notices. The Owner retains rights to the project material and decides any future visibility change. [Visibility decision](COMMISSIONS/CL-03/VISIBILITY.md)

## Start here

1. Read the commission and identify its source commit or adopted release. `VERSIONS.json` identifies the default source, Lab and runtime for the selected repository state; do not substitute a moving branch head for the assigned baseline.
2. From the repository root:

   ```sh
   . scripts/env.sh && scripts/session-check.sh
   # Only if the check requires it:
   scripts/provision-session.sh
   L="python3 -I -B CascadeLab/bin/cascadelab"
   $L capabilities | grep -B1 -A3 "<purpose word>"   # find an instrument by purpose, or open CascadeLab/CAPABILITIES.md
   $L dir check                                       # the source-bound directory matches the selected source
   $L dir show Organization.Correspondence.cback_graph_iff --source-lines 12   # earlier mathematics, source-bound
   $L relational CascadeLab/examples/relational_implication.json --kernel     # a kernel-checked verdict about a declared family
   python3 scripts/research-register.py list --target 'Book III'               # live research memory for a book
   ```

   See [environment, setup, and verification tiers](GUIDANCE/ENVIRONMENT.md) for the actual session and CI commands. A restored cached build is not fresh proof verification. Use only the appropriate tools for the assignment.
3. Select the relevant guide: [Phase A — discovery](GUIDANCE/PHASE_A.md), [Phase B — convergence and writing](GUIDANCE/PHASE_B.md). Both include commissioning examples. No need to recite these guides or follow a prescribed sequence. A focused assignment may combine exploration and candidate integration when authorized.

## Current foundation and decisions

- Books I–II for Book III use [locked N-r2](COMMISSIONS/B3-A01/FOUNDATION_LOCK.md). The 1.0.0 environment default reproduces original N. For this commission use the [r2 source and build instructions](COMMISSIONS/B3-A01/R2_SETUP.md). Book I Phase L and original N retain their historical identities.
- CascadeLab 1.0.0 and CascadeRuntime 1.0.0 are adopted ([decision](COMMISSIONS/CL-03/ADOPTION.md), December 1). See [deployment status](GUIDANCE/ENVIRONMENT.md#deployment-status) for demonstrated and outstanding capabilities, not the adoption label alone.
- [B3-A03 — What makes two attributions concern the same candidate?](COMMISSIONS/B3-A03/README.md) is issued for substantive Phase A. Investigate simultaneous candidate identification and one consequential sourced revision, comparing a designation account with the strongest reconstruction using existing mathematics. The handoff retains the provisional B3-A02 return and the current Phase A/B advice. Phase B awaits discussion with Will.

## How we work

**Phase A** asks a mathematical question, compares real rivals and earns results at their scope. Explore how established operations, functions and their compositions can support meaningful analysis, alongside alternative formulations and structures the question may require. Inspect actual definitions and earlier results before relying on them or declaring a capability absent. Do not build a conclusion into an assumption to obtain it. Distinguish the mathematical object from its intended reading and the record from the supplied interpretation. Keep consequential negative results, failed converses, limits and open questions. A useful failed experiment or discovery of available mathematics is a successful investigation. [Practical guide](GUIDANCE/PHASE_A.md).

**Phase B** builds a coherent mathematics from those results. Establish how selected constructions answer the book's questions, what they inherit or adapt, which meanings and premises they require, and which laws they satisfy. Relationships among constructions remain research questions. Seek generalization, specialization, exact separation, common proof, natural home and intelligible exposition; preserve what was earned. A book should make sense without the development conversation. Test the resulting native library and the book's claims independently. [Practical guide](GUIDANCE/PHASE_B.md).

The phases describe emphasis. Phase A can produce complete proofs and useful constructions; Phase B can expose missing foundations, reopen a rival, or change the allocation and formulation of earlier material. Follow the mathematical question within the authorized scope.

In either phase, a good commission preserves the Owner's actual question alongside any technical interpretation, identifies what is already available and what remains, supplies the relevant source and constraints, and gives an intelligible stopping point. Let investigators choose the ordinary internal steps. Use independent investigators, critics or inheritance reviewers when they can materially change the result, not as permanent institutional roles. Critics work against the actual candidate and may reach different conclusions. Make the one meaningful next decision apparent in the return; do not create a new approval for already authorized work.

### Evidence, inheritance and tools

Lean and the native books/declarations are the formal mathematical source (a prose statement must agree with its formal support). CascadeLab challenges or executes that mathematics, never supplies an alternative authority; native Lean must not import Lab code. Read the actual statement, body, and consequential dependencies; inspect legitimate and adverse instances, hidden premises, actual consumers and scope. A kernel theorem establishes its typed claim, not the adequacy of an encoding. Compiled evaluation, bounded independent agreement, timing, resource counters, refusal, parser rejection and execution failure have different meanings. State the target independently of the implementation and the actual construction/check/use path.

Find existing tools via [capabilities](CascadeLab/CAPABILITIES.md), [Lab start](CascadeLab/START_HERE.md) and [extension procedure](CascadeLab/PROCEDURE.md). Use independent methods when they discriminate; no compulsory redundant implementation or universal benchmark. Use the [inheritance guide](CascadeLab/docs/INHERITANCE_REVIEWER.md) and source-bound `dir`/`trace` to discover actual connections with earlier mathematics. A lookup hit, import, same printed type or valid trace is a lead/identity check, not a mathematical relationship. Prove the relationship or separate it. Earlier books should describe available capabilities and requirements for use, not dictate later books' agenda.

### Living mathematical research memory

Use the [Cascade Research Register](RESEARCH/README.md) to preserve ideas, opportunities and obligations tied to specific claims. In Phase A, consult the few entries that might change the experiment and update the ones the result changes. In major Phase B work, ask the independent critic to challenge claimed discharges, hidden premises and missed uses of earlier mathematics. A separate register reader is useful when a fresh reading could change a conclusion. Keep the register outside the locked source and protected case evidence outside the public register.

### Independent records and cases

Every substantive Phase B assembly tests one consequential inquiry claim and one consequential organization claim on an independent draw of 4–5 eligible Gen 9 families across domains. [Phase B draw practice](GUIDANCE/PHASE_B.md#challenge-the-assembled-work-fairly) covers registration, blind reading, comparison and repair. In Phase A, use a draw when a claim depends on what an original record warrants. An abstract proof or a small editorial correction can proceed on its own evidence. Investigators, leads and substantive critics or reviewers may request separate draws. Reviewing a shared batch answers a different question about the same evidence.

Maintain one authoritative writable ledger, with checkpoint outside the file, centrally reserved draws or reconciled branches, and all exposure preserved. Do not describe unresolved history as unseen; D1/D2, D3 registration/reservations and post-freeze Mac history remain unresolved until evidenced. Current real draws are labeled exploratory. No new draw in a pure documentation task. Keep blind readers' material separate from encoder/lead conclusions.

## Stability and growth

A branch is movable; a commit identifies a source state. The accepted integrated library belongs on `main`, with work on research branches and exact release or commit pins for investigations. Keep original adopted archives and their manifests immutable; significant milestones get protected tags/releases. A Git commit does not replace an archive digest, native manifest or proof qualification. Bind toolchain, Mathlib pins, source-dependent build keys, generated directories and inheritance traces to the selected source; refuse stale artifacts. Preserve previous release entries/assets. Never silently move an investigation to another foundation. Tags and releases are created by the Owner; Claude sessions cannot push tags or publish releases through their GitHub proxy.

Once the Owner explicitly authorizes transition from the existing N lock, earlier books can grow by reviewed changes in one editable library. A small editorial correction needs a small review; added theorems or conservative extensions need scoped proof/preservation and affected checks; foundational or public-contract changes need explicit amendment review and acceptance; major integrated editions deserve Phase B convergence and independently verified release. No full recanonization for every theorem. No merging provisional mathematics by virtue of a green CI run. A concise Owner decision on a PR is enough; routine authorized work proceeds without repeated permission.

## Navigation

| Where | What |
| --- | --- |
| [`VERSIONS.json`](VERSIONS.json) | selected source, Lab, Runtime and pins |
| [`sources/N/`](sources/N/) | immutable adopted archive; native `BOOK/`, `LEAN/`, index and companions within; verified scratch extraction |
| [`CascadeLab/`](CascadeLab/START_HERE.md) | research instruments, tests and source-bound directory/trace; independently versioned |
| [`CascadeRuntime/`](CascadeRuntime/START_HERE.md) | runtime kit, lock, verified assets; [`cascade-runtime-1.0.0`](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/releases/tag/cascade-runtime-1.0.0) is the pinned release, not Git blobs |
| [`scripts/`](scripts/) and [workflows](.github/workflows/) | provision, verify, and CI; routine cached, independent canonical and toolchain smoke are distinct |
| [`GUIDANCE/`](GUIDANCE/README.md) | selective practical research guidance |
| [`COMMISSIONS/`](COMMISSIONS/) | assignments and decisions |
| [`RESEARCH/`](RESEARCH/README.md) | living, source-anchored ideas, opportunities, obligations and review perspectives |
| [`ledger/README.md`](ledger/README.md) | protected store reference, not ledger state |

The editable integrated native source tree is a proposed transition, not a claim it exists; the proposed layout and its verified dry run are in [`COMMISSIONS/CL-04/SOURCE_TREE.md`](COMMISSIONS/CL-04/SOURCE_TREE.md). Until the Owner decides, the canonical books stay an exact archive under `sources/N/`, and the delivered `CascadeLab/` and `CascadeRuntime/` keep their own manifests and self-references. Preserve and verify its starting identity and agree its placement before switching active source selection. [CLAUDE.md](CLAUDE.md) and [AGENTS.md](AGENTS.md) point here. Keep meaningful historical evidence outside the reader-facing mathematics.

# Cascade Development Environment

Cascade is a cumulative mathematical theory. This repository holds its reproducible foundations, research tools, experiments and working research memory. Start with the current question, then use the guidance and instruments that help answer it. Investigators are free to discover, disagree, be provisionally wrong and repair errors. The aim is mathematics we can understand, prove, use and challenge.

## Current work: Book III, Phase A

**B3-A03 has returned and awaits mathematical review.** It asks what makes several attributions concern one proposed candidate, and what survives a revision of that identification. Read the [return](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/3249e6089cd673153286d4f22c29ca9b22ca4c83/COMMISSIONS/B3-A03/identity/README.md) and [critique](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/3249e6089cd673153286d4f22c29ca9b22ca4c83/COMMISSIONS/B3-A03/identity/CRITIC.md) from `research/b3-a03-work` in [PR #20](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/20). The [short commission](COMMISSIONS/B3-A03/README.md) and [issued handoff](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/e0ef129380630292ab5f72163cc8bba8048bc5bc) preserve the assignment and starting state.

The latest reviewed mathematical result remains [B3-A02: designation, existence and revision](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/599b2a463fcc63cbd3cee33917dac87a3d9702f8/COMMISSIONS/B3-A02/attribution/README.md), with its [critic's stronger anchor construction](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/599b2a463fcc63cbd3cee33917dac87a3d9702f8/COMMISSIONS/B3-A02/attribution/CRITIC.md). Read it with the [reviewed limits in the B3-A03 notes](COMMISSIONS/B3-A03/NOTES.md). Both returns remain provisional.

The mathematical baseline is **locked N-r2 of Books I–II**, identified by the [foundation receipt](COMMISSIONS/B3-A01/FOUNDATION_LOCK.md). Research may expose missing foundations and propose consequential changes to either book. The original archive remains intact for comparison; mathematical adoption and a major Phase B assembly remain decisions for Will.

## Find what you need

| Purpose | Start here |
| --- | --- |
| Find live questions, opportunities or missing premises | [Research register](RESEARCH/README.md) |
| Explore rivals, operations and interpretations | [Phase A advice](GUIDANCE/PHASE_A.md) |
| Integrate results and write a coherent book | [Phase B advice](GUIDANCE/PHASE_B.md) |
| Run or inspect the available instruments | [CascadeLab capabilities](CascadeLab/CAPABILITIES.md) |
| Set up a session or understand verification | [Environment and sessions](GUIDANCE/ENVIRONMENT.md) |
| Handle sources, evidence, private records or adoption | [Source and evidence reference](GUIDANCE/SOURCE_AND_EVIDENCE.md) |
| Find earlier assignments and returns | [Commissions](COMMISSIONS/) |

The register is working research memory, not an adoption list. Consult the few entries that could change the experiment and update those whose evidence changes. Keep meaningful failures, counterexamples and unresolved premises visible. Established mathematics and earlier books are resources; historical novelty is not a research objective or a required assessment.

## Begin a session

Read the assigned commission and pin its source before working. **For Book III, start with the explicit [N-r2 research setup and verification](COMMISSIONS/B3-A01/R2_SETUP.md).** Reuse a verified build when its identity matches; provision only when needed.

For B3-A03, check research Lean changed since its issued handoff with:

```sh
python3 -I -B scripts/research-lean.py check --base e0ef129380630292ab5f72163cc8bba8048bc5bc
```

[VERSIONS.json](VERSIONS.json) and the default session commands still select original N. The [environment guide](GUIDANCE/ENVIRONMENT.md) distinguishes that default from the Book III research path. A cached build is not fresh proof verification; choose checks appropriate to the mathematical claim or changed files.

This repository is public. Keep case-bank narratives, blinded assignments, exposure records, ledger snapshots, reader packets and credentials out of Git and workflow logs; use the [protected store](ledger/README.md). Preserve third-party licenses and notices. The [source and evidence reference](GUIDANCE/SOURCE_AND_EVIDENCE.md) retains the detailed handling rules and current source arrangements.

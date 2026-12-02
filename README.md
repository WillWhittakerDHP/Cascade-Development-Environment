# Cascade Development Environment

Cascade is a cumulative mathematical theory. This repository holds its reproducible foundations, research tools, experiments and working research memory. Start with the current question, then use the guidance and instruments that help answer it. Investigators are free to discover, disagree, be provisionally wrong and repair errors. The aim is mathematics we can understand, prove, use and challenge.

## Current work: Book III, Phase A

**B3-A04 has returned and has a bounded mathematical review.** Start with the [review and next-question recommendation](COMMISSIONS/B3-A04/REVIEW.md), then the [return](COMMISSIONS/B3-A04/harel/README.md), [critic](COMMISSIONS/B3-A04/harel/CRITIC.md) and [PR #24](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/24). The [approved brief](COMMISSIONS/B3-A04/README.md) records the assignment. The return connects one Harel configuration construction to inquiry and a guarded operation, with its interpretation supplied explicitly. The next substantive question is under discussion; no subsequent commission is issued here.

**B3-A03 has a bounded mathematical review.** It establishes a worked account of sourced identification and revision, with a useful anchor comparison and remaining limits. Read the [review](COMMISSIONS/B3-A03/REVIEW.md), then the original [return](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/3249e6089cd673153286d4f22c29ca9b22ca4c83/COMMISSIONS/B3-A03/identity/README.md), [critique](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/3249e6089cd673153286d4f22c29ca9b22ca4c83/COMMISSIONS/B3-A03/identity/CRITIC.md) and [PR #20](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/20). The [short commission](COMMISSIONS/B3-A03/README.md) preserves the assignment; the [source notes](COMMISSIONS/B3-A03/NOTES.md) retain the reviewed B3-A02 background. These are provisional research results.

The mathematical baseline is **locked N-r2 of Books I–II**, identified by the [foundation receipt](COMMISSIONS/B3-A01/FOUNDATION_LOCK.md). Research may expose missing foundations and propose consequential changes to either book. The original archive remains intact for comparison; mathematical adoption and a major Phase B assembly remain decisions for Will.

**Current discussion:** Will's [state-through-interfaces proposal](RESEARCH/records/R-20261202-state-through-interfaces.md) enriches the next question with passive and hidden conditions, exterior evidence, and whole conditions composed from differently typed parts. The [review's recommendation](COMMISSIONS/B3-A04/REVIEW.md#ranked-next-questions) incorporates it.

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

For B3-A04, check research Lean changed since its approved proposal with:

```sh
python3 -I -B scripts/research-lean.py check --base 7ba98200b52706464c19b2a3c6c8f2e243514409
```

[VERSIONS.json](VERSIONS.json) and the default session commands still select original N. The [environment guide](GUIDANCE/ENVIRONMENT.md) distinguishes that default from the Book III research path. A cached build is not fresh proof verification; choose checks appropriate to the mathematical claim or changed files.

This repository is public. Keep case-bank narratives, blinded assignments, exposure records, ledger snapshots, reader packets and credentials out of Git and workflow logs; use the [protected store](ledger/README.md). Preserve third-party licenses and notices. The [source and evidence reference](GUIDANCE/SOURCE_AND_EVIDENCE.md) retains the detailed handling rules and current source arrangements.

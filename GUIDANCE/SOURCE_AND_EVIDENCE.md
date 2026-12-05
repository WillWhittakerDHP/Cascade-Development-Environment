# Sources and evidence

[Repository front door](../README.md) · [Environment](ENVIRONMENT.md) · [Research memory](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/main/CascadeServer/research/FORMAT.md)

These notes distinguish the mathematics being used, the evidence for a result, and the materials available to a session. The [phase guides](README.md) discuss investigation and assembly.

## Adopted sources

[VERSIONS.json](../VERSIONS.json) is the single record of which Books I–II foundation is adopted, and of every registered foundation's exact archive, native manifest, runtime lock and compiled build key. Each foundation's adoption receipt states its standing and verification qualifications; `python3 -I -B scripts/foundation.py list` shows them together. The tools use the adopted foundation unless a command names another one.

| Resource | Identity and standing |
| --- | --- |
| Registered Books I–II foundations | Exact identities in `VERSIONS.json`; standing and qualifications in each receipt, such as the [N-r2 foundation lock](../COMMISSIONS/B3-A01/FOUNDATION_LOCK.md) |
| CascadeLab and CascadeRuntime | [1.0.0 adopted December 1](../COMMISSIONS/CL-03/ADOPTION.md); later versions are identified by their manifests, locks and change notes |
| Historical preparation and research returns | Evidence at their stated sources and scopes; a returned or merged experiment does not by itself replace the adopted books |

Earlier sources such as Book I Phase L and original N retain their identities, and evidence remains attached to the source it was produced on. A receipt's qualifications travel with the foundation: for example, the N-r2 lock records that separate kernel replay, the L replay and eighteen benchmark rows were not rerun on r2.

## Stability, amendments and adoption

Stable sources make comparison and reproduction possible. Phase A can still reveal that earlier definitions, interpretations, organization or proofs need consequential reconstruction. Develop and explain those proposals on identifiable research sources while retaining the adopted archive for comparison. A proposal's mathematical value and its adoption as the shared foundation are distinct questions.

A branch can move; a commit identifies a source state. Archive digests identify delivered bytes, and native manifests identify their payloads. Preserve these identities and existing qualifications when citing, comparing or rebuilding results. Source-dependent caches, directories and traces belong to the source and toolchain that produced them; a matching name alone does not establish compatibility.

The adopted archives are retained under `sources/`. Source selection is recorded in `VERSIONS.json`.

## What the evidence establishes

Lean proves the statement expressed by the actual definitions and hypotheses. That proof does not by itself show that an encoding captures an original question or record. Read consequential definitions and premises alongside the interpretation, and distinguish what was observed, what was supplied, and what follows mathematically. Conceptual explanation, rival interpretations and counterexamples remain substantive parts of understanding the result.

Compiled evaluation, a kernel-checked theorem, bounded independent agreement and observed runtime provide different evidence. A resource refusal, parser rejection, execution failure or unperformed check should retain its actual meaning. A restored compiled cache is not fresh verification. [Verification paths](ENVIRONMENT.md#what-verification-checks) explain the checks supported here.

CascadeLab supports discovery and execution; the native mathematics remains independently usable. A lookup hit, imported module, matching printed type or validated source trace does not establish mathematical reuse. The [inheritance tools](../CascadeLab/docs/INHERITANCE_REVIEWER.md) help locate candidates; actual proof dependencies, a linking theorem or a separating example establish the relationship. Meaningful failures and unresolved interpretations belong with their research evidence and in the [register](../RESEARCH/README.md).

## Public and protected material

The repository is public under the [December 1 visibility decision](../COMMISSIONS/CL-03/VISIBILITY.md). Commits, releases, PRs and workflow logs are public surfaces. Case narratives, blinded assignments, prior draws, exposure records, reader packets, ledger snapshots and credentials remain outside them. The [ledger guide](../ledger/README.md) explains protected access and the limits of the recovered case history; phase advice explains how cases can help an investigation.

Preserve third-party licenses and notices. Runtime licenses are retained in [CascadeRuntime/LICENSES](../CascadeRuntime/LICENSES/). Public visibility does not itself grant a license to the project material.

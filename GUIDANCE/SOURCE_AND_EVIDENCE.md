# Sources and evidence

[Repository front door](../README.md) · [Environment](ENVIRONMENT.md) · [Research register](../RESEARCH/README.md)

These notes distinguish the mathematics being used, the evidence for a result, and the materials available to a session. The [phase guides](README.md) discuss investigation and assembly.

## Adopted sources and tool defaults

| Resource | Identity and standing |
| --- | --- |
| Books I–II N-r2 | Adopted and locked for Book III; exact archive, 372-file native manifest, build key and qualifications are in the [foundation lock](../COMMISSIONS/B3-A01/FOUNDATION_LOCK.md) |
| Original Books I–II N | Preserved adopted milestone and the 1.0.0 environment default; exact archive and 374-file native manifest are in [VERSIONS.json](../VERSIONS.json) |
| CascadeLab and CascadeRuntime 1.0.0 | [Adopted December 1](../COMMISSIONS/CL-03/ADOPTION.md); separately identified by their manifests and runtime lock |
| Historical preparation and research returns | Evidence at their stated sources and scopes; a returned or merged experiment does not by itself replace the adopted books |

Book I Phase L and original N retain their earlier identities. N-r2's lock preserves qualifications: the repairer's logs reported fresh compilation and native checks, while separate kernel replay, the L replay and eighteen benchmark rows were not rerun on r2. Earlier evidence remains attached to its original source. The [environment guide](ENVIRONMENT.md) explains how to select N-r2 explicitly instead of the original-N default.

## Stability, amendments and adoption

Stable sources make comparison and reproduction possible. Phase A can still reveal that earlier definitions, interpretations, organization or proofs need consequential reconstruction. Develop and explain those proposals on identifiable research sources while retaining the adopted archive for comparison. A proposal's mathematical value and its adoption as the shared foundation are distinct questions.

A branch can move; a commit identifies a source state. Archive digests identify delivered bytes, and native manifests identify their payloads. Preserve these identities and existing qualifications when citing, comparing or rebuilding results. Source-dependent caches, directories and traces belong to the source and toolchain that produced them; a matching name alone does not establish compatibility.

The [CL-04 source-tree proposal](../COMMISSIONS/CL-04/SOURCE_TREE.md) records an identity-preserving import experiment. It is historical evidence, not a claim that an editable integrated tree has replaced the adopted archives. Source selection remains explicit in `VERSIONS.json` and the N-r2 lock.

## What the evidence establishes

Lean proves the statement expressed by the actual definitions and hypotheses. That proof does not by itself show that an encoding captures an original question or record. Read consequential definitions and premises alongside the interpretation, and distinguish what was observed, what was supplied, and what follows mathematically. Conceptual explanation, rival interpretations and counterexamples remain substantive parts of understanding the result.

Compiled evaluation, a kernel-checked theorem, bounded independent agreement and observed runtime provide different evidence. A resource refusal, parser rejection, execution failure or unperformed check should retain its actual meaning. A restored compiled cache is not fresh verification. [Verification paths](ENVIRONMENT.md#what-verification-checks) explain the checks supported here.

CascadeLab supports discovery and execution; the native mathematics remains independently usable. A lookup hit, imported module, matching printed type or validated source trace does not establish mathematical reuse. The [inheritance tools](../CascadeLab/docs/INHERITANCE_REVIEWER.md) help locate candidates; actual proof dependencies, a linking theorem or a separating example establish the relationship. Meaningful failures and unresolved interpretations belong with their research evidence and in the [register](../RESEARCH/README.md).

## Public and protected material

The repository is public under the [December 1 visibility decision](../COMMISSIONS/CL-03/VISIBILITY.md). Commits, releases, PRs and workflow logs are public surfaces. Case narratives, blinded assignments, prior draws, exposure records, reader packets, ledger snapshots and credentials remain outside them. The [ledger guide](../ledger/README.md) explains protected access and the limits of the recovered case history; phase advice explains how cases can help an investigation.

Preserve third-party licenses and notices. Runtime licenses are retained in [CascadeRuntime/LICENSES](../CascadeRuntime/LICENSES/). Public visibility does not itself grant a license to the project material.

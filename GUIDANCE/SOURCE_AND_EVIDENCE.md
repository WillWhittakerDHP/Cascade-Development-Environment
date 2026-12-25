# Sources and evidence

[Repository front door](../README.md) · [Environment](ENVIRONMENT.md)

These notes distinguish the mathematics being used, the evidence for a result, and the materials available to a session. The [phase guides](README.md) discuss investigation and assembly.

## Adopted sources

[VERSIONS.json](../VERSIONS.json) is the single record of which foundation is adopted, and of every registered foundation's exact archive, native manifest, runtime lock and compiled build key. `python3 -I -B scripts/foundation.py list` shows them together. The tools use the adopted foundation unless a command names another one.

CascadeLab and CascadeRuntime versions are identified by their manifests and locks. A returned or merged experiment does not by itself replace the adopted mathematics. Evidence remains attached to the source it was produced on, and a receipt's qualifications travel with the foundation.

## Stability, amendments and adoption

Stable sources make comparison and reproduction possible. Phase A can still reveal that adopted definitions, interpretations, organization or proofs need consequential reconstruction. Develop and explain those proposals on identifiable research sources while retaining the adopted archive for comparison. A proposal's mathematical value and its adoption as the shared foundation are distinct questions.

A branch can move; a commit identifies a source state. Archive digests identify delivered bytes, and native manifests identify their payloads. Preserve these identities and existing qualifications when citing, comparing or rebuilding results. Source-dependent caches, directories and traces belong to the source and toolchain that produced them; a matching name alone does not establish compatibility.

`VERSIONS.json` records each registered release: its tag and commit, the digest of its archive, the digest of its native manifest and its number of files. `active_release` there is the source in use. `inspect_definition`, `search_theorems` and `source_read` read its Lean, and `get_active_foundation` gives its identity.

## What the evidence establishes

Lean proves the statement expressed by the actual definitions and hypotheses. That proof does not by itself show that an encoding captures an original question or record. Read consequential definitions and premises alongside the interpretation, and distinguish what was observed, what was supplied, and what follows mathematically. Conceptual explanation, rival interpretations and counterexamples remain substantive parts of understanding the result.

Compiled evaluation, a kernel-checked theorem, bounded independent agreement and observed runtime provide different evidence. A resource refusal, parser rejection, execution failure or unperformed check should retain its actual meaning. A restored compiled cache is not fresh verification. [Verification paths](ENVIRONMENT.md#what-verification-checks) explain the checks supported here.

CascadeLab supports discovery and execution; the native mathematics remains independently usable. A lookup hit, imported module or matching printed type does not establish mathematical reuse. The [inheritance tools](../CascadeLab/docs/INHERITANCE_REVIEWER.md) help locate candidates; actual proof dependencies, a linking theorem or a separating example establish the relationship.

## Public and protected material

The repository is public. Commits, branches, releases and workflow logs are public surfaces. Quoting a case is fine. The bank's store, blinded assignments, exposure records, reader packets, ledger snapshots and credentials remain outside them. The [ledger guide](../ledger/README.md) explains protected access; phase advice explains how cases can help an investigation.

Preserve third-party licenses and notices. Runtime licenses are retained in [CascadeRuntime/LICENSES](../CascadeRuntime/LICENSES/). Public visibility does not itself grant a license to the project material.

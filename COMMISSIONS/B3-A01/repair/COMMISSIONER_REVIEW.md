# Commissioner's review of N-r1 and bounded follow-up

Reviewed [PR #10 at b516a43](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/10). **Recommendation: return the paragraph in Book II §3.3 for a small correction before the Owner locks the foundation.** The per-class construction and the soundness direction of the new probe survive review.

## C1 · The condition protects a listed answer. It need not preserve the record.

Take one listed bearer, two classes A and B in one perspective, no constraints or laws, and a question reading class A. Compare these original records.

| Record | A | B | Memberships encoded as true | Scope on reading A |
|---|---|---|---|---|
| First | decided no | open | none | unclassified along this perspective |
| Second | open | decided no | none | unclassified along this perspective |

Both records satisfy `SplitOK` by its second disjunct. Both have the same `Spec` under `Encodes`, so any fixed question to this specification receives the same reply. The record-level answer to “did the record rule out A?” differs. This follows directly from `Encodes`, `Spec.inPersp` and `Spec.cellScope`. It is compatible with `listed_decides`: that theorem applies only when the marker is listed. Separate positive and explicit negative classes for each original class distinguish the records.

An independent finite check of 729 three-valued records on two bearers and three classes (perspectives {A,B} and {C}) found 441 satisfying the general split. In every one, a covered perspective had no open membership among its candidates. With the signed per-class encoding, each tested perspective was covered exactly when every candidate's record decided that class. This was a finite calculation from the definitions, separate from the supplied Lean execution.

**Requested change.** Say exactly what the general split guarantees: an open membership in a perspective that is read prevents a listed certification. Give the signed per-class construction when individual yes/no/open entries must be preserved. Keep the interval-of-suppliers reading when the semantic question is which memberships may actually hold. In the overlap example, a second bearer must be *positively classified* in a moved class; a merely decided negative cannot supply that membership. Phrase the false listed negative as a possibility, since another gap in the same input can trigger a different marker. In OPERATIONS, describe the split as sufficient for the above guarantee. An unsplit perspective can already reveal a bearer when none of its classes contains that bearer. Align affected generated text and include the two-record example as a small detached regression alongside the existing controls.

## D1 · Checked against the original

The original N return ZIP is `d9b142fa0c6458e02633c9d8351fef53eea34954b2fcaf68aef574c0c8592be1`. All 943 listed payload hashes matched. Three original files under `DETACHED/VERIFICATION/critics/` resolve the provenance question.

| File | Location and finding | SHA-256 |
|---|---|---|
| `README.md` | Lines 14–16 describe the edits as the critic's wording or narrower. | `2a68ff636f0d4994f4264d3e4d3931b3d8287d3a684768f90beba1342fed1e50` |
| `r4/FINAL_CRITIC_R4.md` | Line 124 explicitly quantifies over each bearer in each new perspective. | `ebcac3209a1f0fd0ecdab8f9bd5456529d311d31e2a8ce2a509525f7010c0da1` |
| `r4/BookII_after_r4.diff` | The added line 22 instead describes moving the classes left open for one bearer. Adopted N contains that edit. | `292275b39305fa1a8b366f01bc01517bbaea746b419cfcb245a3f246630b4a33` |

The repairer's substantive correction is confirmed. Cite this independent check when updating the detached D1 disposition.

## Source and build evidence

The commissioner's byte comparison confirmed the archive and native-manifest identities supplied for r1, 372/372 payloads, twelve changed files and two removed bytecode caches. The only changed Lean files were `Organization/CellScope.lean` and `Cascade/AskScoped.lean`. After removing block comments their contents were identical to N. The recorded fresh compilation, 27 README checks, controls, downstream import and stale-cache refusals are the investigator's execution evidence. This review did not rerun Lean. The separate kernel replay, L replay and 18 benchmark rows remain unperformed on r1. The release workflow at this pin invokes kernel replay and README checks; do not promise L replay or the benchmark rows from that workflow alone.

**Packaging qualification.** The published ZIP hashes to `e05e9ecb4cafcc8cb527a375a9e93584d217e7109da7fb297c4573dd46c6e3bd`. Repacking the extracted 372 files using the supplied script under Python 3.12.16/zlib 1.3.2 and Python 3.13.5/zlib 1.3.1 produced ZIP `ad57acb27f328677c42830e18945ad97a54e51092e3620f837a94d2058175d57` in both cases. All 373 uncompressed entries, including the manifest, were identical to the published archive. The compressed lengths differed. F1's native integrity fix stands. Scope the byte-repack claim to the tested toolchain and record the producer if available.

Return the narrow revision on PR #10 with its own archive and manifest digests. Preserve the r1 identity and say which checks ran on the revised bytes. The Owner's lock decision and the downstream selection of that lock precede release of the Book III state investigation.

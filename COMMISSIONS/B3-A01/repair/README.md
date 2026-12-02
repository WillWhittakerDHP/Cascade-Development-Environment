# B3-A01 · Repair return: candidate `N-r2`, revising `N-r1` after the commissioner's review

**This is a candidate for Will's lock decision. It does not adopt anything.** `VERSIONS.json` still selects N. The
runtime, the Lab and CI still pin N. The Book III hold is unchanged. The repairer cannot adopt this candidate or
authorize state research.

## Identity for the lock decision: N-r2

| | |
|---|---|
| Name (provisional) | `N-r2`: bounded repair candidate 2 of Version N, 2026-12-02. It revises N-r1 per [`COMMISSIONER_REVIEW.md`](COMMISSIONER_REVIEW.md). |
| **Archive SHA-256** | **`4af9ec4a88af1b456d7c8780567b2c86bfcac7ac2cdcf71c7f304e43083d5ec4`** (1,987,517 bytes) |
| **Native manifest SHA-256** | **`3d348586edf5eb4eb9b4612e385a5260d4c61c40475501bdc74a31bd137239a8`** |
| **Native files** | **372**. Against N: 12 changed, 2 removed (`tools/__pycache__/*.pyc`), 0 added. Against N-r1: 5 changed. |
| Lean / Mathlib | Lean 4.35.0 `eb6cafb7…`; Mathlib `56a00585…`. The lake files are unchanged from N. |
| Build key (runtime formula) | `0100a243e0214a15e1591280e1b01fbb808584aa33212ffb53b0edb3c2629dea` |
| Producer | CPython 3.13.18, zlib-ng 1.3.1 (compat 1.3), Linux x86_64 ([`PRODUCER.txt`](../../../sources/N-r2-candidate/PRODUCER.txt)) |
| Bytes | [`sources/N-r2-candidate/`](../../../sources/N-r2-candidate/): archive, `SHA256SUMS`, external `NATIVE_MANIFEST.sha256` |
| Diffs | [`N_to_r2.diff`](N_to_r2.diff) and [`r1_to_r2.diff`](r1_to_r2.diff), text files only |

**N-r1 is preserved, unchanged and superseded as the recommendation.** Archive
`e05e9ecb4cafcc8cb527a375a9e93584d217e7109da7fb297c4573dd46c6e3bd`, manifest
`ced06e24e62c39021abd2d04b6de552426cfbddb186e5bd2b163001c83ce2187`, 372 files, build key `651dd779…`. It is kept in
[`sources/N-r1-candidate/`](../../../sources/N-r1-candidate/), and its evidence is in [`logs/`](logs/) at commit
`b516a43`. N is unchanged at `sources/N/`.

## The commissioner's review, item by item

| Review item | Disposition in r2 |
|---|---|
| **C1, the scope of the general split.** The split protects a `listed` answer; it does not preserve the record. | Agreed and confirmed independently ([`probes/r7_two_records.lean`](probes/r7_two_records.lean)). The records "A decided no, B open" and "A open, B decided no" both satisfy the condition. They encode to the same specification and get the same `unclassifiedAlong` marker. Book II §3.3 now presents three supplies, each with its own guarantee. **Split**: an open membership in a perspective read prevents `listed`. **Signed per-class**: also preserves every yes, no and open entry. **Interval of suppliers**: answers which memberships may actually hold. |
| **C1, the overlap example.** The second bearer must be *positively* classified in a moved class. | Now "a second bearer that the record **places in** one moved class and leaves open in another". |
| **C1, the false `listed` negative is only a possibility.** Another gap can trigger a different marker. | Now "its open membership **can then be** answered as a *no* marked `listed`". |
| **OPERATIONS.** The split is sufficient, not necessary. An unsplit perspective already reveals a bearer that none of its classes contains. | The hypothesis cell now says that splitting is **sufficient** for an open membership in a perspective read to prevent `listed`, notes that an unsplit perspective already reveals such a bearer, and says that the signed split also preserves each entry. |
| **Generated text.** | The `CellScope.lean` module docstring now states the guarantees in the same way. `technical/01_answering.md` and `SOURCES.sha256` are regenerated. |
| **The two-record regression.** | Added as the detached probe `probes/r7_two_records.lean`, with an inverted control. It also recomputes the commissioner's finite check from N's own `Spec.inPersp`: 729 records; 441 satisfy the split; under the split, no covered perspective hides an open membership; some record without the split violates that; and under the signed encoding a class's perspective covers both candidates exactly when the class is decided for both. The r6 probe header is rescoped to protection only. |
| **D1.** | [`D1_CORRECTION.md`](D1_CORRECTION.md) now cites the commissioner's independent check against the original N return ZIP `d9b142fa…` and the three critics files, with their hashes and lines. Those values are the commissioner's; I did not have the ZIP. |
| **Packaging qualification.** | The claim of a reproducible repack now holds only for the recorded producer. Under CPython 3.13.18 / zlib-ng 1.3.1 the script reproduces both published archives byte for byte. The commissioner's other zlib builds gave identical entries but different compressed bytes. Identity should bind to the native manifest. See the [`tools/package_candidate.py`](tools/package_candidate.py) docstring. |
| **CI promise.** | Corrected below. The release workflow at this pin runs a kernel replay and the README checks. It does **not** run the L replay or the 18 benchmark rows. |

No definition, theorem, proof, proof obligation or public answer contract changed. The changes are prose and docstrings
only.

## Checks run on the r2 bytes

All of these ran on a fresh extraction of the r2 archive, in this session. The logs are in [`logs-r2/`](logs-r2/).

1. **Identity.** Archive and manifest digests; manifest check 372/372; producer recorded
   ([`00_identity.txt`](logs-r2/00_identity.txt)).
2. **Fresh build on the pinned dependencies.** A scratch runtime kit whose lock `n` entry names r2
   ([`tools/RUNTIME_LOCK_scratch_candidate.diff`](tools/RUNTIME_LOCK_scratch_candidate.diff)) refused the bundle's N
   build ("key differs") and compiled r2 from source: **438 modules built, 0 replayed, 0 errors**, audit included, 14
   min ([`02_…`](logs-r2/02_candidate_runtime_provision.log)).
3. **The README's documented checks, command by command.** **27/27** matched their documented expectation: tests,
   import and book checks, the negative controls, `check_docs --examples` and `check_order`
   ([`native_checks/SUMMARY.tsv`](logs-r2/native_checks/SUMMARY.tsv)).
4. **Probes** ([`probes_SUMMARY.txt`](logs-r2/probes_SUMMARY.txt)). The positive probes `r5_move_open_classes`,
   `r5_uncalled_law`, `r6_split_condition` and `r7_two_records` exit 0. The inverted controls each fail with exactly
   one error, `#guard … did not evaluate to true`, at the inverted guard: `r5…_INVERTED_b` line 69, `r6…_INVERTED` line
   141, `r7…_INVERTED` line 71.
5. **Before/after comparison.** The tree is byte-identical before and after steps 3–4: 372/372, nothing added outside
   `.lake/`, no `__pycache__` ([`post_run_compare.txt`](logs-r2/post_run_compare.txt)).
6. **Comparison with N.** Declarations: 22,251, none added, removed or changed in kind, module, type or type hash
   ([`decl_compare.txt`](logs-r2/decl_compare.txt)). The outputs of the five native tests are byte-identical to N's
   ([`behaviour_compare.txt`](logs-r2/behaviour_compare.txt)).
7. **Downstream selection.**
   - A Book III file (`probes/B3Smoke.lean`) importing r2 compiles in a clean environment, with axioms
     `[propext, Classical.choice, Quot.sound]`.
   - Runtime 1.0.0 refuses r2.
   - The Lab's `verify-n` and `dir check` refuse N-bound results for r2.
   - The selected N's directory stays fresh and canonical.
   - The r2 kit expects key `0100a243…`, so it does not accept r1's build stamp `651dd779…`.

   Evidence: [`downstream_import.log`](logs-r2/downstream_import.log), [`stale_isolation.txt`](logs-r2/stale_isolation.txt).

**Not run on r2.** A separate `leanchecker` kernel replay, the L replay and the 18-row benchmark validation. Step 2's
fresh compile kernel-checks every declaration as it is built. The release workflow at this pin can supply the kernel
replay and README checks once a branch selects the candidate. The L replay and benchmark rows need their own runs; that
workflow alone does not provide them. The closeout's aggregate results remain historical evidence about N.

## On acceptance (not done here; each step binds to the accepted identity)

1. Runtime minor version with this `n` entry (1.0.0 kept for N).
2. `provision --fresh`, then `pack --kinds n-build`. The release asset is published by the Owner.
3. `pin`.
4. Lab pin update (`N_ARCHIVE_SHA256`, `N_MANIFEST_SHA256`, `N_NATIVE_FILES = 372`), then `dir build` and
   `selftest --lean`.
5. A new `VERSIONS.json` source entry, keeping N's.

The commissioner then issues the state assignment on that usable pin.

## Unresolved, and qualifications

- **D1's file-level check** rests on the commissioner's comparison against `d9b142fa…`. I did not re-run it.
- **The L replay, 18-row validation and `leanchecker` replay** are not run on r2; see above.
- **The archive digest is producer-specific.** The native manifest is the content identity.
- **The Book I nit** (`ans_of_ans_bot`) is outside this assignment and unchanged.
- **The register.** Closeout records such as `R-20261201-n-c1-partial-classification-remedy` stay as they are until the
  Owner decides. The live obligations carry forward unchanged.

## Recommendation

Lock **N-r2**:
- archive `4af9ec4a88af1b456d7c8780567b2c86bfcac7ac2cdcf71c7f304e43083d5ec4`;
- manifest `3d348586edf5eb4eb9b4612e385a5260d4c61c40475501bdc74a31bd137239a8`;
- 372 files.

The commit carrying it is given in PR #10. N-r2 makes the review's narrow correction to C1 and keeps the other repairs
of r1, with the compiled mathematics unchanged from N.

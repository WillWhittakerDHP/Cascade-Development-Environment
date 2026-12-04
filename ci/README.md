# Cascade CI bootstrap — CL-03

Status: infrastructure candidate; not canonical mathematics or adoption evidence.

This deliberately small, independent Lake package uses the exact Lean 4.35.0
toolchain and nine dependency revisions from Books I–II (Version N; N-r2 keeps the same pins)
(archive SHA-256 023f045e45a3603fd3925efcbc02cd70dac1260d7e9bbb3f71edf159da025e91;
native manifest SHA-256 554151c131ae7bf823ec2376f4d99ca79223685dcffcee4654b50722497934d2).
The dependency lock is adapted only to the smoke package name. It does not
import or modify Cascade. The check proves a small theorem, verifies the
checked-out revisions, and demands rejection of a deliberately false proof.

The workflow uses leanprover/lean-action v1.7.1 at a fixed commit, with
GitHub and Mathlib caches enabled. It uses GitHub-hosted Linux, read-only
workflow permissions, and no secrets or Mac access. GitHub Actions usage
and cache storage may be billable. No schedule is configured.

## Integration in CL-03

Once the repository's actual Cascade deployment layout is established, add
native CI using the exact locked source or explicitly authorized repaired
successor, with its actual package directory and native README checks.
Keep smoke and native verification separately named. Missing native inputs
must fail a native job, not silently pass or be described as verified.
Reuse the Lab/runtime bootstrap and verified pinned caches where suitable;
test the standard Lean Action route and the release-asset route rather
than assume either works. Do not change mathematical definitions to make
CI pass. Use isolated scratch work and an empty Python pycache prefix
with -I -B, then compare the exact manifest before and after.

Native verification must cover the native build, audit, Lean test files,
import/book boundaries, document checks and planted negative controls,
with diagnostic-aware rejection checks. A cached successful run is not a
clean source-bound release verification. No adoption or detached closeout
qualification is discharged by this smoke test. Use a separate explicit
release-verification procedure when required.

Return workflow run URLs, exact commit and dependency identities,
cache hit/miss, elapsed time, failures and remaining limitations. Do not
claim a new run passed before the actual result is available.

# Editable integrated source tree — proposal and verified import (CL-04)

**Decision needed from the Owner; nothing here changes the selected source.** `VERSIONS.json` still selects the exact
archive `sources/N/…_Version_N_2026-12-01.zip`; the N lock, its qualifications (F1/O-1, C1–C5, D1) and the Book III
hold are unchanged. No native byte, meaning or API changes.

## What exists

- **Branch `cl04/source-import`** = this branch plus **one import-only commit** that adds `CASCADE/` (N's `NATIVE/`
  tree, 374 files) and `sources/N/NATIVE_MANIFEST.sha256` (N's external manifest, `554151c1…`), both byte-identical
  to the archive. The archive stays where it is, unedited.
- **`scripts/import-native-source.sh`**: `dry-run` (extract to scratch, verify, report), `apply` (copy + `git add -f`),
  `verify-commit REV` (re-export `CASCADE/` from a commit with `git archive` and check every file against N's
  manifest, plus the exact count). Exit 0 only on 374/374 and nothing extra tracked.

## Mapping (archive → git)

| archive | git | notes |
|---|---|---|
| `NATIVE/**` (374 files) | `CASCADE/**` | same relative paths; `BOOK/`, `LEAN/`, `BENCH/`, `tools/`, `README.md` kept together; imports unchanged |
| `NATIVE_MANIFEST.sha256` | `sources/N/NATIVE_MANIFEST.sha256` | external to the tree, as in the archive; digest `554151c1…` |
| `NATIVE/tools/__pycache__/*.cpython-313.pyc` (2) | tracked with `git add -f` | `.gitignore` excludes `*.pyc`; they are part of N's identity, so they are kept, not cleaned (F1 stays a recorded qualification) |
| file mtimes | not represented | git does not store them. As with any extraction, the shipped `gen_docs` cache is stale on checkout (F1): run N's Python checks on a scratch export or with `python3 -I -B -X pycache_prefix=`, never in the tracked tree |

Exclusions: none. Symlinks: 0. Executable bits: 0. Line endings: no `.gitattributes`, so git stores bytes as given.

## Verification performed (this session)

- `dry-run`: archive `023f045e…` ok; 374/374 files match manifest `554151c1…`; only the two `.pyc` files would be
  ignored without `-f`.
- `apply` + commit, then `verify-commit <import commit>` from a clean `git archive` export: 374/374, count exact.
- Negative control: a scratch commit changing one byte under `CASCADE/` → `verify-commit` fails on content mismatch
  (exit 1). Receipts and exact hashes: `CLOSEOUT.md`.

## Proposed transition (only on an explicit Owner decision)

1. **Accept the layout:** merge the import-only commit after the guidance PR, and tag it (e.g. `books-N-import`; tags
   are created by the Owner). This is an identity-preserving import, not a new mathematical version.
2. **Then, when the Owner lifts or narrows the N lock:** switch `VERSIONS.json` `source` to the tracked tree with its
   `native_manifest_sha256` and file count, keeping the archive entry for reproducibility. Before that switch, the
   Lab's source pin (`CascadeLab/cascadelab/__init__.py`), `scripts/session-check.sh` and both CI tiers read the
   archive; each needs a small, tested change to extract-or-read `CASCADE/` with the same manifest check. That is a
   Lab/runtime version change under `CascadeLab/PROCEDURE.md`, not part of this import.
3. **Afterwards:** mathematical changes go on research branches off an exact commit; routine CI checks integration,
   but it **pins N**: a candidate that changes `CASCADE/` needs candidate-specific verification (fresh build under a new
   runtime build key, kernel replay, native checks, directory rebuilt for its manifest) before any merge. Named
   releases get a tag, an archive and a manifest; older ones stay reproducible.

Review weight follows the README: editorial fix → small review; conservative theorem → proof, scope, affected tests;
foundational/contract change → explicit amendment review; major edition → Phase B and fresh verification.

# Cascade CI files

`commission-labels.json` is the list of commission labels a corpus module or namespace may not carry (read by
`CascadeMemory/consolidation/integrity.py`). `tree.json` is the register, read by
`scripts/check_tree.py`, of the directories and, by name, of every file that is neither code nor data.

## The Lean smoke package (`lean-smoke/`)

This deliberately small, independent Lake package uses the exact Lean 4.35.0
toolchain and nine pinned dependency revisions. It does not
import or modify Cascade. The check proves a small theorem, verifies the
checked-out revisions, and demands rejection of a deliberately false proof.

The workflow uses leanprover/lean-action v1.7.1 at a fixed commit, with
GitHub and Mathlib caches enabled. It uses GitHub-hosted Linux, read-only
workflow permissions, and no secrets or Mac access. GitHub Actions usage
and cache storage may be billable. No schedule is configured.

It establishes nothing about Cascade itself; native verification is a separate check.

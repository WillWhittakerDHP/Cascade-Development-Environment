# Contract reviews

One file per release move, `<old build>__<new build>.json` (schema `CASCADELAB-CONTRACT-REVIEW-1`), written by
`cascadelab contract-review compare OLD NEW --write` from two snapshots in `snapshots/` (made by
`cascadelab contract-review snapshot` in a workspace on each build). `cascadelab freshness` shows the state of the
review whose new side is the active build, beside execution freshness and never merged with it.

- **review needed:** a cited module's bytes, a cited declaration's type, or the type of a declaration it reaches
  changed or vanished. A passing self-test does not clear it.
- **clear (judged):** someone recorded a judgment with `contract-review clear REVIEW ID --judgment
  meaning-unchanged|contract-updated --reason … --by …`.
- **advisory:** only modules holding declarations it reaches changed bytes. Listed for the reviewer; not flagged.

The script is a change detector, not a guarantee. It can miss a body change in a declaration outside the cited
modules (advisory only), anything in Mathlib, and anything an instrument relies on but doesn't cite. See
`cascadelab/contracts.py` and MIGRATION_RUNBOOK.md (Routine 3).

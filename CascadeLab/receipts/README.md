# Self-test receipts

Each file here is one `cascadelab selftest --lean --receipt` run (schema `CASCADELAB-RECEIPT-1`), filed by the
build it ran on. `cascadelab freshness` reads them; nothing else decides whether an instrument is fresh.

- Receipts are in the Lab change that made them, and the release sweep (MIGRATION_RUNBOOK.md, Routine 1
  step 5 and Routine 3) adds one per build. Never edit a receipt; delete it when the source it tested has
  changed or a later run of the same source and build replaces it.
- A receipt records outcomes under release rule 1: pass, skip (only on recorded `INAPPLICABLE:` grounds) or fail
  (including tests that couldn't run). An Owner exception is a ruling recorded with the release, not here.
- This directory is outside the Lab's `MANIFEST.sha256`: receipts are evidence about the Lab, not part of it.

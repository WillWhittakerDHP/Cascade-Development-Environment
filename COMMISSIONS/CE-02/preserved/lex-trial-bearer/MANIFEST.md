# lex-trial-bearer: files changed since creation (CE-02 Part B, migration-assistant-1)

Source workspace `lex-trial-bearer` (branch `lab/lex-trial-bearer`, never pushed), build `1.0.0+lean4.35.0-9c03b66968fedf4a`, created 2026-12-04T19:27:06Z by oauth:Claude, no commission, pinned "ordinary". Purpose: "Lexicographer trial: Lean probes for the bearers-are-not-blobs ruling (informal, no records)". Listing 2026-12-06: `find W -type f -newermt <checkout mtime + 5 s> -not -path '*/.lake/*'` with sha256, looked up against every blob on every branch of this repository.

| Workspace path | sha256 | Status |
|---|---|---|
| LexTrial/BearerBlob.lean | 0cb6c96d88ece3c1eebb43b3ba7ccad802576dd769c0e3216fd897f284e3241d (3169 bytes) | preserved here, byte-identical |
| LexTrial/VaryingPlacement.lean | fd8cf318ca8e5bb3797fa3fce51e8fc442d042958e5bf3d80d9aba22898db410 (989 bytes) | preserved here, byte-identical |
| LexTrial/Coref.lean | 8fcda878da7cf0b7879c0fc2554e587c04db191108596fe3596894c7ce932047 (562 bytes) | preserved here, byte-identical |

Examination (migration assistant, not the archivist): lexicographer trial 1 against Cascade 1.0.0 for the Owner's ruling `2026-12-04-bearers-are-not-blobs-blob-placement-is-attributed-to`. `BearerBlob.lean` defines `placedAt` (μ⁻¹ through the release's `ConstituentOf`) and proves `constituent_world_free`, `candidateBearer_withOrg`, `candidateBearer_reorganizeBy`, `unplaced_candidate`, `same_bearer_two_placements`, `atomic_placement_unique`; `VaryingPlacement.lean` proves `placement_open_in_interval` (placement varies among admissible situations of `Cascade.Reference.Varying`); `Coref.lean` proves `coref_transfers_placement`. The trial's conclusions are recorded in research notes `2026-12-04-corrections-to-the-bearer-blob-ruling-record-s-scope` (origin: this trial) and, after the Owner's review, `2026-12-04-correction-to-the-bearer-blob-correction-several-condition`, which withdraws the separating step built on `atomic_placement_unique`. Neither record cites these files. Not restricted.

Disposition: retire (completed trial; conclusions recorded in the two notes above).

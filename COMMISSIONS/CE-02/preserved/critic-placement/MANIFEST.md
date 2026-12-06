# critic-placement: files changed since creation (CE-02 Part B, migration-assistant-1)

Source workspace `critic-placement` (branch `lab/critic-placement`, never pushed), build `1.0.0+lean4.35.0-9c03b66968fedf4a`, created 2026-12-03T22:39:20Z by oauth:Claude, no commission, pinned "ordinary (at creation)". Purpose: "Critic test: potential/effective placement vs placement=>existence on 1.0.0 reference semantics". Listing 2026-12-06: `find W -type f -newermt <checkout mtime + 20 s> -not -path '*/.lake/*'` with sha256, looked up against every blob on every branch of this repository.

| Workspace path | sha256 | Status |
|---|---|---|
| Critic/Placement.lean | 0f738b4611da25bc7a3b63f2233ffd7f316604b95d53f8c15667c6359e92c081 (7673 bytes) | preserved here, byte-identical |

Examination (migration assistant, not the archivist): "Critic 2" in `.claude/specialists/TRIALS_2026-12-03.md` (main), verdict NARROWED. Against `Cascade.Reference.Varying` (1.0.0) it proves `possEff_iff` (potential and effective placement give the same possible answers for every polar reference question, input and supplier family), `possPE_iff_of_closed` (placement ⇒ existence changes no answer when the family is closed under dropping placements of non-existent bearers), the witnesses `pot_no`, `pe_not_no`, `pe_no_with_none`, `pe_none_I1` (a constraint, not only the question, can read `exists_`) and `I2_iff` ("only if" is not necessary). Not restricted.

Disposition: retire (completed specialist trial; result recorded in TRIALS_2026-12-03.md).

# formal-placed-exists: files changed since creation (CE-02 Part B, migration-assistant-1)

Source workspace `formal-placed-exists` (branch `lab/formal-placed-exists`, never pushed), build `1.0.0+lean4.35.0-9c03b66968fedf4a`, created 2026-12-03T22:38:23Z by oauth:Claude, no commission, pinned "ordinary (at creation)", empty purpose. Listing 2026-12-06: `find W -type f -newermt <checkout mtime + 5 s> -not -path '*/.lake/*'` with sha256, looked up against every blob on every branch of this repository.

| Workspace path | sha256 | Status |
|---|---|---|
| Research/PlacedExists.lean | 5cfd125cd272563a221a3f1066ca9db3b1c81045795860ced10795b4b6cc292f (13662 bytes) | preserved here, byte-identical |

Examination (migration assistant, not the archivist): "Formalizer 1" in `.claude/specialists/TRIALS_2026-12-03.md` (main). Against `Cascade.Reference.VaryingEvaluator` (1.0.0) it introduces `Placed` (member or constituent of some whole; the release has no "placed" predicate) and the added rule "placed ⇒ exists", and proves `rule_changes_Fsome` (underdetermined becomes determined yes), `rule_conservative` / `semanticAnswerRule_eq` (no answer changes when the family is closed under unplacing b), `rule_Fopen`, and `naive_converse_false`. It also contains three `#eval runFamily …` lines, computations with the release's evaluator whose outputs are not stated in Lean. Not restricted.

Disposition: retire (completed specialist trial; result recorded in TRIALS_2026-12-03.md).

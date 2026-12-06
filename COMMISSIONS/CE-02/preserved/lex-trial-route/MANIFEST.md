# lex-trial-route: files changed since creation (CE-02 Part B, migration-assistant-1)

Source workspace `lex-trial-route` (branch `lab/lex-trial-route`, never pushed), build `1.0.0+lean4.35.0-9c03b66968fedf4a`, created 2026-12-04T19:27:19Z by oauth:Claude, no commission, pinned "ordinary". Purpose: "Lexicographer trial: separating inferences for senses of \"route agreement\" (informal, no commission)". Listing 2026-12-06: `find W -type f -newermt <checkout mtime + 5 s> -not -path '*/.lake/*'` with sha256, looked up against every blob on every branch of this repository.

| Workspace path | sha256 | Status |
|---|---|---|
| LexTrial/RouteAgreement.lean | 3672513db20bb028a5ece6c32640c6515136f4d503e7d5e27ace671a21373765 (5891 bytes) | preserved here, byte-identical |

Examination (migration assistant, not the archivist): separating inferences for three senses of "route agreement" in Cascade 1.0.0: sense A `Cascade.Answer.Route.agree` (`senseA_not_crossRoute`, `senseA_crossRoute_of_functional`, `senseA_not_answers`), sense B agreement on `Form.Pres.routeObs` (`senseB_trans`, `senseB_substitute`, `senseB_not_identity`), the correspondence `routeAgreeRoute` / `routeAgreeRoute_true`, and sense C `Cascade.Assembly.route_agree` (`senseC_total`). One conclusion is recorded as finding `2026-12-04-route-agreement-is-not-generated-by-renaming-and-isolated` (Claude, lexicographer trial, confirmed by Will), which cites the release declaration `Form.Pres.TwoLoops.route_agree_not_generated` rather than this file. The sense-A/B/C separations themselves were not found in a record. Not restricted.

Disposition: retire (completed informal trial; its headline result is recorded; the file is preserved here).

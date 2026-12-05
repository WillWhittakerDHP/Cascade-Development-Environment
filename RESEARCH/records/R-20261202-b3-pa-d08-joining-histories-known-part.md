+++
id = "R-20261202-b3-pa-d08-joining-histories-known-part"
kind = "obligation"
status = "open"
targets = ["Book III"]
sources = ["Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-D08", "B3-A10 Phase A return, branch research/b3-a10-histories-work from base a55503a78af2507dab09d974972ab513afb0ce70, COMMISSIONS/B3-A10/histories (provisional, on N-r2; pinned in the return PR)"]
aliases = ["BookIII:PA-D08"]
requires = ["R-20261202-b3-pa-c09-scope-audit-inherited-assumptions"]
+++
# Joining histories known in part: keys, hidden witnesses, transport (Book III PA-D08)

**Original row:** Book III register `PA-D08` · Joining histories known in part: keys, hidden witnesses, transport. **Standing in the source:** partial. **Depends on:** PA-C09.

**Question.** When only a key of the present at a cut is kept, or only part of a history is exposed, when may a recorded continuation be joined to a reached prefix, and when is a question determined on the exposed part?

**Remaining obligation.** (a) Whether transport implies segment fitting (expected false). (b) A local criterion when the key is not kept along segments. (c) A criterion relative to reachable presents that is also necessary. (d) The bridge from the native models to the historical word and history types, so that the field statements are about the source's own histories. (e) A port of the continuation-sufficiency equivalence; the coarsest exact key for a chosen question (an inherited unit read only at the head of its account).

**Discriminator.** Three formed presents A, B, C with A and B sharing a key, and one operation taking A to A, B to C, C to C with C under a different key. Every log from A is a log from B, and the ending keys differ after one step: any criterion that keeps only logs accepts this join and must be rejected.

**Source IDs (as given).** Book III open mathematics: O5, O13; 34-parent reconciliation: D06b, D16, G14c, G15b, G15c, G16a, C07, C09, M05, A-time; Child residual: 6.5-reuse, G15b-6 thermal junction, M05-10; Book III research summary: R6

Evidence: the source's 'Evidence and scope' list for this row (Lean anchors, generality labels, reported results) is not copied; read it in the original identified above. Not a new result.

## B3-A10 return, December 2, 2026 (provisional, on N-r2)

Untimed: runs cut and glue without premises (`run_append_iff`); joining at a retained key is exact under key simulation (`join_at_key`), which is N-r2's middle exchange by direct reuse of `Relational.me_of_rightSat` (`middleExchange_of_keySim`); the key system over-promises without it (`Three.quot_overpromises`) ([Ladder.lean](../../COMMISSIONS/B3-A10/histories/Ladder.lean)). Joint histories: exact iff shared occurrences agree in order (`joinable_iff`, [Joint.lean](../../COMMISSIONS/B3-A10/histories/Joint.lean)). Timed versions remain historical.

**After the independent critique.** Scoped key simulation (`KeySimOn`, `transportOn_of_keySimOn`) restores the historical restriction to reachable presents. Joinability verdicts are for word histories; a supplied independence relation (partial-order histories) can identify words the word carrier separates. See the [return account](../../COMMISSIONS/B3-A10/histories/README.md) and its [critique](../../COMMISSIONS/B3-A10/histories/CRITIC.md). Nothing is adopted; the parent question stays open at its full breadth.

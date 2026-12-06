# a11-recovery-b3: files changed since creation (CE-02 Part B, migration-assistant-1)

Source workspace `a11-recovery-b3` (branch `lab/a11-recovery-b3`, never pushed), build `1.0.0+lean4.35.0-9c03b66968fedf4a`, created 2026-12-05T02:01:54Z by oauth:ChatGPT, no commission, pinned explicit. Purpose: "Verify returned B3-A11 declarations and retrospective consequences against its historical N-r2 build." Listing 2026-12-06: `find W -type f -newermt <checkout mtime + 20 s> -not -path '*/.lake/*'` with sha256, looked up against every blob on every branch of this repository.

| Workspace path | sha256 | Status |
|---|---|---|
| COMMISSIONS/B3-A11/recovery/Recovery.lean | 26cc01bb2be276938982dd956c6bffda79c032b7855c706db7b76aeb8def60fb (3715 bytes) | preserved here, byte-identical. Not the published version: research/recovery-b3-a11-complements@b79f565da309 holds a 3732-byte file at the same path whose `background_exact_iff` takes `(separate : B3A11.Interfaces.Disjoint In Face)` where this draft has the unqualified `Disjoint In Face`; this is the change the later workspace `a11-recovery-final-proof` names ("The changed source qualifies A11's interface disjointness predicate"). |

Examination (migration assistant, not the archivist): the draft states `background_exact_iff` (contextual equivalence above a fixed background iff equality of weighted port walks, including the empty walk), `future_absorption_iff` (an added operation language costs no distinctions iff its generators respect the retained future equivalence) and `trap_horizon_iff` (finite-horizon partition for unit evaporation: one cell per observable dry time plus one tail). With the unqualified `Disjoint` the draft may elaborate against Mathlib's lattice `Disjoint`, which would give `background_exact_iff` a different hypothesis; whether it compiled on 1.0.0+lean4.35.0 was not re-checked here. Not restricted.

Disposition: leave as historical (explicit pin; purpose names verification against the historical N-r2 build).

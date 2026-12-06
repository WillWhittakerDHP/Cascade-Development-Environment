# a10-resume: files changed since creation (CE-02 Part B, migration-assistant-1)

Source workspace `a10-resume` (branch `lab/a10-resume`, never pushed), build `1.0.0+lean4.35.0-9c03b66968fedf4a`, created 2026-12-05T01:37:19Z by oauth:ChatGPT, no commission, pinned explicit. Purpose: "Source-bound B3-A10 retrospective declaration checks at the original verified N-r2 build". Listing 2026-12-06: `find W -type f -newermt <checkout mtime + 20 s> -not -path '*/.lake/*'` with sha256, looked up against every blob on every branch of this repository.

| Workspace path | sha256 | Status |
|---|---|---|
| COMMISSIONS/B3-A10/histories/RecoveryComplements.lean | cfdbc1ec8bb4ff50abe743ac2a6d54d3da8893bdfa2641efc8958d2d26b2ceea (3549 bytes) | preserved here, byte-identical. Not the published version: research/recovery-b3-a10-complements@73001496d8ba holds a later 4450-byte file at the same path (blob a09d5b35) that adds `derivation_preserves_families_iff`. |
| RESEARCH/RetrospectiveA10/finite_word_check.py | 7aafd5725ccf72f94409521a4119936a55768f55d864d6d88b827aa61d488907 | preserved here, byte-identical |

Examination (migration assistant, not the archivist): the Lean file states four retrospective consequences in the B3-A10 experimental vocabulary (imports `Records`, `Clocks`, `Ladder`): `sat_append_iff_agree` (scoped clause lists glue iff witnesses agree on the overlap), `clock_decoder_iff_relative` (a global decoder exists iff the query is invariant under relative regradings `k⁻¹ ∘ g`), `local_clock_answers`, and `scoped_transport_iff` (closed-scope one-step key simulation iff word transport). `finite_word_check.py` is computational mathematics worth recording: an exhaustive check, for the three two-letter alphabets ab, bc, ca and local words of length ≤ 2, that a canonical count-plus-acyclicity test agrees with brute-force projection of global words of length ≤ 3 (the local words join exactly when the test says "join"). Not restricted.

Disposition: leave as historical (explicit pin; purpose names source-bound checks at the original verified N-r2 build).

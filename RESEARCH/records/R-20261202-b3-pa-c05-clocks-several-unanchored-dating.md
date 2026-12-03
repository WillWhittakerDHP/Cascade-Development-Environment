+++
id = "R-20261202-b3-pa-c05-clocks-several-unanchored-dating"
kind = "obligation"
status = "open"
targets = ["Book III"]
sources = ["Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-C05", "B3-A10 Phase A return, branch research/b3-a10-histories-work from base a55503a78af2507dab09d974972ab513afb0ce70, COMMISSIONS/B3-A10/histories (provisional, on N-r2; pinned in the return PR)"]
aliases = ["BookIII:PA-C05"]
requires = ["R-20261202-b3-pa-c09-scope-audit-inherited-assumptions"]
+++
# Clocks: one, several, unanchored; dating relative to occurrences (Book III PA-C05)

**Original row:** Book III register `PA-C05` · Clocks: one, several, unanchored; dating relative to occurrences. **Standing in the source:** open. **Depends on:** PA-C09.

**Question.** Which results need all times to lie on one known clock, what replaces that when a record dates things relative to other occurrences or to an undated 'now', and what must be supplied before two systems or two sources share a time?

**Remaining obligation.** (a) A shift-invariance theorem: for reports all of whose windows are relative, every question invariant under a common shift has the same field whatever origin is chosen. (b) Two clocks with an unknown offset or drift as supply: which questions survive. (c) Time alignment between interacting systems (needed by PA-B03) and between sources (needed by PA-E05). (d) Which existing results use the real line essentially and which need only a linear order.

**Discriminator.** A record consisting only of relative clauses, and two questions: an elapsed time and a calendar date. The first must have the same field under every choice of origin; the second must be reported as lacking supply, not as underdetermined over all dates.

**Source IDs (as given).** Book III open mathematics: O9b-clock; Book III research summary: ADV1

Evidence: the source's 'Evidence and scope' list for this row (Lean anchors, generality labels, reported results) is not copied; read it in the original identified above. Not a new result.

## B3-A10 return, December 2, 2026 (provisional, on N-r2)

Invariance principle: a clock known up to admissible re-gradings settles exactly the invariant claims (`settled_iff_invariant`, [Clocks.lean](../../COMMISSIONS/B3-A10/histories/Clocks.lean)). Relative dating (unknown origin) settles delays and no dates; an unknown rate settles ratios and no delays; order-only clocks settle before/after only. Two clocks agreeing within ε settle cross-clock order exactly outside the band (`cross_clock_before_field`). Open: partially known clocks, same-stamp order, clocks known on part of a history. See the [return account](../../COMMISSIONS/B3-A10/histories/README.md) and its [critique](../../COMMISSIONS/B3-A10/histories/CRITIC.md). Nothing is adopted; the parent question stays open at its full breadth.

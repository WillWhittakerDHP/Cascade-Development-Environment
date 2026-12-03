+++
id = "R-20261202-b3-pa-c05-clocks-several-unanchored-dating"
kind = "obligation"
status = "open"
targets = ["Book III"]
sources = ["Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-C05", "B3-A10 managing review, 2026-12-02, COMMISSIONS/B3-A10/REVIEW.md; PR #36 head 166b6d6fe010d55a2608a99d45c5cd3b2bdd877b on exact N-r2; reviewed provisional research, not adoption"]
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

## Reviewed A10 evidence and live questions

[A10's review](../../COMMISSIONS/B3-A10/REVIEW.md) retains settled_iff_invariant: on unconstrained true-time assignments with one common regrading from a class containing identity, global recovery from every reading is equivalent to invariance. The examples distinguish translation, positive affine and order-only transformations. Affine rate is constant; this is not arbitrary time-varying drift. A physical ratio reading also needs a nonzero interval/presupposition beyond total Lean division.

The cross-clock model has an exact first clock and second-time offset bounded by ε. For strict precedence and reading difference d, its field is true only for d > ε, false only for d ≤ −ε, and both for −ε < d ≤ ε. Preserve the asymmetric boundary. Particular records, law-restricted histories, independently varying clocks and partial calibration need their own families.

The original calendar discriminator remains substantive: an absent calendar interpretation differs from a supplied date question with an unknown calibration. A10 models the latter. Connect [PA-A03](R-20261202-b3-pa-a03-unsupplied-meaning-inapplicability-emptiness.md) rather than treating missing meaning as automatically uncertainty over all dates.

The return's Lamport comparison is corrected in the review: scalar logical clocks preserve happened-before in one direction; the converse is false. The common regrading theorem is not a distributed logical-clock construction. Same-stamp order, common-time supply and partial-order histories remain open.

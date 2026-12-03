+++
id = "R-20261202-b3-pa-c05-clocks-several-unanchored-dating"
kind = "obligation"
status = "open"
targets = ["Book III"]
sources = ["Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-C05", "B3-A10 return 166b6d6fe010d55a2608a99d45c5cd3b2bdd877b (provisional, N-r2); COMMISSIONS/B3-A10/REVIEW.md"]
aliases = ["BookIII:PA-C05"]
requires = ["R-20261202-b3-pa-c09-scope-audit-inherited-assumptions"]
+++
# Clocks, relative dates and common-time supply (Book III PA-C05)

Which results require one known clock, and what remains when dates are relative to occurrences or to an undated “now”? Two systems or sources need supplied alignment before a shared time has meaning. An unknown calibration of an interpreted calendar question differs from having no calendar interpretation at all.

The original discriminator uses only relative clauses: elapsed time should be invariant under a common shift, while an absolute calendar question lacks a supplied origin. The latter should not silently become uncertainty over every calendar date.

## Regrading and cross-clock comparison

A10's `settled_iff_invariant` characterizes global recoverability from every reading using unconstrained true-time assignments and one common regrading from a class containing identity. Its examples distinguish translation, constant positive affine rate and order-only transformations. Affine rate is not arbitrary time-varying drift; an interpreted ratio also needs a nonzero interval beyond total Lean division. [Clock results and scope](../../COMMISSIONS/B3-A10/REVIEW.md)

With an exact first clock and a second-time offset bounded by `ε`, strict precedence at reading difference `d` has field true only for `d > ε`, false only for `d ≤ −ε`, and both for `−ε < d ≤ ε`. The asymmetric boundary is part of the result. Particular records, law-restricted histories, independently varying clocks and partial calibration need their own admitted families.

## Remaining clock questions

The common-regrading result does not yet supply the full relative-window theorem on records or the missing-calendar-meaning distinction. Unknown offsets and rates, genuinely varying drift, source-to-source alignment and common time for interacting systems remain substantive comparisons. Which historical results need the real line, and which only a linear order, is also unresolved.

Scalar Lamport clocks preserve happened-before in one direction; their converse is false. The common-regrading theorem is not a distributed logical-clock construction. Partial-order histories, same-stamp order and occurrence-relative dates remain live. [Joint histories](R-20261202-b3-pa-b03-interacting-systems-common-history.md) · [Missing meaning](R-20261202-b3-pa-a03-unsupplied-meaning-inapplicability-emptiness.md) · [Observation-time correction](R-20261202-b3-pa-e05-correction-channel-observation-time.md)

Historical references: Book III open mathematics: O9b-clock; Book III research summary: ADV1

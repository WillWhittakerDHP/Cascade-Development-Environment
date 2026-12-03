+++
id = "R-20261202-b3-pa-c02-criterion-applied-value-equality"
kind = "obligation"
status = "open"
targets = ["Book III"]
sources = ["Book III preparation OPPORTUNITIES_AND_OBLIGATIONS.md, SHA-256 7cfe5b1c…100a, PA-C02; COMMISSIONS/B3-A01/preparation/Questions.md#pa-c02", "B3-A09 return 8546faa9be8b9f79b3d6de5fb8cf73017e8df4bd, COMMISSIONS/B3-A09/inquiry; COMMISSIONS/B3-A09/REVIEW.md", "Will, RESEARCH/BOOK_III_OWNER_PROPOSALS.md#questions-recovered-from-the-interrupted-a12-discussion; whole-relative Boolean criteria", "B3-A12 attachment return, COMMISSIONS/B3-A12/attachment/Modes.lean (provisional, N-r2)"]
aliases = ["BookIII:PA-C02"]
requires = ["R-20261202-b3-pa-c01-value-types-coordinates-that", "R-20261202-b3-pa-d01-answer-partition-observation-partition"]
+++
# Criteria on values: equality, thresholds, bands and comparison across dates

How is a criterion separated from its value and from the evidence that settles it? An interval of possible values lying inside a tolerance band can determine “within specification” while leaving the value open. Moving an endpoint across the band boundary reopens that verdict. Equality with a nominal value can have a different status on the same evidence. The [preparation question](../../COMMISSIONS/B3-A01/preparation/Questions.md#pa-c02) asks for these relations across heterogeneous organizations and time.

## Quantitative evidence for a criterion

With a supplied linear recovery map `R`, gain bound `kappa` and reading error `epsilon`, [A09's `guarded_decision`](../../COMMISSIONS/B3-A09/REVIEW.md) establishes an upper-threshold answer when
`R(w) + kappa epsilon ≤ c`.
Every condition compatible with the reading bound then has target at most `c`. Determination additionally needs a compatible condition or another nonemptiness witness. The model, error bound, units and threshold interpretation remain supply.

The target-error radius `kappa epsilon` around a recovered estimate differs from the bound `2 kappa epsilon` on the diameter of values from two conditions compatible with one reading. A small reading error can still permit a large target error when the recovery gain is large. These results construct useful bounds; they do not make the criterion's meaning or the error policy consequences of an estimator.

N-r2 Approximation already distinguishes outer agreement from determination with nonempty possibilities. Exact answers to a Boolean criterion form a partition; numerical closeness generally does not. [Answer and observation partitions](R-20261202-b3-pa-d01-answer-partition-observation-partition.md) keeps that distinction.

## Whole-relative Boolean questions

Will's [proposal](../BOOK_III_OWNER_PROPOSALS.md#questions-recovered-from-the-interrupted-a12-discussion) asks whether heterogeneous part values can be compared through Boolean questions meaning “in the condition intended for this state of the whole.” What does such a criterion preserve? Does a whole question factor through the joint local readings, and how do context and shared witnesses affect the answer? Which later operations still need the richer values?

[B3-A12's `Modes`](../../COMMISSIONS/B3-A12/attachment/Modes.lean) formalises the proposal as per-part Boolean readings indexed by a whole mode: a condition is accepted exactly when, for some mode, every part reads as intended. Such a representation always exists (`represents_points`), so heterogeneous vocabularies are absorbed. It is exactly a cover of the criterion by boxes, one per mode (`represents_iff_boxes`). One mode suffices exactly for a box (`represents_unit_iff`), which is exactly a criterion determined by attachment to the separate parts (`box_iff_closed`). "Both parts in the same setting" over `X` needs at least `|X|` modes (`matched_modes_injective`). The reduction therefore relocates whole-level content into the mode, a coordinate attributed to the whole organization whose least size is the box-cover number (rectangle-cover number of communication complexity in the two-part case).

This connects [whole conditions](R-20261202-state-through-interfaces.md) to [intended and observed attribution](R-20261202-intended-observed-attribution.md) and [organization gluing](R-20261203-organization-gluing.md). It concerns supplied meanings and static criteria. Context, timing, later operations and stability of the mode count under presentation change remain open.

## Comparability and remaining temporal questions

The general criterion/value partition relation and band-sufficiency consequence remain to be developed on the organization-indexed family. Comparing values across dates needs common subject, common scale or version and comparable regimes; each is supply, with failures possible when it is absent.

The preparation also asks which profile families admit a finite threshold set determining every level-duration, and what field-record premise weaker than monotonicity could justify sampling at another process's events. Positive duration above a threshold inferred from a cut value, injectivity of a cut record and an assumed clamp model are three inherited case premises not derived in Lean. The upper-threshold theorem does not discharge these band, sampling or cross-date questions. The quantitative research is provisional evidence within this broader inquiry.

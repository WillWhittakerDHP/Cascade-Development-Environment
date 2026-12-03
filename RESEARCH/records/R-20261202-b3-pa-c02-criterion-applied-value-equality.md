+++
id = "R-20261202-b3-pa-c02-criterion-applied-value-equality"
kind = "obligation"
status = "open"
targets = ["Book III"]
sources = ["Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-C02", "B3-A09 managing review, 2026-12-02 America/New_York, COMMISSIONS/B3-A09/REVIEW.md, PR #37 head 8546faa9be8b9f79b3d6de5fb8cf73017e8df4bd on exact N-r2; provisional research, not adoption", "Will, recovered December 3, 2026 questions; RESEARCH/BOOK_III_OWNER_PROPOSALS.md#questions-recovered-from-the-interrupted-a12-discussion; open proposals, interrupted commission not issued"]
aliases = ["BookIII:PA-C02"]
requires = ["R-20261202-b3-pa-c01-value-types-coordinates-that", "R-20261202-b3-pa-d01-answer-partition-observation-partition"]
+++
# A criterion applied to a value: equality, order, threshold, band, comparison across dates (Book III PA-C02)

**Original row:** Book III register `PA-C02` · A criterion applied to a value: equality, order, threshold, band, comparison across dates. **Standing in the source:** partial. **Depends on:** PA-C01, PA-D01.

**Question.** How is a criterion separated from the value it is applied to and from the evidence that settles it, so that evidence can settle the criterion while leaving the value open, and what makes values at two dates comparable?

**Remaining obligation.** (a) The general statement, in the sum-over-organizations family, that the answer partition of a criterion coarsens that of its value, with the evidence-sufficiency consequence stated for band membership. (b) Comparison across dates as a criterion on a pair of values: the premises are a common subject (PA-A04), a common scale or version (PA-C01) and comparable regimes (PA-C04); state each as supply and exhibit what fails without it. (c) For which families of profiles a finite set of thresholds determines every level-duration. (d) A premise weaker than monotonicity that a field record could supply for samples taken at another process's events. (e) The three case facts an inherited test assumed and no Lean derives (positive duration above a threshold from a cut value; injectivity of the cut record; a clamp model).

**Discriminator.** Evidence that confines a value to an interval lying wholly inside the band: the verdict 'within specification' is determined and the value is open. Move one end of the interval across the band edge: the verdict opens. The same evidence, two criteria (band, equality with a nominal value), two different statuses.

**Source IDs (as given).** Whole-condition questions: F4; Book III open mathematics: O4, O11; Book III crosswalk: G21a; 34-parent reconciliation: M02d; Child residual: M02d-08, G58

Evidence: the source's 'Evidence and scope' list for this row (Lean anchors, generality labels, reported results) is not copied; read it in the original identified above. Not a new result.

## Reviewed A09 evidence and live questions

[A09's review](../../COMMISSIONS/B3-A09/REVIEW.md) adds a quantitative route from an observation to a criterion. With a supplied linear recovery map R, gain bound kappa and reading error epsilon, guarded_decision proves an upper-threshold verdict when R(w) + kappa epsilon ≤ c. Every condition compatible with that reading bound then has target value at most c. The model, error bound, units and threshold interpretation are supply; an actual compatible condition or another nonemptiness witness is still needed to call the answer determined. A small output error and an exact recovery map need not give a useful target bound when the gain is large.

The return separately bounds the diameter of target values of two conditions compatible with one reading by 2 kappa epsilon. This differs from the kappa epsilon error around a recovered estimate. The theorem proves a threshold statement; the original band, cross-date and sum-over-organizations obligations remain available. A criterion can settle over an interval of possible values without identifying a value, while moving the same interval across a boundary can reopen it.

N-r2 Approximation already distinguishes outer agreement from determination with nonempty possibilities. The quantitative contribution supplies ways to construct and use such bounds. Preserve the connection to [PA-D01](R-20261202-b3-pa-d01-answer-partition-observation-partition.md): exact equality of criterion answers forms a partition, whereas numerical closeness generally does not. Develop quantitative foundations without treating the threshold's meaning or an error policy as a theorem of the estimator.

## Whole-relative criteria

Will's [recovered December 3 proposal](../BOOK_III_OWNER_PROPOSALS.md#questions-recovered-from-the-interrupted-a12-discussion) asks whether heterogeneous part values can be compared through Boolean questions meaning “in the condition intended for this state of the whole.” The open issue is what such a supplied criterion preserves: whether a whole question factors through the joint local readings, how context and shared witnesses affect that relationship, and which later operations still need the richer values. This connects [whole conditions](R-20261202-state-through-interfaces.md) with [intended and observed attribution](R-20261202-intended-observed-attribution.md). It is a question about useful views and meaning, not an established reduction of physical state to Booleans.

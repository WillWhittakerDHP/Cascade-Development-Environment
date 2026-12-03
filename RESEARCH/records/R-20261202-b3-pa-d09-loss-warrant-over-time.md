+++
id = "R-20261202-b3-pa-d09-loss-warrant-over-time"
kind = "obligation"
status = "open"
targets = ["Book III"]
sources = ["Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-D09", "B3-A09 managing review, 2026-12-02 America/New_York, COMMISSIONS/B3-A09/REVIEW.md, PR #37 head 8546faa9be8b9f79b3d6de5fb8cf73017e8df4bd on exact N-r2; provisional research, not adoption"]
aliases = ["BookIII:PA-D09"]
requires = ["R-20261202-b3-pa-c08-law-evidence-silence-which", "R-20261202-b3-pa-d02-which-observations-suffice-separating"]
+++
# Loss of warrant over time: staleness and re-observation (Book III PA-D09)

**Original row:** Book III register `PA-D09` · Loss of warrant over time: staleness and re-observation. **Standing in the source:** open. **Depends on:** PA-C08, PA-D02.

**Question.** What can a dated record still settle after intervening opportunities for change that were not observed, and when do the laws and the record together justify observing again?

**Remaining obligation.** (a) The possibilistic half: the field of the present condition given a dated record and a set of lawful unobserved transitions; when it widens, holds or narrows. (b) The proposed entropy measure needs a probability model, whose probabilities require independent supply. (c) Comparison of candidate observations by what they separate among the histories the old record leaves together (this is PA-D02 applied at a later date).

**Discriminator (corrected in the A09 managing review).** A record 'intact at t0' and two unobserved events, each of which may or may not cause an irreversible breach. The field of 'intact now' can remain {yes, no} after both the first and second event. Under one fixed supplied probability measure on histories, cumulative breach events B1 ⊆ B2 make the chance of breach nondecreasing; it rises strictly only if the second opportunity adds positive breach probability. Perfectly correlated opportunities or zero incremental risk give no strict increase. The original preparation row asserted strict increase under every probability model; this correction preserves its source provenance and the intended distinction between unchanged possibilities and changed weights without retaining that overstatement.

**Source IDs (as given).** Gen 9 queue: 25

Evidence: the source's 'Evidence and scope' list for this row (Lean anchors, generality labels, reported results) is not copied; read it in the original identified above. Not a new result.

## Reviewed A09 evidence and live questions

[A09's review](../../COMMISSIONS/B3-A09/REVIEW.md) separates observer convergence from a warranted finite-time answer. Its unobserved decay example has x_n = 2^(-n) x_0 and an identically zero reading: every fixed trajectory approaches zero, but the record never resolves the current state. The managing analysis sharpens the family question: with unrestricted real x_0, the current family remains the whole real line at each finite n. With a supplied initial bound |x_0| ≤ R, the current family instead lies in [-2^(-n)R, 2^(-n)R], eventually settling an appropriate tolerance criterion. Pointwise convergence supplies no uniform finite-time bound over an unbounded initial family.

The returned contraction theorem proves a power bound; convergence additionally needs a contraction factor below one. Neither a shrinking estimate error along one trajectory nor a fixed point estimate is itself evidence that all admitted cases agree. N-r2's existing family-relative resolution and nonemptiness requirements remain relevant. The cost, probability and set-filter constructions also show how unchanged support can conceal changed quantitative information, once the respective uncertainty model is supplied.

The correction to the original discriminator above is managing mathematical analysis, not an added Lean result. Under a fixed probability measure on histories, B1 ⊆ B2 gives P(B2) - P(B1) = P(B2 ∖ B1); independence is unnecessary. Strict growth requires positive probability of the first breach occurring at the second opportunity. Posterior probabilities after different later evidence need not be monotone, even when the underlying cumulative breach events are nested. Keep prediction under a fixed model distinct from updating its warrants or interpretation.

+++
id = "R-20261202-b3-pa-d02-which-observations-suffice-separating"
kind = "obligation"
status = "open"
targets = ["Book III"]
sources = ["Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-D02"]
aliases = ["BookIII:PA-D02"]
requires = ["R-20261202-b3-pa-d01-answer-partition-observation-partition"]
+++
# Which observations suffice: separating sets, indispensability and the next observation (Book III PA-D02)

**Original row:** Book III register `PA-D02` · Which observations suffice: separating sets, indispensability and the next observation. **Standing in the source:** open. **Depends on:** PA-D01.

**Question.** Given a catalogue of feasible observations, which sets separate every pair of live cases with different answers, is any single observation indispensable or do several different sets suffice, and how is the next observation chosen from the alternatives still live?

**Remaining obligation.** (a) For a finite catalogue, the family of sufficient sets as the transversals of the pairs of live cases with different answers; indispensable observations are those in every minimal sufficient set. State and prove for the sum-over-organizations family. (b) Availability: a class of obtainable observations, and an instance where no member of its closure fills a residual distinction. (c) An objective for 'informative progress' beyond the polar verdict (referent field, organization field), or a partial order of improvements. (d) Acts that remove an observable: when a precedence among observations is forced. (e) An indication on a display is an observation of the display; relating it to an internal coordinate is supply.

**Discriminator.** Three live cases with answers yes, no, yes and two observations: one splits {1},{2,3}, the other {1,2},{3}. Neither alone suffices and both together do; add a third that splits {2},{1,3} and it alone suffices, so neither of the first two is indispensable.

**Source IDs (as given).** Whole-condition questions: Q2, B3; Foundation Register §8: OPP-04; Bearer–blob study: C; Foundation Register §4: SI-7, SI-13, OM.3; Later Book Obligations: OM-03; Formal obligations: OM.3; Gen 9 coverage row (repealed): B2-R24; Child residual: N-rest.COV-B2-R24, FUT-91, FUT-43

Evidence: the source's 'Evidence and scope' list for this row (Lean anchors, generality labels, reported results) is not copied; read it in the original identified above. Not a new result.

## B3-A09 return, December 2, 2026 (research, not adoption)

[B3-A09](../../COMMISSIONS/B3-A09/inquiry/README.md) extends the separating-observation question to *experiments*. With repeatable experiments the joint record is the ceiling and adaptive choice only economizes (`Experiments.adaptive_le_joint_of_repeatable`); one experiment can be strictly weaker than two together (`single_strictly_weaker`, the record's discriminator in experimental form). When experiments change the unit, an adaptive plan can settle what no fixed sequence can (`destructive_adaptive_resolves`, `destructive_no_fixed_plan`), so "which observation next" can matter for what is learnable, not only for cost. Linear certificates (`LinearRecovery.recovery_dichotomy`) give an exact output for "this observation suffices / this direction remains". The record remains open.

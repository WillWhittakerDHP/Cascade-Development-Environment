+++
id = "R-20261201-correlated-route-summaries"
kind = "opportunity"
status = "open"
targets = ["Book I", "Book II"]
sources = ["Gen 9 recovery cea985d0b9ab17075c0abd266d73eba9daf8d266, RESEARCH/gen9-recovery/records/B/G9R-B-08-summaries-interface-and-correlated-families.md", "Gen 9 folder (read-only source on the Owner's Mac), sources/planning/Post_ASI_Pre_Gen9_Plan.md, discussion record, section 'Reusing proofs without enumerating a house'", "Gen 9 coverage follow-up, PR #7, 1c8cc4acdbfe6d76b01153f3d2d5f59a92554c7d, RESEARCH/records/R-20261201-correlated-route-summaries.md (historical and source-qualified recovery evidence; provisional research results are not adopted)", "B3-A05 Phase A return on research/b3-a05-exterior-evidence (from handoff c614d4d), COMMISSIONS/B3-A05/exterior: Redundant.lean, Drain.lean, CriticProbe.lean, CRITIC.md (provisional, on N-r2; unreviewed, not adopted)"]
related = ["R-20261201-correlated-supply-without-listing", "R-20261201-n-oq-necessary-reuse-conditions", "R-20261202-summaries-under-revision"]
+++
# Smaller exact summaries of correlated outside routes

N supplies the sealed interface result for a fixed outside. For a correlated family without a greatest or least member, retaining all member summaries can be exact while saving no work. Find a smaller sufficient summary or a lower bound; test incompatible paths introduced by pooling.

Will's concern, as the planning discussion records it, is the practical form of this record: a house account "cannot depend on enumerating every possible condition of every member", and "two summaries may each be adequate separately and lose a shared dependency when combined". The same passage tabulates five inspection questions with the lightest account sufficient for each (path, isolation, delivery, continuing supply, warrant) and asks that equipment be added "without discarding the simpler account". See `R-20261202-summaries-under-revision` for what changes when grounds can be withdrawn.

Historical origin as reported in the recovery · G9R-B-08 (Owner).

Recovery evidence: [Gen 9 coverage follow-up at 1c8cc4a](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/1c8cc4acdbfe6d76b01153f3d2d5f59a92554c7d/RESEARCH/records/R-20261201-correlated-route-summaries.md). Added historical findings and Lean checks are source-reported; the research results remain provisional.

**Connection from B3-A05 (provisional; unreviewed).** The [drain-assembly return](../../COMMISSIONS/B3-A05/exterior/README.md) reads "isolation" (one of the five inspection questions above) as a whole condition over enumerated routes, observed through one fixture interface. Whether `field_of_amalg` applies depends on whether a correlated supply (the test's charge of the sewer context) straddles the chosen cut (`Redundant.amalg_actInside`, `no_single_valued_interface_actOutside`). That makes a concrete test case for composing route summaries with observation laws.

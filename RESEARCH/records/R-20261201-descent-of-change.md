+++
id = "R-20261201-descent-of-change"
kind = "opportunity"
status = "open"
targets = ["Book I", "Book III"]
sources = ["Gen 9 recovery cea985d0b9ab17075c0abd266d73eba9daf8d266, RESEARCH/gen9-recovery/records/B/G9R-B-17-change-descends-through-a-readout.md", "Gen 9 archive 1March06_Governor_Assessment_and_1March07_Issuance.zip (sha256 d0e0204f41ebbe4b…), nested Book I return (candidate r6), independent review, stage 1 Q3 and stage 2 item 1", "Gen 9 coverage follow-up branch research/gen9-coverage, RESEARCH/gen9-coverage/lean/Gen9Coverage/ChangeDescent.lean, `resolves_iff_factor_self`, `change_descends_iff`, `descended_unique_on_image`, `no_conflating_pair_iff`", "Gen 9 coverage follow-up, PR #7, 1c8cc4acdbfe6d76b01153f3d2d5f59a92554c7d, RESEARCH/records/R-20261201-descent-of-change.md (historical and source-qualified recovery evidence; provisional research results are not adopted)"]
+++
# Iterating a change through an observation

The recovered one-step descent criterion relates the observed successor to the current reading. Determine when an iterated observed dynamics exists: the descended map is initially defined only on realized readings, so closure under the transition matters for repeated use.

Correction (2026-12-02): the first recovery reported the one-step criterion as never re-reviewed and stated it with an inhabitedness hypothesis. It was re-derived blind and reviewed in the Book I return the first recovery could not read, and the hypothesis is unnecessary: when the question takes values in the record's own type, the unseen record value serves as the fallback. Checked in Lean without the instance. The reviewer's remark that the descended map is unique only on the record values the family shows is also checked, and is exactly why iteration needs the family to be closed under the change — this record's open question, unchanged.

Historical origin as reported in the recovery · G9R-B-17 (reviewer).

Provisional research proof: [ChangeDescent.lean](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/1c8cc4acdbfe6d76b01153f3d2d5f59a92554c7d/RESEARCH/gen9-coverage/lean/Gen9Coverage/ChangeDescent.lean).

Recovery evidence: [Gen 9 coverage follow-up at 1c8cc4a](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/1c8cc4acdbfe6d76b01153f3d2d5f59a92554c7d/RESEARCH/records/R-20261201-descent-of-change.md). Added historical findings and Lean checks are source-reported; the research results remain provisional.

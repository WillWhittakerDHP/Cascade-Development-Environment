+++
id = "R-20261201-merge-bearer-tokens"
kind = "opportunity"
status = "open"
targets = ["Book I"]
sources = ["Gen 9 recovery cea985d0b9ab17075c0abd266d73eba9daf8d266, RESEARCH/gen9-recovery/records/E/G9R-E-16-register-merge-non-injective.md", "B3-A01 degrees-of-freedom return, 81f52f147623b18b10424e075130d5de2b4b7030, COMMISSIONS/B3-A01/degrees/Attribution.lean", "B3-A03 commission, COMMISSIONS/B3-A03/README.md, 2026-12-02", "Gen 9 folder (read-only source on the Owner's Mac), sources/planning/CCR_M-VI_Consumer_Capability_Baseline.md, §11 items E1–E4", "Gen 9 coverage follow-up, PR #7, 1c8cc4acdbfe6d76b01153f3d2d5f59a92554c7d, RESEARCH/records/R-20261201-merge-bearer-tokens.md (historical and source-qualified recovery evidence; provisional research results are not adopted)"]
related = ["R-20261202-b3-pa-a01-subject-claim-candidate-referents", "R-20261202-bearer-degrees-of-freedom"]
+++
# Which questions survive a non-injective identification?

Merge two bearer tokens and compare questions invariant under that identification with questions counting or distinguishing them. State how attribute values and references descend before asserting conservativity.

A consumer test for this record: can the merge be undone without losing either side? The baseline names two errors, false merge and false split, and prefers a link with its own status and author over a merged carrier.

Historical origin as reported in the recovery · G9R-E-16 (Steward).

**Phase A evidence, December 2, 2026 (provisional).** On locked N-r2, `CascadeResearch.Degrees.merge_invariant` ([Attribution.lean](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/81f52f147623b18b10424e075130d5de2b4b7030/COMMISSIONS/B3-A01/degrees/Attribution.lean)) proves the conservativity half: a non-injective identification preserving existence, attribute values and the four structural atoms preserves every formula free of `refIs`, `coref` and laws. Co-reference and distinctness of referents separate (`coref_separates`, `count_separates`). Open: laws whose bodies are in the fragment, and a characterization rather than a sufficient boundary.

**Prospective use in B3-A03.** The [candidate-identification commission](../../COMMISSIONS/B3-A03/README.md) distinguishes merging a representation from accepting sourced evidence that two handles concern one subject. If merge/split supplies a useful construction, test the information retained for a later withdrawal or correction of that evidence. A quotient that preserves a present question fragment need not preserve enough distinctions to undo an identification. This is a revision question left open by the earlier theorem; no failure of every quotient or native encoding is claimed.

Recovery evidence: [Gen 9 coverage follow-up at 1c8cc4a](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/1c8cc4acdbfe6d76b01153f3d2d5f59a92554c7d/RESEARCH/records/R-20261201-merge-bearer-tokens.md). Added historical findings and Lean checks are source-reported; the research results remain provisional.

+++
id = "R-20261201-merge-bearer-tokens"
kind = "opportunity"
status = "open"
targets = ["Book I"]
sources = ["Gen 9 recovery cea985d0b9ab17075c0abd266d73eba9daf8d266, RESEARCH/gen9-recovery/records/E/G9R-E-16-register-merge-non-injective.md", "B3-A01 degrees-of-freedom return, 81f52f147623b18b10424e075130d5de2b4b7030, COMMISSIONS/B3-A01/degrees/Attribution.lean", "B3-A03 commission, COMMISSIONS/B3-A03/README.md, 2026-12-02", "Gen 9 folder (read-only source on the Owner's Mac), sources/planning/CCR_M-VI_Consumer_Capability_Baseline.md, §11 items E1–E4", "Gen 9 coverage follow-up, PR #7, 1c8cc4acdbfe6d76b01153f3d2d5f59a92554c7d, RESEARCH/records/R-20261201-merge-bearer-tokens.md (historical and source-qualified recovery evidence; provisional research results are not adopted)", "B3-A03 Phase A return, PR #20, 3249e6089cd673153286d4f22c29ca9b22ca4c83, COMMISSIONS/B3-A03/identity and RESEARCH/records/R-20261201-merge-bearer-tokens.md (standing at receipt: awaiting mathematical review; not adopted)", "B3-A03 bounded mathematical review, 2026-12-02, COMMISSIONS/B3-A03/REVIEW.md (not mathematical adoption)"]
related = ["R-20261202-b3-pa-a01-subject-claim-candidate-referents", "R-20261202-bearer-degrees-of-freedom"]
+++
# Which questions survive a non-injective identification?

Merge two bearer tokens and compare questions invariant under that identification with questions counting or distinguishing them. State how attribute values and references descend before asserting conservativity.

A consumer test for this record: can the merge be undone without losing either side? The baseline names two errors, false merge and false split, and prefers a link with its own status and author over a merged carrier.

Historical origin as reported in the recovery · G9R-E-16 (Steward).

**Phase A evidence, December 2, 2026 (provisional).** On locked N-r2, `CascadeResearch.Degrees.merge_invariant` ([Attribution.lean](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/81f52f147623b18b10424e075130d5de2b4b7030/COMMISSIONS/B3-A01/degrees/Attribution.lean)) proves the conservativity half: a non-injective identification preserving existence, attribute values and the four structural atoms preserves every formula free of `refIs`, `coref` and laws. Co-reference and distinctness of referents separate (`coref_separates`, `count_separates`). Open: laws whose bodies are in the fragment, and a characterization rather than a sufficient boundary.

**B3-A03 commission scope.** The [candidate-identification commission](../../COMMISSIONS/B3-A03/README.md) distinguishes merging a representation from accepting sourced evidence that two handles concern one subject. If merge/split supplies a useful construction, test the information retained for a later withdrawal or correction of that evidence. A quotient that preserves a present question fragment need not preserve enough distinctions to undo an identification. This is a revision question left open by the earlier theorem; no failure of every quotient or native encoding is claimed.

Recovery evidence: [Gen 9 coverage follow-up at 1c8cc4a](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/1c8cc4acdbfe6d76b01153f3d2d5f59a92554c7d/RESEARCH/records/R-20261201-merge-bearer-tokens.md). Added historical findings and Lean checks are source-reported; the research results remain provisional.

**B3-A03 at receipt — then awaiting mathematical review.** [Return at `3249e60`](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/3249e6089cd673153286d4f22c29ca9b22ca4c83/COMMISSIONS/B3-A03/identity/README.md) · [proposed record update](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/3249e6089cd673153286d4f22c29ca9b22ca4c83/RESEARCH/records/R-20261201-merge-bearer-tokens.md). The return investigates rewriting claims from one handle onto another in an inquiry record, distinct from the earlier bearer-token map. It reports present-field preservation for a stated question fragment, and counterexamples concerning withdrawal and source attribution after that rewrite. Its retained-handle construction is a proposed sufficient account, not an adopted universal storage requirement or a result about every quotient. The original fragment boundary and broader merge/split question remain open.

**Bounded B3-A03 review, December 2, 2026 (not adoption).** The [review](../../COMMISSIONS/B3-A03/REVIEW.md) retains the merge counterexamples and narrows the positive result: `merge_conservative` assumes `Encodes` and a question invariant under the rewrite. A merge can also destroy a consistent handle-level attribution (`merge_breaks_handle_kind`). Enough information must survive for the chosen withdrawal; no theorem requires literal original-handle storage in every adequate account. The broader merge/split contract remains open.

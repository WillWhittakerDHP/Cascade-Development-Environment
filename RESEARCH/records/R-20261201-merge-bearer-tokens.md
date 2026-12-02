+++
id = "R-20261201-merge-bearer-tokens"
kind = "opportunity"
status = "open"
targets = ["Book I"]
sources = ["Gen 9 recovery cea985d0b9ab17075c0abd266d73eba9daf8d266, RESEARCH/gen9-recovery/records/E/G9R-E-16-register-merge-non-injective.md", "B3-A01 degrees-of-freedom return, 81f52f147623b18b10424e075130d5de2b4b7030, COMMISSIONS/B3-A01/degrees/Attribution.lean", "B3-A03 commission, COMMISSIONS/B3-A03/README.md, 2026-12-02"]
related = ["R-20261202-b3-pa-a01-subject-claim-candidate-referents", "R-20261202-bearer-degrees-of-freedom"]
+++
# Which questions survive a non-injective identification?

Merge two bearer tokens and compare questions invariant under that identification with questions counting or distinguishing them. State how attribute values and references descend before asserting conservativity.

Historical origin as reported in the recovery · G9R-E-16 (Steward).

**Phase A evidence, December 2, 2026 (provisional).** On locked N-r2, `CascadeResearch.Degrees.merge_invariant` ([Attribution.lean](../../COMMISSIONS/B3-A01/degrees/Attribution.lean)) proves the conservativity half: a non-injective identification preserving existence, attribute values and the four structural atoms preserves every formula free of `refIs`, `coref` and laws. Co-reference and distinctness of referents separate (`coref_separates`, `count_separates`). Open: laws whose bodies are in the fragment, and a characterization rather than a sufficient boundary.

**Prospective use in B3-A03.** The [candidate-identification commission](../../COMMISSIONS/B3-A03/README.md) distinguishes merging a representation from accepting sourced evidence that two handles concern one subject. If merge/split supplies a useful construction, test the information retained for a later withdrawal or correction of that evidence. A quotient that preserves a present question fragment need not preserve enough distinctions to undo an identification. This is a revision question left open by the earlier theorem; no failure of every quotient or native encoding is claimed.

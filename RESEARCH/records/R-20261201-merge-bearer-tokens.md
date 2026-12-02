+++
id = "R-20261201-merge-bearer-tokens"
kind = "opportunity"
status = "open"
targets = ["Book I"]
sources = ["Gen 9 recovery cea985d0b9ab17075c0abd266d73eba9daf8d266, RESEARCH/gen9-recovery/records/E/G9R-E-16-register-merge-non-injective.md"]
+++
# Which questions survive a non-injective identification?

Merge two bearer tokens and compare questions invariant under that identification with questions counting or distinguishing them. State how attribute values and references descend before asserting conservativity.

Historical origin as reported in the recovery · G9R-E-16 (Steward).

**Phase A evidence, December 2, 2026 (provisional).** On locked N-r2, `CascadeResearch.Degrees.merge_invariant` ([Attribution.lean](../../COMMISSIONS/B3-A01/degrees/Attribution.lean)) proves the conservativity half: a non-injective identification preserving existence, attribute values and the four structural atoms preserves every formula free of `refIs`, `coref` and laws. Co-reference and distinctness of referents separate (`coref_separates`, `count_separates`). Open: laws whose bodies are in the fragment, and a characterization rather than a sufficient boundary.

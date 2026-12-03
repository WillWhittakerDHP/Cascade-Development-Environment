+++
id = "R-20261201-merge-bearer-tokens"
kind = "opportunity"
status = "open"
targets = ["Book I"]
sources = ["Gen 9 recovery cea985d0b9ab17075c0abd266d73eba9daf8d266, RESEARCH/gen9-recovery/records/E/G9R-E-16-register-merge-non-injective.md", "Gen 9 sources/planning/CCR_M-VI_Consumer_Capability_Baseline.md §11 E1–E4; source-qualified recovery at 1c8cc4acdbfe6d76b01153f3d2d5f59a92554c7d", "B3-A01 degrees return 81f52f147623b18b10424e075130d5de2b4b7030, COMMISSIONS/B3-A01/degrees/Attribution.lean", "B3-A03 return 3249e6089cd673153286d4f22c29ca9b22ca4c83, COMMISSIONS/B3-A03/identity (unchanged at d2eb294317b5df85b6358e3370ce1619e3bfd6cb); COMMISSIONS/B3-A03/REVIEW.md"]
related = ["R-20261202-b3-pa-a01-subject-claim-candidate-referents", "R-20261202-bearer-degrees-of-freedom"]
+++
# Which questions survive a non-injective identification?

Merging bearer tokens, accepting evidence of co-reference, and rewriting sourced claims are different operations. Which present questions survive each, and what must be retained to undo a false merge or false split? The Gen 9 consumer baseline favours a revisable identity link carrying its own status and author over irreversible carrier merger; that is a candidate design to assess, not a universal representation theorem.

## Formula preservation under token identification

On N-r2, [`CascadeResearch.Degrees.merge_invariant`](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/81f52f147623b18b10424e075130d5de2b4b7030/COMMISSIONS/B3-A01/degrees/Attribution.lean) proves preservation for a fragment under a non-injective map preserving existence, attributes and four structural atoms. The fragment excludes `refIs`, `coref` and laws. `coref_separates` and `count_separates` exhibit lost co-reference and referent-distinctness answers. Laws with bodies inside the fragment and a characterization beyond this sufficient boundary remain open.

Attribute values and references must descend appropriately before conservativity can be asserted. The result does not by itself describe revision of evidence supporting an identification.

## Sourced rewrite and later correction

The [sourced-identification review](../../COMMISSIONS/B3-A03/REVIEW.md) retains counterexamples in which rewriting one handle's claims onto another loses source attribution or the information required for withdrawal. Two records can have the same accepted family and merged record but differ after identification support is withdrawn.

Its positive `merge_conservative` theorem assumes `Encodes` and a question invariant under the rewrite. An untranslated question about an old handle may change. `merge_breaks_handle_kind` also shows that subject identity alone need not justify merging consistent handle-level attributions.

Retaining original sourced handles is sufficient for the worked revision account, not proved uniquely necessary. Other summaries may retain the distinctions required by selected future operations. The obstruction is against the tested destructive rewrite and bare accepted family, not every quotient or native encoding.

The broader merge/split contract remains open, especially with differently organized subjects, relational attributions and changing vocabulary. [Candidate reference](R-20261202-b3-pa-a01-subject-claim-candidate-referents.md) and [the bearer hypothesis](R-20261202-bearer-degrees-of-freedom.md) connect present-fragment preservation to meaningful correction. The cited results remain provisional.

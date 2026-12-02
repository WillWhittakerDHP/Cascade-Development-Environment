+++
id = "R-20261201-exhaustiveness-scope"
kind = "obligation"
status = "open"
targets = ["Book I", "Book II"]
sources = ["Gen 9 recovery cea985d0b9ab17075c0abd266d73eba9daf8d266, RESEARCH/gen9-recovery/records/E/G9R-E-13-bearer-register-exhaustiveness-and-identity.md", "Gen 9 archive Cascade_Gen9_2March02_Governor_Assessment.zip (sha256 9202deac1f38fdf0…), dependency crosswalk for Book II, row on register growth; prepared closeout commission (never issued)", "Gen 9 coverage follow-up branch research/gen9-coverage, RESEARCH/gen9-coverage/lean/Gen9Coverage/RegisterExpansion.lean, `no_successor_iff`, `field_eq`, `closed_necessary`, `Control.reopens`", "Gen 9 coverage follow-up, PR #7, 1c8cc4acdbfe6d76b01153f3d2d5f59a92554c7d, RESEARCH/records/R-20261201-exhaustiveness-scope.md (historical and source-qualified recovery evidence; provisional research results are not adopted)"]
+++
# Scope of negative answers when a register can grow

For a claim that a negative answer excludes every relevant bearer, identify where exhaustiveness was supplied and whether a fresh candidate can change the answer. N's classification scope marker has a bounded contract. A general marker for other inputs is a proposal requiring a test.

Gen 9 had two expansions and no theorem relating them: enlarging the family of accounts, and enlarging the list of bearers with the accounts fixed. The Governor asked that register growth be reconciled with the Book II verdicts; it was closed by a remark and the closeout that would have enforced it was never issued. The missing positive statement is now checked in Lean: if the larger listing extends the smaller and no situation of the family has an unlisted successor of the bearer in question, "it has no successor" has the same answer field in both listings; the premise is necessary where the small listing shows none; the Gen 9 adverse control is its failure. The premise concerns one bearer and one relation, not the whole listing — a candidate for the bounded scope marker this record asks about.

Historical origin as reported in the recovery · G9R-E-13 (reviewer).

Provisional research proof: [RegisterExpansion.lean](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/1c8cc4acdbfe6d76b01153f3d2d5f59a92554c7d/RESEARCH/gen9-coverage/lean/Gen9Coverage/RegisterExpansion.lean).

Recovery evidence: [Gen 9 coverage follow-up at 1c8cc4a](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/1c8cc4acdbfe6d76b01153f3d2d5f59a92554c7d/RESEARCH/records/R-20261201-exhaustiveness-scope.md). Added historical findings and Lean checks are source-reported; the research results remain provisional.

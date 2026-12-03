+++
id = "R-20261201-correlated-route-summaries"
kind = "opportunity"
status = "open"
targets = ["Book I", "Book II"]
sources = ["Gen 9 recovery cea985d0b9ab17075c0abd266d73eba9daf8d266, RESEARCH/gen9-recovery/records/B/G9R-B-08-summaries-interface-and-correlated-families.md", "Gen 9 folder (read-only source on the Owner's Mac), sources/planning/Post_ASI_Pre_Gen9_Plan.md, discussion record, section 'Reusing proofs without enumerating a house'", "Gen 9 coverage follow-up, PR #7, 1c8cc4acdbfe6d76b01153f3d2d5f59a92554c7d, RESEARCH/records/R-20261201-correlated-route-summaries.md (historical and source-qualified recovery evidence; provisional research results are not adopted)", "B3-A11 PR #41, returned head d35708a54e2d68453a311f4512c5138531eaf393, COMMISSIONS/B3-A11/synthesis (provisional research, not adoption)", "COMMISSIONS/B3-A11/REVIEW.md, managing mathematical review; proved results distinguished from analytical corrections and remaining questions"]
related = ["R-20261201-correlated-supply-without-listing", "R-20261201-n-oq-necessary-reuse-conditions", "R-20261202-summaries-under-revision"]
+++
# Smaller exact summaries of correlated outside routes

N supplies the sealed interface result for a fixed outside. For a correlated family without a greatest or least member, retaining all member summaries can be exact while saving no work. Find a smaller sufficient summary or a lower bound; test incompatible paths introduced by pooling.

Will's concern, as the planning discussion records it, is the practical form of this record: a house account "cannot depend on enumerating every possible condition of every member", and "two summaries may each be adequate separately and lose a shared dependency when combined". The same passage tabulates five inspection questions with the lightest account sufficient for each (path, isolation, delivery, continuing supply, warrant) and asks that equipment be added "without discarding the simpler account". See `R-20261202-summaries-under-revision` for what changes when grounds can be withdrawn.

Historical origin as reported in the recovery · G9R-B-08 (Owner).

Recovery evidence: [Gen 9 coverage follow-up at 1c8cc4a](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/1c8cc4acdbfe6d76b01153f3d2d5f59a92554c7d/RESEARCH/records/R-20261201-correlated-route-summaries.md). Added historical findings and Lean checks are source-reported; the research results remain provisional.

## Reviewed A11 evidence and live questions

The [A11 managing review](../../COMMISSIONS/B3-A11/REVIEW.md) assesses [the return at `d35708a54e2d68453a311f4512c5138531eaf393`](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/d35708a54e2d68453a311f4512c5138531eaf393/COMMISSIONS/B3-A11/synthesis). Its weighted substitution results and uncertainty examples advance this question without closing it or adopting the research.

**Proved in the return.** `Passage.plug`, `plug_congr` and `plug_two` give exact substitution for fixed, stateless passage relations under explicit separation premises. `Whole.correlated_vs_marginals` proves that a supplied joint family settles the whole's isolation while the product of its component marginals leaves isolation open. This complements N-r2's existing `Cascade.Excursion.Correlated.union_not_exact`: individually possible excursions cannot simply be unioned into one relation when their witnesses are incompatible. Neither result yet supplies an economical general composition of correlated families of component summaries.

**Analytical correction.** Preserve the original record's distinction: retaining the set of complete jointly possible summaries can be exact, even when it saves no work. If a question factors as `q = q̄ ∘ σ` on `Γ`, then `Field Γ q = Field (σ '' Γ) q̄`. The full image family `σ '' Γ` therefore preserves that question's answer field. This is a consequence of the existing family/image algebra, not a newly verified A11 theorem. It is different from replacing a joint family by separate component marginals or pooling all possible passage edges into one graph. For example, one alternative can supply only `a → b` and another only `b → c`; their edge union invents `a → c`, whereas keeping the two complete records separately does not. The return's phrase that sets of possible port records are not exact should not replace this distinction.

**Live questions.** Find a smaller sufficient joint summary, a representation by shared witnesses, or a lower bound that explains when no useful compression exists. Establish composition on the actual admitted correlated family, including the context when it varies, rather than assuming independent local choices. Examine whether the retained relation still suffices after observation, intervention, revision or state-changing passage. Static per-configuration substitution and semantic sufficiency alone provide neither finite experimental recovery nor an efficient representation. The owner's concern about avoiding exhaustive enumeration remains central.

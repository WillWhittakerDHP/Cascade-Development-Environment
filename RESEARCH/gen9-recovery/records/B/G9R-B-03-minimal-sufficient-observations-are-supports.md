---
id: G9R-B-03
title: Minimal sufficient observation sets are N's supports on the family of answer-separated pairs
kind: recovered-result
status: resolved-by-recovery
classification: obtainable-from-N
books: [I]
origin: Owner
origin_date: 2026-11-18
gen9_sources: ["work/1March04/review/REVIEW_STAGE2.md:25,115-123", "work/1March04/lean_candidate/CascadeGen9/Books/I/Determination.lean:246-249", "work/1March06/lean_candidate/Evidence.lean:63-73,122-159", "work/1March06/review/stage1/STAGE1_FORMULATION_ANSWERS.md:15-38", "work/1March06/review/stage2/REVIEW_STAGE2_RF.md:51-70", "work/1March07/closeout/RULING_VERIFICATION.md:85-98"]
recovery_records: [B-17, B-01]
n_evidence: [Cascade.Observation.Resolves, Cascade.Observation.resolves_iff_factor, Cascade.Observation.Restates, Cascade.Observation.restates_iff_coarsest, Cascade.Observation.Example.same_score, Cascade.Support.Excludes, Cascade.Support.IsSupport, Cascade.Support.exists_support, Cascade.Support.Essential, Cascade.Support.essential_iff_forall_support, Cascade.Support.Alternatives.alternatives, Cascade.Support.Infinite.no_support, Cascade.Agreement.Agree, Inquiry.analysis_sound]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/NecessaryObservations.lean", "RESEARCH/gen9-recovery/lean/Gen9Recovery/EvidenceSupports.lean"]
depends_on: [G9R-B-01]
importance: high
---
## Historical observation (Gen 9)
Steward claim "the coarsest determining record need not exist" was refuted by a reviewer: for any `F, φ` the indicator of `φ` determines `φ` and factors through every determining record (`indicator_coarsest`). The Owner then made the repaired question part 2 of his directive: fix the admissible observations independently of the answer, and ask which combinations settle, when a minimal option exists, when several are incomparable, and what justifies uniqueness. Steward's `Evidence` chapter: readouts `obs : ι → σ → V`, `Settles F obs φ J` for `J : Finset ι`;
`settles_iff_separates : Settles F obs φ J ↔ ∀ s t, F s → F t → φ s → ¬φ t → ∃ i ∈ J, obs i s ≠ obs i t`; `exists_minimal`; `minimal_unique_of_inter_closed`; `necessary_unique_minimal` (if the necessary readouts settle, they are the unique minimal option); `pair_settles_neither_alone`; `no_option_of_indistinguishable`; `PerformableSettles`.
Open at Gen 9 end: nothing prevents `obs` from encoding `φ`; a reviewer's non-existence witness (`σ = ℚ`, `φ x := x > 0`, records `r_ε := {x ≥ ε}`: every `r_ε` determines, none is coarsest among them) never formalized; empty family makes `∅` minimal; uniqueness never exercised; inclusion-minimal closing levels (`KeyLevels`) never taken up.

## Present assessment against Version N (2026-12-01)
N has the single-observation theory (`Resolves`, `restates_iff_coarsest` — Gen 9's `indicator_coarsest` as a stated theorem, with the moral drawn in Book I §6.3 that counting answers per outcome cannot tell an informative observation from a restatement). N has no theorem about *sets* of observations. The lead's `NecessaryObservations.lean` supplies irredundancy = separating witness per retained observation and minimal ≠ minimum.
What I add: the whole Gen 9 `Evidence` chapter is an instance of N's support theory (Book I §9.4). Take as background the answer-separated pairs `{(m, m') | m, m' ∈ Γ, q m ≠ q m'}` and as premise `i` "the pair agrees on observation `i`". Then (kernel-checked, `Gen9Recovery.EvalB.resolves_iff_excludes`):
`S resolves q on Γ ↔ Cascade.Support.Excludes (sepPairs Γ q) (agreeAt obs) (fun _ => ()) Set.univ S`.
Consequently: an inclusion-minimal resolving set is a `Cascade.Support.IsSupport`; existence inside any finite resolving set is `exists_support` (`EvalB.exists_minimal_resolving`); a *necessary* observation is an `Essential` premise and lies in every minimal set (`essential_iff_forall_support`); Gen 9's `necessary_unique_minimal` is `EvalB.support_unique_of_essential_excludes` (if the essential premises already exclude, they are the unique support — a general fact about supports that N does not state); several incomparable minimal options are `Cascade.Support.Alternatives.alternatives`; an infinite observation class with no minimal option is `Cascade.Support.Infinite.no_support` read through the same dictionary. `settles_iff_separates` is the definition of `Excludes` unfolded.
Difference in definitions: Gen 9's `Settles` uses `Finset ι` and `Prop` queries; N's `Resolves` allows any answer type; the dictionary is exact for both.

## Residual question and next discriminator
(1) Placement: one paragraph and three corollaries in Book I §6.3 or §9.4 would give N the "what would settle it" inference the Owner asked for; this is a conservative addition. (2) Query-independence of the observation class remains unenforced in both Gen 9 and N; a formal surrogate worth testing: require the class to be closed under no operation that reads `q` — e.g. state results for a class fixed before a *family of questions*, and ask for a set resolving all of them (then the indicator of one question is not automatically available). No Lean target yet. (3) The ℚ witness concerns the coarseness order among single admissible records, not sets; N's nearest is `Cascade.Substitution.Cofinite.jointly_not_replaceable`; a direct statement over `Cascade.Observation.Resolves` (an infinite admissible class in which every member resolves and none is coarsest *within the class*) is unproved. (4) Performability (in-class ≠ performable) is supply in N; `Inquiry.Obs` schemas with set-valued outcomes are the N object to carry it.

---
id: G9R-C-06
title: Laws over relations between bearers (composition, exclusion, functionality, converse) — N's Book II laws constrain classifications only
kind: opportunity
status: partially-resolved
classification: obtainable-from-N
books: [I, II]
origin: Steward
origin_date: 2026-11-18
gen9_sources: ["work/2March05/lean_candidate/CascadeGen9/Books/I/Patterns.lean:87-172", "work/2March05/lean_candidate/CascadeGen9/Books/II/Relations.lean:98-187,336-427,536-656", "work/2March02/STEWARD_ACCOUNT.md:79-133,215-217", "work/2March04/plans/basis/2March03/GOVERNOR_ACCOUNT_2March03.md:31"]
recovery_records: [C-10, C-12]
n_evidence: [Organization.Laws.adm_eq_inter, Organization.Laws.adm_diff_cons, Organization.Laws.law_determines, Organization.Laws.open_without_law, Organization.Laws.imp_pointwise, Organization.Laws.exists_not_pointwise, Cascade.Family.restrict, Organization.Language.AtMostOne.broken_by_addition, Organization.Correspondence.QuotientJoin.push_comp_fails]
recovery_lean: []
depends_on: []
importance: medium
---
## Historical observation (Gen 9)
2March02 built a law layer over families. Book I part: `MatchesOn F L := ∀ s, F s → L s`, with `entailed_of_pattern`,
`possible_of_pattern`, `conditional_entailed`, `pattern_record_inconsistent`. Book II part: `RelFrame σ B ι` with named
relations and per-account patterns `Composes n₁ n₂ n₃` (`n₁ a b ∧ n₂ b c → n₃ a c`), `Excludes`, `Functional`,
`Converse`. Five controls on one five-account grain: no pattern (antecedents entailed, third relation mixed); pattern
present (entailed, with `pattern_not_query`); open organization; mixed pattern (only `K → n₃ a c` entailed);
inconsistency versus inhabited exclusion.

Two design findings. Under the Owner's later wording the layer was renamed from "law" to "pattern/matching"; and a law,
a query and a reading have the same type and differ only in role and warrant. Controls for information change showed the
patterns are relative to vocabulary and grain: `merge_breaks_functional` (merging two names destroys functionality),
`coarsen_breaks_composes` and `coarse_apparent_join` (coarsening bearers breaks composition and creates an apparent
join).

## Present assessment against Version N (2026-12-01)
The Book I part is established: a law that removes situations is a constraint, i.e. `Cascade.Family.restrict`, and N
keeps constraints apart from definitional laws (Book I §3.4). Deletion-stability, which Gen 9 tested with
`withdrawal_control`, is `Organization.Laws.adm_eq_inter` and `adm_diff_cons`.

`Composes` is a Horn rule with two premises. Book I §12.3 already says what such a rule does over an interval supply:
necessity is decided at an extreme for positive formulas, possibility is not. That is sharper than the Gen 9 controls
and explains them. The Gen 9 "mixed pattern" control is the case where the rule is itself only possible.

The grain controls are established in other clothes: functionality is an at-most-one sentence, not preserved by
homomorphisms (`Organization.Language.AtMostOne.broken_by_addition`); composition is not preserved by a quotient
(`Organization.Correspondence.QuotientJoin.push_comp_fails`).

What N does not have is the Book II part. `Organization.Laws` is about classifications:
"Laws constrain classifications only" (Book II, Scope and limits), and its two law shapes are an implication between
class memberships of one bearer and an existential law. `law_determines` and `open_without_law` are the classification
analogues of Gen 9's pattern-bearing and no-pattern controls. There is no N statement of a law about a *relation
between* bearers or wholes as an organizational law with deletion-stable semantics, and none of `Excludes`,
`Functional`, `Converse` as law shapes.

The Gen 9 "same type, different role" finding is not contradicted by N but N resolves it differently: role is carried by
where the item sits in the input (constraint, definitional law, question) and by the status tag of the scope report.

## Residual question and next discriminator
Extend `Organization.Laws` (or state beside it) a family `AdmR` of relational structures over fixed bearers under a list
of relational laws, and prove the three properties N proves for classification laws: intersection of single-law
families; deletion re-admits exactly the violators; pointwise-ness. `Organization.Laws.exists_not_pointwise` predicts the
split: `Excludes` and `Converse` are pointwise on pairs, `Composes` is Horn and not pointwise on pairs, `Functional` is
an at-most-one constraint for which Book I §12.3 says possibility is not decided at an extreme. Proving that table for
the four Gen 9 shapes is the discriminator; it would also say which of them the certified implication route can serve.

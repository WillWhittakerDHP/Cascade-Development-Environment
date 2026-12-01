---
id: G9R-E-05
title: The six outstanding RCD-A1 repairs and further review gaps, checked one by one against N
kind: limitation
status: partially-resolved
classification: obtainable-from-N
books: [I, II]
origin: reviewer
origin_date: 2026-11-20
gen9_sources: ["work/Repeal_Checkpoints_Definitions01/review/STAGE2_REVIEW_RCD-E2.md:178-242", "work/Repeal_Checkpoints_Definitions01/review/STAGE2_REVIEW_RCD-E1.md:204-249", "work/Repeal_Checkpoints_Definitions01/lean/Accounts_RCD-A1.lean:486-617,720-748"]
recovery_records: [E-56, E-55, E-11, E-53]
n_evidence: [Cascade.Family.expand, Cascade.Supply.trace_admit_new, Cascade.Supply.old_fields_after_new_evidence, Cascade.Supply.admit_new_not_commuting, Cascade.Family.expand_all_questions_iff, Cascade.Answer.Status, Cascade.Answer.Setting.scope_restsOnAdded, Cascade.Support.recorded_iff_support, Cascade.FinHigraph.ConstituentOf, Cascade.member_pi_sensitive, Cascade.Reference.strictA_conflict_forbids_coref, Cascade.coref_merge_conflict, Cascade.Family.restrict_comm, Cascade.Supply.famOf_perm, Cascade.Answer.WhichCorrect]
recovery_lean: []
depends_on: [G9R-E-04]
importance: high
---
## Historical observation (Gen 9)
RCD-E2 review verdict on RCD-A1: "Yes, with qualifications"; six MATERIAL repairs, never made:
1. **No extension by new observations.** `same_records_rival_mechanisms`: two accounts with equal records and different situations are inseparable by every `admits δ`. The claim that such rivals are excluded "only by a situation-level qualification" is unproven and false in practice — in the cases the separating act was a new observation adding occurrences. Wanted: an operation extending a setting by occurrences and a theorem that it can separate equal-record rivals.
2. **Qualifications carry no warrant.** `Entailed (qualify F (worldQ P)) P` is a tautology; exclusion by evidence and by assumption are formally identical.
3. **Flat `Grounding` fails on originals** (no "established"/"indication", no layered or mediated provenance).
4. **Grain and reality do not compose** (coarse settings have no `Real`).
5. **Containment and whole-bearing conflated** in one coarse pair type.
6. **Law-derived whole conditions have no home** (neither pushed from parts nor free whole-only).
Further gaps: witness identity and repeated reports untested; `Real` is bearer-independent although what an indication describes can depend on its bearer; `subjects : Occ → Set Cand` cannot tell joint partial bearing from independent sufficiency, and an additive constraint `k_obs = k₁ + k₂` is unrepresentable; extensional commutation (`qualify_comm`, `admits_comm`, `viewAll_perm`) erases *dependence of warrant*; record questions (capability C5) were exercised by no case; candidate bearers may need to include events and sources.

## Present assessment against Version N (2026-12-01)
1. **Resolved in N, generically.** Expansion plus evidence in the new vocabulary: `Cascade.Family.expand`, and the shadow theorem `Cascade.Supply.trace_admit_new` / `old_fields_after_new_evidence` — evidence about new vocabulary acts on old questions as acceptance of its shadow, so it can separate members no old-vocabulary restriction separates; conservativity of the bare extension is exactly coverage (`expand_all_questions_iff`).
2. **Resolved at reply level.** Premise statuses and the scope report (`Cascade.Answer.Status`, `scope_restsOnAdded`, `Cascade.Support.recorded_iff_support`). The family algebra itself still treats all restrictions alike — by design.
3. **Remains.** N's five statuses are as flat as `Grounding`; no source/mediation structure; "indication" has no value. Per-report retraction is an N open question.
4. **Not applicable / partly remains.** N has no `Real`; attribute values belong to bearers, and blobs are not bearers (Book II §2.2). A whole-level condition needs a bearer token for the whole. N technical §9.4 item 1 ("Are candidate bearers blobs?") is the open form.
5. **Kept apart by construction** as far as it goes: "a bearer lies within X" is constituency/membership (`Cascade.FinHigraph.ConstituentOf`, `Cascade.member_pi_sensitive`); "X itself bears a" is unavailable unless X is separately a bearer — so the conflation cannot occur, at the price of item 4.
6. **Obtainable.** A definitional law (Book I §3.4) names a formula built from constituent atoms and attributes, e.g. whole-level "wet(X) := some description denotes a constituent of X that is wet"; it changes no family. A law that *constrains* is a constraint with the supplier's warrant. N thereby distinguishes derived-by-definition from asserted-by-law, which RCD could not.
Further gaps: witness identity ↔ co-reference of descriptions plus same attribute (`strictA_conflict_forbids_coref`, `coref_merge_conflict`) — resolved for conditions that are attributes; bearer-dependence of content ↔ resolved (values are per bearer); joint partial versus independent bearing and additive constraints ↔ **not in N** (one referent per description; Booleans only; Book I §16.3) — later-book (quantities); dependence of warrant ↔ N has the exact non-commutation `Cascade.Supply.admit_new_not_commuting` (evidence in new vocabulary cannot be moved before the expansion that introduces it) alongside the commutations (`restrict_comm`, `famOf_perm`), which is the formal shape of "one classification's warrant depends on a prior identification"; record questions ↔ `which` questions (`Cascade.Answer.WhichCorrect`), partial match (G9R-E-02); candidate participants (events, sources) ↔ N bearers are bare tokens, so nothing prevents it, nothing develops it.

## Residual question and next discriminator
Open after N: (3) structured provenance; (4)/(5) whole-bearing — decide whether wholes may be bearers (N open question 1) and prove a preservation statement for a whole-level attribute under `Cascade.ConstituencyCorrespondence`; joint/apportioned bearing and additive constraints (later book). Lean target for (6): for a definitional law `wetWhole`, `Cascade.Reference.admissibleA_appendLaws_iff` already gives family invariance; add the control that the same formula imposed as a constraint changes an old answer (N has the listed-family analogue `Cascade.Listed.law_changes_old_answer`).

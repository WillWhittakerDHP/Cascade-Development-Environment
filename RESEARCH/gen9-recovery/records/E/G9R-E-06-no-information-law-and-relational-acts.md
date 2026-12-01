---
id: G9R-E-06
title: Introducing a distinction — the no-information law is N's conservative act; the relational (non-functional) form of acts is not in N's Book I
kind: recovered-result
status: partially-resolved
classification: established-in-N
books: [I]
origin: Steward
origin_date: 2026-11-19
gen9_sources: ["commissions/Repeal_Checkpoints_Definitions01/basis/source/book_i/Distinctions.lean:143-146,327-365", "commissions/Repeal_Checkpoints_Definitions01/basis/evidence/CP03_GOVERNOR_ACCOUNT_historical.md:17", "coverage/BOOK_I_MATRIX.md:115-122,369", "commissions/Repeal_Checkpoints_Definitions01/basis/source/Orders.lean:359-362,416-431", "commissions/Repeal_Checkpoints_Definitions01/basis/Gen9_Hypothesis_Intake.md:189-197"]
recovery_records: [E-59, E-02, B-06, E-66]
n_evidence: [Cascade.Supply.Conservative, Cascade.Supply.conservative_iff, Cascade.Supply.Restricting, Cascade.Supply.restricting_iff, Cascade.Supply.reopening_iff, Cascade.Supply.act_trichotomy, Cascade.Supply.conservative_comp, Cascade.Family.expand_all_questions_iff, Cascade.Family.expand_fixed_not_necessary, Cascade.Supply.admit_new_not_commuting, Organization.Grain.coarsen, Organization.Grain.incl_coarse_to_fine, Organization.Grain.incl_fine_to_coarse, Organization.Correspondence.coarsen_allT_gc]
recovery_lean: []
depends_on: []
importance: medium
---
## Historical observation (Gen 9)
Owner regularity observation (intake S): introducing a classification "does not, by itself, disqualify candidates under their other distinctions or rearrange them"; find the weakest exact survival law; "Do not install unconditional monotonicity or commutation".
Steward (1March10 r1a): for a projection `π : σ' → σ`, `Extends π F F' := ∀ t, F' t → F (π t)`, `CoversOld π F F' := ∀ s, F s → ∃ t, F' t ∧ π t = s`. `introduction_only_adds_information` (under `Extends` + inhabited `F'`, entailed/excluded statuses persist); `pullback_statuses_iff_covers` (under `Extends`, every pulled-back question keeps all four statuses iff `CoversOld`); necessity needs the full question vocabulary (`restricted_vocab_no_coverage`). Governor obligation left undone: integrate this with the relational two-orders account (`Orders`); only link, unreviewed: `Extends π F F' ↔ img (graph π) F' ≤ F`.
Separately (B1-R05): `expansion_preserves_of_closed` is sufficient only; relational candidates `entailed_backward` (`∀ s t, R s t → φ' t → φ s`, `TotalOn R F` ⟹ `Entailed (img R F) φ' → Entailed F φ`) and `roundtrip_eq_iff` were never bridged to `Revision`.

## Present assessment against Version N (2026-12-01)
The functional case is **established in N, in stronger form**. With trace `π`, `Extends` is `Cascade.Supply.Restricting Γ Γ' π` (π(Γ') ⊆ Γ), `Extends ∧ CoversOld` is `Cascade.Supply.Conservative` (π(Γ') = Γ). `Cascade.Supply.conservative_iff`: conservative iff every old question, of any answer type, keeps its field; `restricting_iff` is the Owner's regularity law (fields can only shrink); `reopening_iff` and `act_trichotomy` add the third class Gen 9 lacked; `conservative_comp` is `sequential_statuses`; `Cascade.Family.expand_fixed_not_necessary` is `restricted_vocab_no_coverage`. Difference: N's field for arbitrary answer types subsumes the four statuses; N does not assume `Extends` in the iff. The Owner's caution is honoured: reopening acts do not compose and new-vocabulary evidence does not commute (`admit_new_not_commuting`).
The **relational** form is only half present. N's Book I acts are maps. Relations appear in the uncited Book II module `Organization.Grain` on predicates over portions: `coarsen R P` is Gen 9's `img R F`; `incl_coarse_to_fine` (ExT, Inh, Covers) is `entailed_backward`; `incl_fine_to_coarse` (ExT, Homog) is `entailed_forward`; `Organization.Correspondence.coarsen_allT_gc` is the adjunction behind both. `roundtrip_eq_iff` has no N statement. So the R35–R30 integration the Governor asked for is still not done anywhere: N has the map case in Book I and the relation case, differently phrased, in Book II.

## Residual question and next discriminator
State acts along a relation `T : M' → M → Prop` in Book I terms: restricting iff `coarsen T Γ' ⊆ Γ`, conservative iff equality, and prove the field form — for every old question `q` and any target question `q'` homogeneous with it along `T` on `Γ'`, `Field Γ' q' = Field Γ q` iff conservative (for all such pairs). This would make `Cascade.Supply.conservative_iff` the graph instance and absorb `Organization.Grain.incl_*`. Obstruction to check first: with a non-functional `T` an old question need not have any reading (Gen 9 `exists_eReading_iff`; G9R-E-08), so the "every old question" quantifier must range over readable ones.

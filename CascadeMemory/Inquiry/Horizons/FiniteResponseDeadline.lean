import CascadeMemory.ChoiceSystem.Predecessor.NestedKernel
import CascadeMemory.ChoiceSystem.Viability.Robust
import CascadeMemory.Inquiry.Horizons.AnswerFields

/-!
# A uniform deadline from one finite response set among many

Every guaranteed conclusion has a uniform deadline exactly when the union of the finite stages is closed
under the guaranteed predecessor (`mu_eq_iUnion_stage_iff`).  This holds as soon as every enabled input can be
replaced by an enabled one with finitely many responses, all among its own
(`mu_eq_iUnion_stage_of_finite_refinement`), since guaranteed conclusion is the least fixed point that reaches `G` by
guaranteed steps (`mu_eq`, `stage_eq`).
In particular it holds if every input has finitely many responses: each then replaces itself.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Horizons.AnswerFields

open ChoiceSystem.Predecessor (P toward within within_succ within_mono lfp_toward_eq_iUnion)
open ChoiceSystem.Viability

variable {S X : Type} (T : FormedPresents.Sys S X)

theorem preCtl_eq_P (W : Set S) : preCtl T W = P (rviabChoice { T with adm := Set.univ }) W :=
  Set.ext fun _ => (and_iff_right trivial).symm

theorem mu_eq (G : Set S) : mu T G = OrderHom.lfp (toward (rviabChoice { T with adm := Set.univ }) G) := by
  unfold mu muStep toward
  simp only [preCtl_eq_P]

theorem stage_eq (G : Set S) (n : ℕ) :
    stage T G n = within (rviabChoice { T with adm := Set.univ }) G (n + 1) := by
  induction n with
  | zero =>
    rw [within_succ]
    refine (Set.union_eq_self_of_subset_right ?_).symm
    rintro s ⟨-, x, ⟨t, ht⟩, h⟩
    exact (h ht).elim
  | succ n ih => rw [within_succ, ← ih, ← preCtl_eq_P]; rfl

theorem stage_mono (G : Set S) : Monotone (stage T G) := fun m n h => by
  simpa only [stage_eq] using within_mono _ G (Nat.succ_le_succ h)

theorem mu_eq_iUnion_stage_iff (G : Set S) :
    mu T G = ⋃ n, stage T G n ↔ preCtl T (⋃ n, stage T G n) ⊆ ⋃ n, stage T G n := by
  refine ⟨fun h => h ▸ Set.subset_union_right.trans (mu_prefixed T G), fun h => ?_⟩
  exact (mu_least T G (Set.union_subset (Set.subset_iUnion (stage T G) 0) h)).antisymm
    (iUnion_stage_sub_mu T G)

theorem mu_eq_iUnion_stage_of_finite_refinement (G : Set S)
    (h : ∀ s x, (∃ t, T.step s x t) → ∃ y, (∃ t, T.step s y t) ∧ {t | T.step s y t}.Finite ∧
      ∀ t, T.step s y t → T.step s x t) : mu T G = ⋃ n, stage T G n := by
  rw [mu_eq, lfp_toward_eq_iUnion _ _ fun s _ c hc => h s c hc]
  simp only [stage_eq]
  exact ((within_mono _ G).iUnion_nat_add 1).symm

end Cascade.Inquiry.Horizons.AnswerFields

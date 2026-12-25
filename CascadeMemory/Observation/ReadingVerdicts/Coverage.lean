import CascadeMemory.Observation.ReadingVerdicts.Settlement

/-!
# Coverage: readings no condition produces, and conditions that produce no reading

A reading accepts or rejects iff it is settled and some admitted condition can produce it (`accept_or_reject_iff`), so
every reading does iff every reading has a compatible condition and no reading comes from two admitted conditions with
opposite answers (`accept_or_reject_all_iff`).  At a settled reading the verdict is right of every condition compatible
with it (`right_of_settled`).  Removing the conditions that predict no reading changes no compatible set
(`compat_of_predicting`).

Under an additive error law with error set `E` the readings with a compatible condition are `O '' Γ + E`
(`additive_nonempty_iff`).  For the diagonal reading with error at most `ε` a reading is inconsistent iff its
coordinates differ by more than `2 ε` (`diag_inconsistent_iff`).
-/

set_option autoImplicit false

namespace Cascade.Observation.ReadingVerdicts.Coverage

open Set
open scoped Pointwise

variable {X W V : Type*} {Γ : Set X} {P : X → W → Prop} {f : X → V} {C : Set V} {w : W}

theorem accept_or_reject_iff : IsAccept (values Γ P f w) C ∨ IsReject (values Γ P f w) C ↔
    (compat Γ P w).Nonempty ∧ SettledAt Γ P f C w := by
  simp only [IsAccept, IsReject, SettledAt, values, image_nonempty, subset_compl_iff_disjoint_right,
    and_or_left]

theorem accept_or_reject_all_iff :
    (∀ w, IsAccept (values Γ P f w) C ∨ IsReject (values Γ P f w) C) ↔
      (∀ w, (compat Γ P w).Nonempty) ∧
        ∀ x ∈ Γ, ∀ y ∈ Γ, f x ∈ C → f y ∉ C → ¬ ∃ w, P x w ∧ P y w := by
  simp only [accept_or_reject_iff, forall_and, settled_all_iff_no_confusion]

theorem right_of_settled (h : SettledAt Γ P f C w) {x : X} (hx : x ∈ compat Γ P w) :
    f x ∈ C ∧ IsAccept (values Γ P f w) C ∨ f x ∉ C ∧ IsReject (values Γ P f w) C :=
  have hv : f x ∈ values Γ P f w := ⟨x, hx, rfl⟩
  h.imp (fun h => ⟨h hv, ⟨_, hv⟩, h⟩)
    fun h => ⟨h hv, ⟨_, hv⟩, subset_compl_iff_disjoint_right.1 h⟩

theorem compat_of_predicting (Γ : Set X) (P : X → W → Prop) :
    compat {x ∈ Γ | ∃ w, P x w} P = compat Γ P := by
  ext w x
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, w, h.2⟩, h.2⟩⟩

theorem additive_nonempty_iff {G : Type*} [AddCommGroup G] {O : X → G} {E : Set G} {w : G} :
    (compat Γ (fun x w => w - O x ∈ E) w).Nonempty ↔ w ∈ O '' Γ + E := by
  simp only [mem_add, exists_mem_image]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, _, h, by abel⟩,
    fun ⟨x, hx, e, he, h⟩ => ⟨x, hx, by simpa [← h] using he⟩⟩

theorem diag_inconsistent_iff (w : ℝ × ℝ) (ε : ℝ) :
    values univ (fun x w => ‖Odiag x - w‖ ≤ ε) id w = ∅ ↔ 2 * ε < |w.1 - w.2| := by
  rw [values_diag, Icc_eq_empty_iff, not_le, ← max_sub_min_eq_abs']
  constructor <;> intro h <;> linarith

end Cascade.Observation.ReadingVerdicts.Coverage

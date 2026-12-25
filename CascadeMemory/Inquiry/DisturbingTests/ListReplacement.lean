import CascadeMemory.Inquiry.DisturbingTests.DecisionCounts
import Mathlib.Order.Minimal
import Mathlib.Data.Set.Finite.Basic
import CascadeMemory.Inquiry.DisturbingTests.PerformedTests

/-!
# When lists replace strategies on a family

Four conditions on a family `F`, each implying the next: one list refines every list on `F`; every strategy is refined
by some list; every target that a strategy settles, a list settles; the same for two-valued targets. The first implies
the second by `refines_of_greatest`, and the second and third are equivalent (`forall_refines_iff`). The second does
not imply the first (`Modes.exists_list_refines`, `Modes.no_greatest_list`), nor the fourth the third
(`Five.boolean_not_all`). So a strategy that gains on all lists requires that no list be greatest, and with finitely
many states there are then two maximal lists neither of which refines the other (`exists_maximal_pair`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model
variable {X E Y : Type*} (M : Model X E Y) (F : X → Prop)

theorem run_eq_of_run_preset_eq (t : Tree E Y) {x x' : X} (h : ∀ w, M.run (preset w) x = M.run (preset w) x') :
    M.run t x = M.run t x' := by
  induction t generalizing x x' with
  | done => rfl
  | ask e k ih =>
    have he : M.read e x = M.read e x' := by simpa [run, preset] using h [e]
    simp only [run, he]
    exact congrArg _ (ih _ fun w => (List.cons.inj (h (e :: w))).2)

variable {M F}

theorem refines_of_greatest {w : List E} (h : ∀ w', M.Refines F (preset w) (preset w')) (t : Tree E Y) :
    M.Refines F (preset w) t :=
  fun x x' hx hx' he => M.run_eq_of_run_preset_eq t fun w' => h w' x x' hx hx' he

theorem forall_refines_iff {X E Y : Type} {M : Model X E Y} {F : X → Prop} : (∀ t, ∃ w, M.Refines F (preset w) t) ↔
    ∀ (Z : Type) (q : X → Z), M.adaptive (disagreements F q) → M.fixed (disagreements F q) := by
  refine ⟨fun h Z q ⟨t, ht⟩ => ?_, fun h t => ?_⟩
  · obtain ⟨w, hw⟩ := h t
    exact ⟨w, fun x x' hd he => ht x x' hd (hw x x' hd.1 hd.2.1 he)⟩
  · obtain ⟨w, hw⟩ := h _ (M.run t) ⟨t, fun _ _ hd => hd.2.2⟩
    exact ⟨w, fun x x' hx hx' he => by_contra fun hn => hw x x' ⟨hx, hx', hn⟩ he⟩

theorem exists_maximal_pair [Finite X] (h : ¬ ∃ w, ∀ w', M.Refines F (preset w) (preset w')) :
    ∃ w₁ w₂, (∀ w, M.Refines F (preset w) (preset w₁) → M.Refines F (preset w₁) (preset w)) ∧
      (∀ w, M.Refines F (preset w) (preset w₂) → M.Refines F (preset w₂) (preset w)) ∧
      ¬ M.Refines F (preset w₁) (preset w₂) ∧ ¬ M.Refines F (preset w₂) (preset w₁) := by
  let P (w : List E) : Set (X × X) := {p | F p.1 ∧ F p.2 ∧ M.run (preset w) p.1 = M.run (preset w) p.2}
  have hP (w w') : M.Refines F (preset w) (preset w') ↔ P w ⊆ P w' :=
    ⟨fun h _ hp => ⟨hp.1, hp.2.1, h _ _ hp.1 hp.2.1 hp.2.2⟩,
      fun h x x' hx hx' he => (h (a := (x, x')) ⟨hx, hx', he⟩).2.2⟩
  simp only [hP] at h ⊢
  have key (w) : ∃ w₁, P w₁ ⊆ P w ∧ ∀ w', P w' ⊆ P w₁ → P w₁ ⊆ P w' := by
    obtain ⟨_, hle, ⟨w₁, rfl⟩, hm⟩ := (Set.toFinite (Set.range P)).exists_le_minimal ⟨w, rfl⟩
    exact ⟨w₁, hle, fun w' hw' => hm ⟨w', rfl⟩ hw'⟩
  push Not at h
  obtain ⟨w₁, -, h₁⟩ := key []
  obtain ⟨w', hw'⟩ := h w₁
  obtain ⟨w₂, hle, h₂⟩ := key w'
  have h₁₂ : ¬ P w₁ ⊆ P w₂ := fun hs => hw' (hs.trans hle)
  exact ⟨w₁, w₂, h₁, h₂, h₁₂, fun hs => h₁₂ (h₁ _ hs)⟩

end Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model

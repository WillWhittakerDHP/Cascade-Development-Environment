import CascadeMemory.ChoiceSystem.Viability.FormationComparison

/-!
# Iterating formation from all states

`D ↦ ⋃ x, formedTo T D x` keeps the admitted states with some response in `D`.  Iterated from the set of
all states, its first stage asks only for an enabled response, admitted or not; its stages interleave with
the formed sets `iter (viabChoice T) n`, so images of the two sequences have the same intersection, and its
largest post-fixed set is the viability kernel.  Its first stage can be nonempty when no state is formed in
one step (`enabled_nonempty_formed_empty`).
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Viability.FormedPresents

open Predecessor (P iter V)

variable {S X : Type} (T : Sys S X)

theorem iter_succ_eq_iUnion_formedTo (n : ℕ) :
    iter (viabChoice T) (n + 1) = ⋃ x, formedTo T (iter (viabChoice T) n) x := by
  ext s
  simp [mem_iter_viabChoice_succ_iff, formedTo]

theorem enabled_iterates_interleave (n : ℕ) :
    (fun D => ⋃ x, formedTo T D x)^[n + 1] Set.univ ⊆ iter (viabChoice T) n ∧
      iter (viabChoice T) n ⊆ (fun D => ⋃ x, formedTo T D x)^[n] Set.univ := by
  have mono {D E : Set S} (h : D ⊆ E) : ⋃ x, formedTo T D x ⊆ ⋃ x, formedTo T E x :=
    Set.iUnion_mono fun _ _ ⟨hs, s', hst, hs'⟩ => ⟨hs, s', hst, h hs'⟩
  induction n with
  | zero => exact ⟨Set.iUnion_subset fun _ _ h => h.1, Set.subset_univ _⟩
  | succ n ih =>
    rw [iter_succ_eq_iUnion_formedTo]
    simp only [Function.iterate_succ_apply'] at ih ⊢
    exact ⟨mono ih.1, mono ih.2⟩

theorem iInter_image_enabled_iterates {A : Type} (q : S → A) :
    ⋂ n, q '' (fun D => ⋃ x, formedTo T D x)^[n] Set.univ = ⋂ n, q '' iter (viabChoice T) n :=
  (Set.subset_iInter fun n => (Set.iInter_subset (fun n => q '' _^[n] _) (n + 1)).trans
    (Set.image_mono (enabled_iterates_interleave T n).1)).antisymm
    (Set.iInter_mono fun n => Set.image_mono (enabled_iterates_interleave T n).2)

theorem isGreatest_V_formedTo : IsGreatest {D | D ⊆ ⋃ x, formedTo T D x} (V (viabChoice T)) := by
  have h (D : Set S) : D ⊆ ⋃ x, formedTo T D x ↔ D ⊆ P (viabChoice T) D := by
    rw [subset_P_viabChoice_iff]
    refine ⟨fun h => ⟨fun s hs => ?_, fun s hs => ?_⟩, fun h s hs => ?_⟩
    · obtain ⟨_, hs, _⟩ := Set.mem_iUnion.1 (h hs); exact hs
    · obtain ⟨x, _, hs⟩ := Set.mem_iUnion.1 (h hs); exact ⟨x, hs⟩
    · obtain ⟨x, hx⟩ := h.2 s hs; exact Set.mem_iUnion.2 ⟨x, h.1 hs, hx⟩
  exact ⟨(h _).2 (P _).map_gfp.ge, fun D hD => (P _).le_gfp ((h D).1 hD)⟩

open Comparison.Examples.AdmittedSuccessor in
theorem enabled_nonempty_formed_empty :
    (⋃ x, formedTo T' Set.univ x).Nonempty ∧ iter (viabChoice T') 1 = ∅ := by
  refine ⟨⟨false, Set.mem_iUnion.2 ⟨(), a08_ne_a10.2⟩⟩, (iter_succ_eq_iUnion_formedTo T' 0).trans ?_⟩
  simp [iter, viabChoice, formedTo, T']

end Cascade.ChoiceSystem.Viability.FormedPresents

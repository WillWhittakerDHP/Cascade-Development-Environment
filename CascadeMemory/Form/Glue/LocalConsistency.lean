import CascadeMemory.Form.Glue.Windows.CyclicConsistency
import CascadeMemory.Inquiry.Wanted

/-!
# Gluing through join interfaces and realization on pairs

Every attainable join-consistent family is realized iff each one is realized on each pair of readings and
realization on the pairs implies realization (`gluesOn_iff_pairs`).  Two readings glue iff their kernels permute
(`gluesOn_pair_iff_permute`).  `connected_glues_on_pair` concerns three readings on a carrier that chains of equal
readings connect; on a carrier in several parts its conclusion fails (`Examples.LocalConsistency.glues_but_no_pair`).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.JoinInterface

open Setoid

variable {S : Type} {ι : Type*} {L : ι → Type} {v : ∀ i, S → L i}

/-- Every attainable join-consistent family on `R` is realized. -/
def GluesOn (v : ∀ i, S → L i) (R : Set ι) : Prop :=
  ∀ e, Attainable v R e → JoinConsistent v R e → RealizedOn v R e

theorem gluesOn_iff_pairs {R : Set ι} :
    GluesOn v R ↔
      (∀ e, Attainable v R e → (∀ k ∈ R, ∀ l ∈ R, k ≠ l → RealizedOn v {k, l} e) → RealizedOn v R e) ∧
        ∀ e, Attainable v R e → JoinConsistent v R e → ∀ k ∈ R, ∀ l ∈ R, k ≠ l → RealizedOn v {k, l} e := by
  refine ⟨fun h => ⟨fun e hA hp => h e hA (joinConsistent_of_realizedOn_pairs hp), fun e hA hJ k hk l hl _ m hm => ?_⟩,
    fun h e hA hJ => h.1 e hA (h.2 e hA hJ)⟩
  have hR : ({k, l} : Set ι) ⊆ R := Set.pair_subset hk hl
  refine Set.Subset.antisymm (by rintro _ ⟨s, hs, rfl⟩; exact hs m hm) ?_
  exact (h e hA hJ m (hR hm)).ge.trans (Set.image_mono fun s hs n hn => hs n (hR hn))

theorem gluesOn_pair_iff_permute {i j : ι} (hij : i ≠ j) :
    GluesOn v {i, j} ↔ Permute (ker (v i)) (ker (v j)) := by
  classical
  rw [← difunctional_iff_permute, difunctional_iff_twoGlue]
  have hC : ∀ e : ∀ i, Set (L i), CR v {i, j} e = {s | v i s ∈ e i ∧ v j s ∈ e j} := fun e => by
    ext s; simp [CR]
  constructor
  · intro h A B hA hB hAB
    obtain ⟨e, rfl, rfl⟩ : ∃ e : ∀ i, Set (L i), e i = A ∧ e j = B :=
      ⟨Function.update (Function.update (fun _ => ∅) i A) j B, by simp [hij], by simp⟩
    have := h e (by rintro _ (rfl | rfl); exacts [hA, hB]) (by
      rintro _ (rfl | rfl) _ (rfl | rfl) hne
      · exact (hne rfl).elim
      · exact hAB
      · rw [joinSetoid, sup_comm]; exact hAB.symm
      · exact (hne rfl).elim)
    rw [← hC]
    exact ⟨this i (Or.inl rfl), this j (Or.inr rfl)⟩
  · intro h e hA hJ
    have := h (e i) (e j) (hA i (Or.inl rfl)) (hA j (Or.inr rfl)) (hJ i (Or.inl rfl) j (Or.inr rfl) hij)
    rintro _ (rfl | rfl)
    · rw [hC]; exact this.1
    · rw [hC]; exact this.2

def connected_glues_on_pair : Cascade.Wanted :=
  ⟨∀ (S : Type) [Finite S] (L : Fin 3 → Type) (v : ∀ i, S → L i), ⨆ i, ker (v i) = ⊤ → GluesOn v Set.univ →
    ∃ i j, i ≠ j ∧ GluesOn v {i, j}⟩

end Cascade.Form.Glue.JoinInterface

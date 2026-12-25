import CascadeMemory.Histories.Records.UnionSummaries
import CascadeMemory.Histories.Records.StepDetermination

/-!
# Criteria on a declared class of families

On a class that contains the families of one or two histories, step determination implies step determination over the
finite families (`StepDet.finite_of_pairs`).

For the class of unions of given blocks, the step criterion is one of blocks: whatever combination a block satisfies
after the step, it satisfies some combination before it that no block satisfies at the same reading without satisfying
the first after the step (`stepDet_unions_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Records

open Set

variable {Hist X Y Y' Z Z' : Type*}

theorem D_insert_of_typeOf_subset {v : Hist → Y} {Ψ : Set (Set Hist)} {H : Set Hist} {h k : Hist} (hk : k ∈ H)
    (hv : v k = v h) (hT : typeOf Ψ h ⊆ typeOf Ψ k) : D v Ψ (insert h H) = D v Ψ H := by
  funext y
  ext F
  refine ⟨?_, fun ⟨hF, x, hx, hs⟩ => ⟨hF, x, mem_insert_of_mem h hx, hs⟩⟩
  rintro ⟨hF, x, rfl | hx, hy, hs⟩
  · exact ⟨hF, k, hk, hv.trans hy, fun ψ hψ => (hT ⟨hF hψ, hs ψ hψ⟩).2⟩
  · exact ⟨hF, x, hx, hy, hs⟩

variable {fin : Hist → Z} {σ : Z → Z' → Prop} {v' : Z' → Y'} {w : Z → Y} {Ψ : Set (Set Hist)}

theorem StepDet.finite_of_pairs {𝒞 : Set (Set Hist)} (h𝒞 : ∀ h h', {h, h'} ∈ 𝒞) (hd : StepDet 𝒞 fin σ v' w Ψ) :
    StepDet {H | H.Finite} fin σ v' w Ψ := by
  refine (stepDet_finite_iff_monotone fin σ v' w Ψ).2 fun h k y' hw hT ⟨z, hz⟩ => ?_
  have hm : ∅ ∈ D' fin σ v' Ψ {h, k} y' := ⟨by simp, h, mem_insert h _, z, hz.1, hz.2, by simp⟩
  rw [hd _ (h𝒞 h k) _ (pair_eq_singleton k ▸ h𝒞 k k) (D_insert_of_typeOf_subset rfl hw.symm hT)] at hm
  obtain ⟨-, _, rfl, z, hz, hz', -⟩ := hm
  exact ⟨z, hz, hz'⟩

theorem stepDet_unions_iff (B : X → Set Hist) (A : Set X) :
    StepDet {H | ∃ G ⊆ A, ⋃ x ∈ G, B x = H} fin σ v' w Ψ ↔
      ∀ x ∈ A, ∀ y' F, F ∈ D' fin σ v' Ψ (B x) y' → ∃ y, ∃ E ∈ D (w ∘ fin) Ψ (B x) y,
        ∀ x' ∈ A, E ∈ D (w ∘ fin) Ψ (B x') y → F ∈ D' fin σ v' Ψ (B x') y' := by
  have key := iUnion_determines_iff (fun x => {p : Y × _ | p.2 ∈ D (w ∘ fin) Ψ (B x) p.1})
    (fun x => {p : Y' × _ | p.2 ∈ D' fin σ v' Ψ (B x) p.1}) A
  rw [exists_factor_iff (· ⊆ A)] at key
  have h₁ (G G' : Set X) : D (w ∘ fin) Ψ (⋃ x ∈ G, B x) = D (w ∘ fin) Ψ (⋃ x ∈ G', B x) ↔
      ⋃ x ∈ G, {p : Y × _ | p.2 ∈ D (w ∘ fin) Ψ (B x) p.1} = ⋃ x ∈ G', {p | p.2 ∈ D (w ∘ fin) Ψ (B x) p.1} := by
    simp only [funext_iff, Set.ext_iff, Prod.forall]
    refine forall₂_congr fun y F => iff_congr ?_ ?_ <;> simp [D] <;> grind
  have h₂ (G G' : Set X) : D' fin σ v' Ψ (⋃ x ∈ G, B x) = D' fin σ v' Ψ (⋃ x ∈ G', B x) ↔
      ⋃ x ∈ G, {p : Y' × _ | p.2 ∈ D' fin σ v' Ψ (B x) p.1} = ⋃ x ∈ G', {p | p.2 ∈ D' fin σ v' Ψ (B x) p.1} := by
    simp only [funext_iff, Set.ext_iff, Prod.forall]
    refine forall₂_congr fun y F => iff_congr ?_ ?_ <;> simp [D'] <;> grind
  trans ∀ G G', G ⊆ A → G' ⊆ A → D (w ∘ fin) Ψ (⋃ x ∈ G, B x) = D (w ∘ fin) Ψ (⋃ x ∈ G', B x) →
      D' fin σ v' Ψ (⋃ x ∈ G, B x) = D' fin σ v' Ψ (⋃ x ∈ G', B x)
  · exact ⟨fun h G G' hG hG' => h _ ⟨G, hG, rfl⟩ _ ⟨G', hG', rfl⟩,
      by rintro h _ ⟨G, hG, rfl⟩ _ ⟨G', hG', rfl⟩; exact h G G' hG hG'⟩
  · simp only [h₁, h₂]
    refine key.trans (forall₂_congr fun x _ => ?_)
    simp only [Prod.forall, not_subset, Prod.exists, mem_iUnion, mem_ofPred_eq, not_exists, exists_prop, not_and,
      and_imp]
    refine forall₂_congr fun y' F => imp_congr_right fun _ => exists₂_congr fun y E => and_congr_right fun _ =>
      forall₂_congr fun x' _ => ?_
    tauto

end Cascade.Histories.Records

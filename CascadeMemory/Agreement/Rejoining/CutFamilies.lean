import CascadeMemory.Agreement.Rejoining.AnswerPreservation

/-!
# Families over a cut that their two sides determine

An inside part `x` and an outside part `y` match when `ι x = κ y`.  Joining the two sides of a family of matched pairs
gives back a family that contains it.  Whatever the family, the join gives a view no new value iff at each matched pair
one of the parts settles the view among the matched pairs (`join_preserves_iff`).  Every family is the join of its sides
iff each interface value has at most one inside part or at most one outside part (`forall_join_eq_iff`).
-/

set_option autoImplicit false

namespace Cascade.Agreement.Rejoining.CutFamilies

open Cascade.Assembly Cascade.Assembly.Reconstruction

variable {X Y K Ω : Type} (ι : X → K) (κ : Y → K)

theorem join_preserves_iff (v : X × Y → Ω) :
    (∀ A ⊆ carrier ι κ, v '' join (Prod.fst '' A) (Prod.snd '' A) (fun x y => ι x = κ y) ⊆ v '' A) ↔
      ∀ x y, ι x = κ y → (∀ y', ι x = κ y' → v (x, y') = v (x, y)) ∨ ∀ x', ι x' = κ y → v (x', y) = v (x, y) := by
  have h := AnswerPreservation.preserves_all_iff (carrier ι κ) (L := Lab X Y) proj v
  simp only [E_eq_sides_iff.2 ⟨rfl, rfl⟩, R_sides] at h
  refine h.trans ⟨fun k x y hxy => ?_, fun k ⟨x, y⟩ hxy => ?_⟩
  · obtain ⟨_ | _, hi⟩ := k (x, y) hxy
    exacts [.inl fun y' h' => hi (x, y') h' rfl, .inr fun x' h' => hi (x', y) h' rfl]
  · rcases k x y hxy with k | k
    · exact ⟨.ins, by rintro ⟨_, y'⟩ ha (rfl : _ = x); exact k y' ha⟩
    · exact ⟨.out, by rintro ⟨x', _⟩ ha (rfl : _ = y); exact k x' ha⟩

theorem forall_join_eq_iff :
    (∀ A ⊆ carrier ι κ, join (Prod.fst '' A) (Prod.snd '' A) (fun x y => ι x = κ y) = A) ↔
      ∀ k, (ι ⁻¹' {k}).Subsingleton ∨ (κ ⁻¹' {k}).Subsingleton := by
  have h := join_preserves_iff ι κ id
  simp only [id_eq, Set.image_id', Prod.mk.injEq, true_and, and_true] at h
  have sub : ∀ A ⊆ carrier ι κ, A ⊆ join (Prod.fst '' A) (Prod.snd '' A) fun x y => ι x = κ y :=
    fun A hA p hp => ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩, hA hp⟩
  refine (forall₂_congr fun A hA => ⟨fun e => e.le, fun e => e.antisymm (sub A hA)⟩).trans (h.trans ?_)
  constructor
  · intro k v
    by_contra! hn
    obtain ⟨⟨x, hx, x', hx', nx⟩, y, hy, y', hy', ny⟩ := hn
    rcases k x y (hx.trans hy.symm) with k | k
    exacts [ny (k y' (hx.trans hy'.symm)).symm, nx (k x' (hx'.trans hy.symm)).symm]
  · intro k x y e
    exact (k (κ y)).symm.imp (fun c y' e' => c (e'.symm.trans e) rfl) fun c x' e' => c e' e

end Cascade.Agreement.Rejoining.CutFamilies

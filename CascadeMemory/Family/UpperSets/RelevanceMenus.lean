import CascadeMemory.Family.UpperSets.Boundary

/-!
# Menus that settle the minimal members, or one premise's part in them

The rivals are the upper families of subsets of `C` that contain `C` itself.  A menu of subsets settles the minimal
members (the supports) for every rival exactly when it has every proper subset of `C` (`settles_minimals_iff`), and the
same menu is needed to settle whether one given premise lies in some support (`settles_relevant_iff`).  Whether a
premise is essential, `{i}ᶜ ∉ U`, is a single comparison, and a menu settles it exactly when it has `{i}ᶜ`
(`settles_interval_mem_iff`).  So on `n` premises a fixed menu takes `2 ^ n - 1` comparisons for the supports or for one
relevance, and one for each essentiality.

The menu of all unions of classes of premises, the classes being the fibres of `f`, settles the supports exactly when no
two premises share a class (`settles_minimals_preimage_iff`).
-/

set_option autoImplicit false

namespace Cascade.Family.UpperSets

open Boundary Support.Comparisons

theorem settles_interval_mem_iff {X : Type} [PartialOrder X] {L H M : Set X} (hL : IsUpperSet L) (hH : IsUpperSet H)
    (hLH : L ⊆ H) (K : X) : Settles (Interval L H) M (fun U => K ∈ U) ↔ K ∈ M ∨ K ∉ H \ L := by
  constructor
  · intro h
    by_contra! hc
    obtain ⟨hM, hKH, hKL⟩ := hc
    have hU : L ∪ Set.Ici K ∈ Interval L H := ⟨hL.union (isUpperSet_Ici K), Set.subset_union_left,
      Set.union_subset hLH fun y hy => hH hy hKH⟩
    have hV : L ∪ Set.Ioi K ∈ Interval L H := ⟨hL.union (isUpperSet_Ioi K), Set.subset_union_left,
      Set.union_subset hLH fun y hy => hH (le_of_lt hy) hKH⟩
    have := h _ hU _ hV fun x hx => or_congr_right
      ⟨fun h => lt_of_le_of_ne h fun e => hM (e ▸ hx), fun h => le_of_lt h⟩
    exact (this.mp (.inr le_rfl)).elim hKL (lt_irrefl K)
  · rintro (hK | hK) U hU V hV h
    · exact propext (h K hK)
    · by_cases hKH : K ∈ H
      · have hKL : K ∈ L := by_contra fun h => hK ⟨hKH, h⟩
        exact propext (iff_of_true (hU.2.1 hKL) (hV.2.1 hKL))
      · exact propext (iff_of_false (fun h => hKH (hU.2.2 h)) fun h => hKH (hV.2.2 h))

variable {C : Type} {M : Set (Set C)}

private theorem eq_of_agree (hM : ∀ K ≠ Set.univ, K ∈ M) {U V : Set (Set C)}
    (hU : U ∈ Interval {Set.univ} Set.univ)
    (hV : V ∈ Interval {Set.univ} Set.univ) (h : Agree M U V) : U = V := Set.ext fun K => by
  by_cases hK : K = Set.univ
  · exact iff_of_true (hU.2.1 hK) (hV.2.1 hK)
  · exact h K (hM K hK)

private theorem mem_interval {U : Set (Set C)} (hU : IsUpperSet U) (h : Set.univ ∈ U) :
    U ∈ Interval {Set.univ} Set.univ := ⟨hU, Set.singleton_subset_iff.2 h, Set.subset_univ U⟩

theorem settles_minimals_iff : Settles (Interval {Set.univ} Set.univ) M minimals ↔ ∀ K ≠ Set.univ, K ∈ M := by
  refine ⟨fun h K hK => ?_, fun h U hU V hV hA => by rw [eq_of_agree h hU hV hA]⟩
  by_contra hM
  have := h _ (mem_interval (isUpperSet_Ici K) (Set.subset_univ K)) _
    (mem_interval (isUpperSet_Ioi K) (Set.ssubset_univ_iff.2 hK)) fun T hT =>
      witness_agree K T fun e => hM (e ▸ hT)
  exact lt_irrefl K (this.subset ⟨le_refl K, fun T hT _ => hT⟩).1

theorem settles_minimals_preimage_iff {D : Type} (f : C → D) :
    Settles (Interval {Set.univ} Set.univ) (Set.range (f ⁻¹' ·)) minimals ↔ Function.Injective f := by
  rw [settles_minimals_iff, ← Set.preimage_surjective]
  exact ⟨fun h K => (eq_or_ne K Set.univ).elim (fun e => ⟨Set.univ, e.symm⟩) (h K), fun h K _ => h K⟩

theorem settles_relevant_iff (i : C) :
    Settles (Interval {Set.univ} Set.univ) M (fun U => ∃ S ∈ minimals U, i ∈ S) ↔
      ∀ K ≠ Set.univ, K ∈ M := by
  constructor
  · intro h K hK
    by_contra hM
    by_cases hi : i ∈ K
    · let V : Set (Set C) := {T | ∃ j ∉ K, insert j (K \ {i}) ⊆ T}
      have hV : IsUpperSet V := fun S T hle ⟨j, hj, h⟩ => ⟨j, hj, h.trans hle⟩
      have hKV : K ∉ V := fun ⟨j, hj, h⟩ => hj (h (.inl rfl))
      obtain ⟨j, hj⟩ := (Set.ne_univ_iff_exists_notMem K).1 hK
      have hu : Set.univ ∈ V := ⟨j, hj, Set.subset_univ _⟩
      have hU : IsUpperSet (insert K V) := by
        rintro S T hle (rfl | hS)
        · by_cases hT : T ⊆ S
          · exact .inl (hT.antisymm hle)
          · obtain ⟨j, hj, hjS⟩ := Set.not_subset.1 hT
            exact .inr ⟨j, hjS, Set.insert_subset hj (Set.sdiff_subset.trans hle)⟩
        · exact .inr (hV hle hS)
      have := h (insert K V) (mem_interval hU (.inr hu)) V (mem_interval hV hu)
        fun T hT => or_iff_right fun e => hM (e ▸ hT)
      obtain ⟨S, hS, hiS⟩ := this.mp ⟨K,
        ⟨.inl rfl, fun T hT hle => hT.elim (fun e => e.ge) fun hT => (hKV (hV hle hT)).elim⟩, hi⟩
      obtain ⟨j, hj, hle⟩ := hS.1
      obtain rfl | hh := hS.2 (y := insert j (K \ {i})) ⟨j, hj, subset_rfl⟩ hle hiS
      exacts [hj hi, hh.2 rfl]
    · have := h _ (mem_interval (isUpperSet_Ici K) (Set.subset_univ K)) _
        (mem_interval (isUpperSet_Ioi K) (Set.ssubset_univ_iff.2 hK)) fun T hT =>
      witness_agree K T fun e => hM (e ▸ hT)
      have hm : insert i K ∈ minimals (Set.Ioi K) := ⟨Set.ssubset_insert hi, fun T (hT : K ⊂ T) hle =>
        Set.insert_subset (by
          obtain ⟨x, hx, hxK⟩ := Set.exists_of_ssubset hT
          exact (hle hx).elim (fun e => e ▸ hx) fun h => (hxK h).elim) hT.le⟩
      obtain ⟨S, hS, hiS⟩ := this.mpr ⟨_, hm, .inl rfl⟩
      exact hi (hS.2 (y := K) (le_refl K) hS.1 hiS)
  · intro h U hU V hV hA
    rw [eq_of_agree h hU hV hA]

end Cascade.Family.UpperSets

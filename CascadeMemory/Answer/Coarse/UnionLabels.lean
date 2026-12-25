import CascadeMemory.Answer.Coarse.CoarseRecordFields
import CascadeMemory.Withdrawal.Supports.Nogoods

/-!
# Labels of a conjunction of exclusions

To exclude `X ∪ X'` is to exclude `X` and to exclude `X'`.  In a finite catalogue the label members for `X ∪ X'` are the
minimal ones among the unions of a member for `X` and a member for `X'` that some situation satisfies
(`isLabel_union_iff`).  Two exclusions can each have a label member while their
conjunction has a support, which no situation satisfies, and no label member (`union_support_not_label`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Coarse

open Cascade.Support
open Cascade.Withdrawal.Supports (IsLabel isLabel_iff)

variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {X X' : Set A} {C S : Set P}

theorem exists_isLabel_subset (hC : C.Finite) (hS : S ⊆ C) (hne : (fam base prem S).Nonempty)
    (hx : Excludes base prem q X S) : ∃ L ⊆ S, IsLabel base prem q X C L := by
  classical
  lift S to Finset P using hC.subset hS
  obtain ⟨L, hLS, hL⟩ := exists_support S hS hx
  exact ⟨L, hLS, (isLabel_iff ..).2 ⟨hL, hne.mono (fam_anti hLS)⟩⟩

theorem isLabel_union_iff (hC : C.Finite) :
    IsLabel base prem q (X ∪ X') C S ↔ Minimal (fun S => ∃ L L', IsLabel base prem q X C L ∧
      IsLabel base prem q X' C L' ∧ (fam base prem (L ∪ L')).Nonempty ∧ S = L ∪ L') S := by
  have below {T : Set P} (hT : T ⊆ C) (hne : (fam base prem T).Nonempty) (hx : Excludes base prem q (X ∪ X') T) :
      ∃ U ⊆ T, ∃ L L', IsLabel base prem q X C L ∧ IsLabel base prem q X' C L' ∧
        (fam base prem (L ∪ L')).Nonempty ∧ U = L ∪ L' := by
    obtain ⟨h, h'⟩ := (excludes_union_iff ..).1 hx
    obtain ⟨L, hLT, hL⟩ := exists_isLabel_subset hC hT hne h
    obtain ⟨L', hLT', hL'⟩ := exists_isLabel_subset hC hT hne h'
    have hU := Set.union_subset hLT hLT'
    exact ⟨_, hU, L, L', hL, hL', hne.mono (fam_anti hU), rfl⟩
  have excl {L L' : Set P} (hL : IsLabel base prem q X C L) (hL' : IsLabel base prem q X' C L') :
      Excludes base prem q (X ∪ X') (L ∪ L') :=
    (excludes_union_iff ..).2 ⟨hL.2.2.1.mono Set.subset_union_left, hL'.2.2.1.mono Set.subset_union_right⟩
  constructor
  · rintro ⟨hSC, hne, hx, hmin⟩
    have least {U : Set P} (hUS : U ⊆ S) (hU : Excludes base prem q (X ∪ X') U) : U = S := by
      by_contra h
      exact hmin U (hUS.ssubset_of_ne h) (hne.mono (fam_anti hUS)) hU
    obtain ⟨U, hUS, L, L', hL, hL', hn, rfl⟩ := below hSC hne hx
    refine ⟨⟨L, L', hL, hL', hn, (least hUS (excl hL hL')).symm⟩, ?_⟩
    rintro _ ⟨N, N', hN, hN', -, rfl⟩ hNS
    exact (least hNS (excl hN hN')).ge
  · rintro ⟨⟨L, L', hL, hL', hn, rfl⟩, hmin⟩
    refine ⟨Set.union_subset hL.1 hL'.1, hn, excl hL hL', fun T hT hne hx => ?_⟩
    obtain ⟨U, hUT, hU⟩ := below (hT.subset.trans (Set.union_subset hL.1 hL'.1)) hne hx
    exact hT.not_subset ((hmin hU (hUT.trans hT.subset)).trans hUT)

theorem union_support_not_label :
    let prem : Bool → Bool → Prop := fun p m => m = p
    (∀ b, IsLabel Set.univ prem id {!b} Set.univ {b}) ∧
      IsSupport Set.univ prem id ({false} ∪ {true}) Set.univ Set.univ ∧
      ∀ S, ¬ IsLabel Set.univ prem id ({false} ∪ {true}) Set.univ S := by
  intro prem
  have hu : ({false} ∪ {true} : Set Bool) = Set.univ := by ext b; cases b <;> simp
  have hs (b : Bool) : b ∈ fam Set.univ prem {b} := ⟨trivial, by rintro _ rfl; rfl⟩
  rw [hu]
  refine ⟨fun b => ⟨Set.subset_univ _, ⟨b, hs b⟩, ?_, fun T hT _ h => ?_⟩, ⟨subset_rfl, ?_, fun T hT h => ?_⟩, ?_⟩
  · rintro m ⟨-, hm⟩ h
    have := hm b rfl
    cases b <;> simp_all [prem]
  · obtain rfl := Set.ssubset_singleton_iff.1 hT
    exact h (!b) ⟨trivial, by simp⟩ rfl
  · rintro m ⟨-, hm⟩ -
    simpa using (hm true trivial).symm.trans (hm false trivial)
  · obtain ⟨b, -, hb⟩ := Set.exists_of_ssubset hT
    refine h (!b) ⟨trivial, fun p hp => ?_⟩ trivial
    have : p ≠ b := fun e => hb (e ▸ hp)
    cases p <;> cases b <;> simp_all [prem]
  · rintro S ⟨-, ⟨m, hm⟩, hx, -⟩
    exact hx m hm trivial

end Cascade.Answer.Coarse

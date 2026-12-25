import CascadeMemory.Withdrawal.FollowUps.Referent
import CascadeMemory.Withdrawal.Infinite
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.WithBot

/-!
# Follow-ups and supports on an infinite catalogue

A follow-up's Yes survives each withdrawal exactly when some support avoids it, for all withdrawals together, if and
only if every part of the catalogue that gives Yes contains a support.  The No of `φ` is the Yes of its negation, and
interchangeability has its support form where all four families are complete
(`interch_iff_supports_of_minComplete`).  On an infinite catalogue the support forms can fail for Yes, for No and for
interchangeability of replies, even when every family of situations left is nonempty.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.FollowUps.Referent

open Cascade.Support

theorem yes_iff_support_iff_minComplete {M P : Type} {base : Set M} {prem : P → M → Prop} {C : Set P}
    {φ : M → Prop} :
    (∀ Y, (verdict φ (fam base prem (C \ Y))).1 ↔ ∃ S, IsSupport base prem φ {False} C S ∧ Disjoint S Y) ↔
      MinComplete (Excluding base prem φ {False}) C := by
  have e (S : Set P) := yes_iff_excludes base prem (fun _ : Unit => φ) () S
  simp only [e]
  exact ⟨fun h => (excluding_minComplete_iff C).2 fun Y => (h Y).1, exclusion_survives_iff⟩

theorem support_forms_fail_infinite :
    let prem : ℕ → WithTop ℕ → Prop := fun n m => n ≤ m
    let Q : Bool → WithTop ℕ → Prop := fun a m => m = ⊤ ↔ a = true
    (∀ S, (fam Set.univ prem S).Nonempty) ∧
      (verdict (Q true) (fam Set.univ prem Set.univ)).1 ∧ (verdict (Q false) (fam Set.univ prem Set.univ)).2 ∧
      (∀ a S, ¬ IsSupport Set.univ prem (Q a) {False} Set.univ S ∧
        ¬ IsSupport Set.univ prem (fun m => ¬ Q a m) {False} Set.univ S) ∧
      ¬ Interch Set.univ prem Set.univ Q true false := by
  intro prem Q
  have top (S : Set ℕ) : ⊤ ∈ fam Set.univ prem S := ⟨trivial, fun _ _ => le_top⟩
  have inf (S : Set ℕ) : S ∈ Excluding Set.univ prem (Q true) {False} ↔ S ∈ infSets := by
    refine ⟨fun h hS => ?_, fun h m hm hX => ?_⟩
    · obtain ⟨N, hN⟩ := Set.Finite.bddAbove hS
      exact h N ⟨trivial, fun n hn => WithTop.coe_le_coe.2 (hN hn)⟩ (by simp [Q])
    · induction m with
      | top => simp [Q] at hX
      | coe k => exact h ((Set.finite_Iic k).subset fun n hn => WithTop.coe_le_coe.1 (hm.2 n hn))
  have none (S : Set ℕ) : ¬ IsSupport Set.univ prem (Q true) {False} Set.univ S := fun h =>
    not_isGround_infSets S ⟨(inf S).1 h.2.1, fun T hT k => h.2.2 T hT ((inf T).2 k)⟩
  have never (S : Set ℕ) : ¬ IsSupport Set.univ prem (Q false) {False} Set.univ S := fun h =>
    h.2.1 ⊤ (top S) (by simp [Q])
  have neg (a : Bool) : (fun m => ¬ Q a m) = Q !a := by
    funext m; cases a <;> simp [Q]
  have yes : (verdict (Q true) (fam Set.univ prem Set.univ)).1 :=
    (yes_iff_excludes Set.univ prem Q true _).2 ((inf _).2 Set.infinite_univ)
  refine ⟨fun S => ⟨⊤, top S⟩, yes, fun m hm h => ?_, fun a S => ?_, fun h => ?_⟩
  · simp [Q, yes m hm] at h
  · rw [neg]; cases a <;> simp [none, never]
  · have := (congrArg Prod.fst (h _ subset_rfl)).mp yes ⊤ (top _)
    simp [Q] at this

end Cascade.Withdrawal.FollowUps.Referent

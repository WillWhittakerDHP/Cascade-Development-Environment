import CascadeMemory.Inquiry.DisturbingTests.LoweredLevels
import CascadeMemory.Organization.Occupancy.LosingLinks
import Mathlib.Order.UpperLower.Principal

/-!
# Losing links as lowering a level

Tests after which only the links in effect in their own state remain lower a level in the sense of `lowering`.  The
level is the upper set of the states at or above one that was imposed, with more states lower down, and a test reads
the organization with the links that are in effect in all of them (`run_losing_eq_run_lowering`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.LosingLinks

open Reference (Key)
open Inquiry.DisturbingTests.AdaptivePlans Inquiry.DisturbingTests.AdaptivePlans.Model

variable {I ε : Type}

theorem run_losing_eq_run_lowering [Preorder I] {st : ε → I} {key : ε → Key} {b : ℕ}
    (t : Tree ε Prop) {x : Links I × ℕ}
    (hx : x ∈ family I {b}) :
    (losing st key).run t x =
      (lowering (fun e => UpperSet.Ici (st e)) fun e (l : WithTop (UpperSet I)) (x : Links I × ℕ) =>
        (inEffect x.1.org {a | ∀ i ∈ l.untopD ⊤, a ∈ x.1.on i}).holds (key e) x.2).run t (⊤, x) := by
  obtain ⟨⟨O, on⟩, c⟩ := x
  have hm : Monotone on := hx.2.1
  suffices ∀ (l : WithTop (UpperSet I)) (on' : I → _), (∀ i, on' i = {a | a ∈ on i ∧ ∀ k ∈ l.untopD ⊤, a ∈ on k}) →
      (losing st key).run t (⟨O, on'⟩, c) = (lowering (fun e => UpperSet.Ici (st e))
        fun e (l : WithTop (UpperSet I)) (x : Links I × ℕ) =>
        (inEffect x.1.org {a | ∀ i ∈ l.untopD ⊤, a ∈ x.1.on i}).holds (key e) x.2).run t (l, (⟨O, on⟩, c)) from
    this ⊤ on fun i => by ext a; simp
  induction t with
  | done => exact fun _ _ _ => rfl
  | ask e k ih =>
    intro l on' h
    have mem (a) (P : Prop) : (P ∧ ∀ k ∈ (l ⊓ (UpperSet.Ici (st e) : UpperSet I)).untopD ⊤, a ∈ on k) ↔
        P ∧ a ∈ on (st e) ∧ ∀ k ∈ l.untopD ⊤, a ∈ on k := by
      refine and_congr_right fun _ => ?_
      cases l with
      | top => simpa using ⟨fun h => h _ le_rfl, fun h k hk => hm hk h⟩
      | coe l =>
        rw [← WithTop.coe_inf]
        simp only [WithTop.untopD_coe, UpperSet.mem_inf_iff, UpperSet.mem_Ici_iff]
        exact ⟨fun h => ⟨h _ (.inr le_rfl), fun k hk => h k (.inl hk)⟩, fun h k hk => hk.elim (h.2 k) fun hk =>
          hm hk h.1⟩
    have hs : on' (st e) = {a | ∀ k ∈ (l ⊓ (UpperSet.Ici (st e) : UpperSet I)).untopD ⊤, a ∈ on k} := by
      rw [h]; ext a; simpa using (mem a True).symm
    have hr : (losing st key).read e (⟨O, on'⟩, c) =
        (inEffect O {a | ∀ k ∈ (l ⊓ (UpperSet.Ici (st e) : UpperSet I)).untopD ⊤, a ∈ on k}).holds (key e) c :=
      congrArg (fun S => (inEffect O S).holds (key e) c) hs
    simp only [Model.run, hr]
    refine congrArg _ (ih _ _ _ fun i => ?_)
    ext a
    refine Iff.trans ?_ (mem a _).symm
    change (a ∈ on' i ∧ (True → a ∈ on' (st e))) ↔ _
    rw [h, h]
    simp only [Set.mem_ofPred_eq, true_implies]
    tauto

end Cascade.Organization.Occupancy.LosingLinks

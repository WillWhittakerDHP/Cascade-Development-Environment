import CascadeMemory.Organization.Correspondence.RouteCompleteness
import CascadeMemory.Excursion.Confinement.ConfinedRoutes

/-!
# Lifted steps when some bearers carry no label

A bearer route may pass through bearers without a label, where no lifted step records it.  Such passages are the
excursions `Exc` from the labelled bearers: a step, then further steps while the bearer reached has no label. Lifted
as steps between labels, they account for every nonempty bearer route between labelled bearers.  So the lifted steps
of `R` alone account for all of them exactly when they account for the passages; with routes of length zero counted,
also labels sharing a bearer have to be joined.  Neither the lifted steps nor the steps between labelled bearers
decide this by themselves: both can be empty while a route passes through a bearer without a label, and both are empty
when there are no steps at all (`tc_lift_complete_not_determined`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Correspondence.ClosureLaw
open _root_.Organization.Incidence _root_.Organization.Correspondence Relation Cascade.Excursion.Confinement

variable {X G : Type} {I : X → G → Prop} {R : X → X → Prop}

theorem tc_transR_exc {g h : G} (r : transR I (TransGen R) g h) :
    TransGen (transR I (Exc {x | ∃ g, I x g} R)) g h := by
  obtain ⟨a, b, ha, hb, t⟩ := r
  obtain ⟨c, s, r⟩ := TransGen.head'_iff.1 t
  have e : Exc {x | ∃ g, I x g} R a c := ⟨c, s, .refl⟩
  clear s t
  induction r using ReflTransGen.head_induction_on generalizing a g with
  | refl => exact .single ⟨a, b, ha, hb, e⟩
  | @head c d s _ ih =>
    by_cases hc : ∃ g, I c g
    · obtain ⟨k, hk⟩ := hc
      exact .head ⟨a, c, ha, hk, e⟩ (ih c hk ⟨d, s, .refl⟩)
    · obtain ⟨z, h1, h2⟩ := e
      exact ih a ha ⟨z, h1, h2.tail ⟨hc, s⟩⟩

theorem tc_lift_complete_iff_exc :
    (∀ g h, transR I (TransGen R) g h → TransGen (transR I R) g h) ↔
      ∀ g h, transR I (Exc {x | ∃ g, I x g} R) g h → TransGen (transR I R) g h :=
  ⟨fun H g h ⟨a, b, ha, hb, _, s, r⟩ => H g h ⟨a, b, ha, hb, .head' s (ReflTransGen.mono (fun _ _ t => t.2) _ _ r)⟩,
    fun H _ _ r => TransGen.trans_induction_on (tc_transR_exc r) (H _ _) fun _ _ => TransGen.trans⟩

theorem rtc_lift_complete_iff_exc :
    (∀ g h, transR I (ReflTransGen R) g h → ReflTransGen (transR I R) g h) ↔
      (∀ g h, ShareM I g h → ReflTransGen (transR I R) g h) ∧
        ∀ g h, transR I (Exc {x | ∃ g, I x g} R) g h → ReflTransGen (transR I R) g h := by
  refine ⟨fun H => ⟨fun g h ⟨a, ha, hb⟩ => H g h ⟨a, a, ha, hb, .refl⟩,
    fun g h ⟨a, b, ha, hb, e⟩ => H g h ⟨a, b, ha, hb, e.reach⟩⟩, fun ⟨H, H'⟩ g h ⟨a, b, ha, hb, r⟩ => ?_⟩
  obtain rfl | r := reflTransGen_iff_eq_or_transGen.1 r
  · exact H g h ⟨_, ha, hb⟩
  · exact TransGen.trans_induction_on (tc_transR_exc ⟨a, b, ha, hb, r⟩) (H' _ _) fun _ _ => ReflTransGen.trans

theorem tc_lift_complete_not_determined : ∃ (I : Fin 3 → Bool → Prop) (R : Fin 3 → Fin 3 → Prop),
    (∀ a b, (∃ g, I a g) → (∃ g, I b g) → ¬ R a b) ∧ (∀ g h, ¬ transR I R g h) ∧
      ¬ (∀ g h, transR I (TransGen R) g h → TransGen (transR I R) g h) ∧
      ∀ g h, transR I (TransGen fun _ _ => False) g h → TransGen (transR I fun _ _ => False) g h := by
  have k : ∀ a b : Fin 3, (∃ g : Bool, (a = 0 ∧ g = false) ∨ (a = 2 ∧ g = true)) →
      (∃ g : Bool, (b = 0 ∧ g = false) ∨ (b = 2 ∧ g = true)) → ¬ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) := by decide
  have e : ∀ g h, ¬ transR (fun a g => (a = 0 ∧ g = false) ∨ (a = 2 ∧ g = true))
      (fun a b : Fin 3 => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) g h :=
    fun g h ⟨a, b, ha, hb, r⟩ => k a b ⟨g, ha⟩ ⟨h, hb⟩ r
  refine ⟨_, _, k, e, fun H => ?_, ?_⟩
  · obtain ⟨_, h, _⟩ := TransGen.head'_iff.1 (H false true ⟨0, 2, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩,
      .tail (.single (.inl ⟨rfl, rfl⟩)) (.inr ⟨rfl, rfl⟩)⟩)
    exact e _ _ h
  · rintro g h ⟨_, _, _, _, r⟩
    obtain ⟨_, h, _⟩ := TransGen.head'_iff.1 r
    exact h.elim

end Cascade.Organization.Correspondence.ClosureLaw

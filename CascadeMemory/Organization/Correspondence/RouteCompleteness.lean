import CascadeMemory.Organization.Correspondence.ClosureLaw

/-!
# When lifted steps account for every bearer route

Bearers carry labels by `I`, and a step between bearers lifts to a step between their labels.  If every target of a
step has a label, a bearer route changes label only at a step or at a bearer with both labels.  So, zero-length routes
included, every bearer route is matched by lifted steps exactly when any two labels sharing a bearer are joined by
lifted steps (`rtc_lift_complete_iff`).  For nonempty routes that condition is not necessary,
even when distinct labels have distinct bearers (`tc_lift_complete_not_joined`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Correspondence.ClosureLaw
open _root_.Organization.Incidence _root_.Organization.Correspondence Relation

variable {X G : Type} {I : X → G → Prop} {R : X → X → Prop}

theorem shareM_or_tc_of_rtc (hR : ∀ a b, R a b → ∃ g, I b g) {g h : G} :
    transR I (ReflTransGen R) g h → ShareM I g h ∨ TransGen (transR I R) g h := by
  rintro ⟨a, b, ha, hb, r⟩
  obtain rfl | r := reflTransGen_iff_eq_or_transGen.1 r
  · exact .inl ⟨_, ha, hb⟩
  · exact .inr (tc_transR_of_tc hR r ha hb)

theorem rtc_lift_complete_iff (hR : ∀ a b, R a b → ∃ g, I b g) :
    (∀ g h, transR I (ReflTransGen R) g h → ReflTransGen (transR I R) g h) ↔
      ∀ g h, ShareM I g h → ReflTransGen (transR I R) g h :=
  ⟨fun H g h ⟨a, ha, hb⟩ => H g h ⟨a, a, ha, hb, .refl⟩,
    fun H g h r => (shareM_or_tc_of_rtc hR r).elim (H g h) TransGen.to_reflTransGen⟩

theorem tc_lift_complete_not_joined : ∃ (I : Fin 2 → Bool → Prop) (R : Fin 2 → Fin 2 → Prop),
    Organization.Grain.Covers I ∧ Extensional I ∧
      (∀ g h, transR I (TransGen R) g h → TransGen (transR I R) g h) ∧
      ShareM I false true ∧ ¬ ReflTransGen (transR I R) false true := by
  refine ⟨fun x g => g = true ∨ x = 0, fun _ _ => False, fun _ => ⟨true, .inl rfl⟩, fun g h e => ?_, ?_,
    ⟨0, .inr rfl, .inl rfl⟩, fun h => ?_⟩
  · have e1 : (g = true ∨ (1 : Fin 2) = 0) ↔ (h = true ∨ (1 : Fin 2) = 0) := Set.ext_iff.1 e 1
    exact Bool.eq_iff_iff.2 (by simpa using e1)
  · rintro _ _ ⟨_, _, _, _, r⟩
    obtain ⟨_, h, _⟩ := TransGen.head'_iff.1 r
    exact h.elim
  · obtain h | ⟨_, ⟨_, _, _, _, h⟩, _⟩ := h.cases_head
    · exact Bool.false_ne_true h
    · exact h

end Cascade.Organization.Correspondence.ClosureLaw

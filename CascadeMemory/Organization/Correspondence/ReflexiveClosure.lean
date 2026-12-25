import CascadeMemory.Organization.Correspondence.RouteCompleteness

/-!
# The reflexive and transitive closure along a correspondence

`ReflTransGen (transR I R)` and `transR I (ReflTransGen R)` can each fail to contain the other.  They agree exactly when
the first contains the second, every label has a bearer, and the second is transitive (`rtc_lift_exact_iff`).  If every
target of a step has a label, the containment is that labels sharing a bearer are joined by lifted steps
(`rtc_lift_exact_iff_of_tgt`).

The containment of the first in the second alone does not give transitivity: with no steps it always holds when every
label has a bearer, and labels can overlap in a chain (`rtc_lift_sound_not_trans`).  Nor does it give closure exactness
for nonempty routes, since the ends of a route of lifted steps may share a bearer that no steps return to
(`rtc_lift_sound_not_tc`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Correspondence.ClosureLaw
open _root_.Organization.Incidence _root_.Organization.Correspondence Relation

variable {X G : Type} {I : X → G → Prop} {R : X → X → Prop}

theorem rtc_lift_sound (hI : ∀ g, ∃ x, I x g)
    (hT : ∀ g h k, transR I (ReflTransGen R) g h → transR I (ReflTransGen R) h k → transR I (ReflTransGen R) g k)
    {g h : G} (r : ReflTransGen (transR I R) g h) : transR I (ReflTransGen R) g h := by
  induction r with
  | refl => exact (hI g).elim fun x hx => ⟨x, x, hx, hx, .refl⟩
  | tail _ s ih => obtain ⟨a, b, ha, hb, s⟩ := s; exact hT _ _ _ ih ⟨a, b, ha, hb, .single s⟩

theorem rtc_lift_exact_iff :
    (∀ g h, ReflTransGen (transR I R) g h ↔ transR I (ReflTransGen R) g h) ↔
      (∀ g h, transR I (ReflTransGen R) g h → ReflTransGen (transR I R) g h) ∧ (∀ g, ∃ x, I x g) ∧
        ∀ g h k, transR I (ReflTransGen R) g h → transR I (ReflTransGen R) h k → transR I (ReflTransGen R) g k :=
  ⟨fun H => ⟨fun g h => (H g h).2, fun g => let ⟨x, _, hx, _⟩ := (H g g).1 .refl; ⟨x, hx⟩,
    fun g h k r s => (H g k).1 (((H g h).2 r).trans ((H h k).2 s))⟩,
    fun ⟨H, hI, hT⟩ g h => ⟨rtc_lift_sound hI hT, H g h⟩⟩

theorem rtc_lift_exact_iff_of_tgt (hR : ∀ a b, R a b → ∃ g, I b g) :
    (∀ g h, ReflTransGen (transR I R) g h ↔ transR I (ReflTransGen R) g h) ↔
      (∀ g h, ShareM I g h → ReflTransGen (transR I R) g h) ∧ (∀ g, ∃ x, I x g) ∧
        ∀ g h k, transR I (ReflTransGen R) g h → transR I (ReflTransGen R) h k → transR I (ReflTransGen R) g k := by
  rw [rtc_lift_exact_iff, rtc_lift_complete_iff hR]

theorem rtc_lift_sound_not_trans :
    let I : Fin 2 → Fin 3 → Prop := fun x g => g.val = x.val ∨ g.val = x.val + 1
    let R : Fin 2 → Fin 2 → Prop := fun _ _ => False
    (∀ g h, ReflTransGen (transR I R) g h → transR I (ReflTransGen R) g h) ∧
      transR I (ReflTransGen R) 0 1 ∧ transR I (ReflTransGen R) 1 2 ∧ ¬ transR I (ReflTransGen R) 0 2 := by
  intro I R
  refine ⟨fun g h r => ?_, ⟨0, 0, by decide, by decide, .refl⟩, ⟨1, 1, by decide, by decide, .refl⟩, ?_⟩
  · obtain rfl | ⟨_, ⟨_, _, _, _, r⟩, _⟩ := r.cases_head
    · obtain ⟨x, hx⟩ : ∃ x, I x g := (by decide : ∀ g, ∃ x, I x g) g
      exact ⟨x, x, hx, hx, .refl⟩
    · exact r.elim
  · rintro ⟨a, b, ha, hb, r⟩
    obtain rfl | ⟨_, r, _⟩ := r.cases_head
    · exact (by decide : ∀ a, I a 0 → ¬ I a 2) a ha hb
    · exact r

theorem rtc_lift_sound_not_tc :
    let I : Fin 3 → Fin 3 → Prop := fun x g => (x = 0 ↔ g ≠ 0)
    let R : Fin 3 → Fin 3 → Prop := fun x y => (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 2)
    (∀ g h, ReflTransGen (transR I R) g h → transR I (ReflTransGen R) g h) ∧
      TransGen (transR I R) 1 2 ∧ ¬ transR I (TransGen R) 1 2 := by
  intro I R
  have h10 : ReflTransGen R 1 0 := .single (by decide)
  have h02 : ReflTransGen R 0 2 := .single (by decide)
  refine ⟨fun g h _ => ?_, .tail (b := 0) (.single ⟨0, 2, by decide, by decide, by decide⟩)
    ⟨1, 0, by decide, by decide, by decide⟩, ?_⟩
  · by_cases hg : g = 0 <;> by_cases hh : h = 0
    · exact ⟨1, 1, by simp [I, hg], by simp [I, hh], .refl⟩
    · exact ⟨1, 0, by simp [I, hg], by simp [I, hh], h10⟩
    · exact ⟨0, 2, by simp [I, hg], by simp [I, hh], h02⟩
    · exact ⟨0, 0, by simp [I, hg], by simp [I, hh], .refl⟩
  · rintro ⟨a, b, ha, hb, r⟩
    obtain rfl : a = 0 := (by decide : ∀ a, I a 1 → a = 0) a ha
    obtain rfl : b = 0 := (by decide : ∀ b, I b 2 → b = 0) b hb
    obtain ⟨c, h, r⟩ := TransGen.head'_iff.1 r
    obtain rfl : c = 2 := (by decide : ∀ c, R 0 c → c = 2) c h
    obtain h | ⟨c, h, -⟩ := r.cases_head
    · exact absurd h (by decide)
    · exact (by decide : ∀ c, ¬ R 2 c) c h

end Cascade.Organization.Correspondence.ClosureLaw

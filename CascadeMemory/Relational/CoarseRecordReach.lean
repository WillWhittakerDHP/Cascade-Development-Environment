import Cascade.Relational

/-!
# When the relation between classes determines reach between classes

The image of a step relation along a map determines, for all step relations at once, which classes are joined by a path
of members exactly when the map is injective or takes at most two values (`push_determines_reach_iff`).
-/

set_option autoImplicit false

namespace Cascade.Relational

open Relation

variable {X Y : Type} {r : X → Y}

theorem push_rtc_of_two_labels (h2 : ∀ a b c, r a = r b ∨ r a = r c ∨ r b = r c) {R : X → X → Prop} {y z : Y} :
    push r (ReflTransGen R) y z ↔ (y = z ∧ y ∈ Set.range r) ∨ push r R y z := by
  constructor
  · rintro ⟨a, b, rfl, rfl, h⟩
    by_cases e : r a = r b
    · exact .inl ⟨e, a, rfl⟩
    refine .inr ?_
    induction h with
    | refl => exact (e rfl).elim
    | @tail c d _ hcd ih =>
      by_cases hc : r a = r c
      · exact ⟨c, d, hc.symm, rfl, hcd⟩
      · exact ((h2 a c d).resolve_left hc).resolve_left e ▸ ih hc
  · rintro (⟨rfl, a, rfl⟩ | ⟨a, b, rfl, rfl, h⟩)
    · exact ⟨a, a, rfl, rfl, .refl⟩
    · exact ⟨a, b, rfl, rfl, .single h⟩

theorem push_determines_reach_iff :
    (∀ R R' : X → X → Prop, push r R = push r R' → push r (ReflTransGen R) = push r (ReflTransGen R')) ↔
      Function.Injective r ∨ ∀ a b c, r a = r b ∨ r a = r c ∨ r b = r c := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨hi, hc⟩ := hn
    simp only [Function.Injective, not_forall] at hi
    obtain ⟨p, q, hpq, hne⟩ := hi
    obtain ⟨a, c, hac, ha, hc⟩ : ∃ a c, r a ≠ r c ∧ r a ≠ r p ∧ r c ≠ r p := by
      obtain ⟨a, b, c, hab, hac, hbc⟩ := hc
      by_cases ha : r a = r p
      · exact ⟨b, c, hbc, ha ▸ hab.symm, ha ▸ hac.symm⟩
      by_cases hb : r b = r p
      · exact ⟨a, c, hac, ha, hb ▸ hbc.symm⟩
      · exact ⟨a, b, hab, ha, hb⟩
    let R (s x y : X) : Prop := x = a ∧ y = p ∨ x = s ∧ y = c
    have e : push r (R p) = push r (R q) := by
      ext y z
      constructor
      · rintro ⟨_, _, rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        exacts [⟨_, _, rfl, rfl, .inl ⟨rfl, rfl⟩⟩, ⟨q, _, hpq.symm, rfl, .inr ⟨rfl, rfl⟩⟩]
      · rintro ⟨_, _, rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        exacts [⟨_, _, rfl, rfl, .inl ⟨rfl, rfl⟩⟩, ⟨p, _, hpq, rfl, .inr ⟨rfl, rfl⟩⟩]
    have hp : push r (ReflTransGen (R p)) (r a) (r c) :=
      ⟨a, c, rfl, rfl, .tail (.single (.inl ⟨rfl, rfl⟩)) (.inr ⟨rfl, rfl⟩)⟩
    rw [h _ _ e] at hp
    obtain ⟨x, y, hx, hy, hxy⟩ := hp
    have key : ∀ w, ReflTransGen (R q) x w → r w = r a ∨ w = p := by
      intro w hw
      induction hw with
      | refl => exact .inl hx
      | tail _ hs ih =>
        rcases hs with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr rfl
        · exact (ih.elim (fun h => ha (h.symm.trans hpq.symm)) (fun h => hne h.symm)).elim
    rcases key y hxy with h | rfl
    exacts [hac (h.symm.trans hy), hc hy.symm]
  · rintro (hi | h2) R R' h
    · have : R = R' := by
        ext a b
        have key (S : X → X → Prop) : push r S (r a) (r b) ↔ S a b :=
          ⟨fun ⟨_, _, h1, h2, h⟩ => hi h1 ▸ hi h2 ▸ h, fun h => ⟨a, b, rfl, rfl, h⟩⟩
        rw [← key R, h, key]
      rw [this]
    · ext y z
      rw [push_rtc_of_two_labels h2, push_rtc_of_two_labels h2, h]

end Cascade.Relational

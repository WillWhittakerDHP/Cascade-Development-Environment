import CascadeMemory.Organization.Correspondence.CoParticipation
import CascadeMemory.Organization.Occupancy.SharedPlaces

/-!
# When a correspondence behaves like a map

* Over a covering correspondence, the exchange law for composites is middle exchange through one map, whatever the two
  relations, exactly when co-participation is transitive (`exists_middleExchange_iff_trans`).  The map is then one
  whose kernel is co-participation (`shareW_eq_ker_iff`); such a kernel already forces covering.
* A correspondence that covers and gives no coarse element two fine partners is the converse of a partial map from
  coarse to fine, onto the fine carrier (`covers_and_unique_iff`).  Among nonempty
  correspondences these are the ones exact for all composites (`Composites.all_composites_iff_of_incident`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Correspondence.CoParticipation
open Cascade.Relational _root_.Organization.Incidence _root_.Organization.Correspondence

variable {A B : Type} {C : A → B → Prop}

theorem shareW_eq_ker_iff {ν : Type} {h : A → ν} :
    ShareW C = ker h ↔ Organization.Grain.Covers C ∧ ∀ R R' : A → A → Prop,
      (∀ x z, comp (transR C R) (transR C R') x z → transR C (fun a c => comp R R' a c) x z) ↔
        MiddleExchange (LeftF C R) h (RightF C R') := by
  refine ⟨fun hk => ⟨fun a => cov_left (hk ▸ rfl : ShareW C a a), fun _ _ => exact_iff_middleExchange hk⟩, ?_⟩
  rintro ⟨hc, H⟩
  ext b b'
  by_cases hb : b = b'
  · subst hb; exact ⟨fun _ => rfl, fun _ => shareW_refl (hc b)⟩
  have H := not_congr ((H (fun _ v => v = b) (fun v _ => v = b')).trans middleExchange_iff_via)
  obtain ⟨x, hx⟩ := hc b
  obtain ⟨z, hz⟩ := hc b'
  constructor
  · rintro ⟨y, hy, hy'⟩
    by_contra hne
    refine H.1 (fun h => ?_) ?_
    · obtain ⟨_, _, _, _, _, e, e'⟩ := h x z ⟨y, ⟨b, b, hx, hy, rfl⟩, b', b', hy', hz, rfl⟩
      exact hb (e.symm.trans e')
    · rintro _ _ ⟨_, ⟨_, ⟨_, _, rfl⟩, e⟩, _, rfl, _⟩
      exact (hne e).elim
  · intro e
    by_contra hne
    refine H.2 (fun h => ?_) ?_
    · obtain ⟨_, ⟨_, _, e⟩, _, e', _⟩ := h x z ⟨b', ⟨b, ⟨b, hx, rfl⟩, e⟩, b', rfl, hz⟩
      exact hb (e.symm.trans e')
    · rintro _ _ ⟨y, ⟨_, _, _, h1, rfl⟩, _, _, h2, _, rfl⟩
      exact (hne ⟨y, h1, h2⟩).elim

theorem exists_middleExchange_iff_trans (hc : Organization.Grain.Covers C) :
    (∃ (ν : Type) (h : A → ν), ∀ R R' : A → A → Prop,
      (∀ x z, comp (transR C R) (transR C R') x z → transR C (fun a c => comp R R' a c) x z) ↔
        MiddleExchange (LeftF C R) h (RightF C R')) ↔ Trans' (ShareW C) := by
  simp only [← shareW_eq_ker_iff_trans hc, shareW_eq_ker_iff, hc, true_and]

theorem covers_and_unique_iff :
    (Organization.Grain.Covers C ∧ ∀ (x : B) (a b : A), C a x → C b x → a = b) ↔
      ∃ g : B → Option A, (∀ a x, C a x ↔ g x = some a) ∧ ∀ a, ∃ x, g x = some a := by
  rw [and_comm, show (∀ (x : B) (a b : A), C a x → C b x → a = b) ↔ _ from
    ⟨fun h a b x => h x a b, fun h x a b => h a b x⟩, ← Occupancy.SharedPlaces.exists_place_iff, ← exists_and_right]
  exact exists_congr fun g => and_congr_right fun h => forall_congr' fun a => exists_congr (h a)

end Cascade.Organization.Correspondence.CoParticipation

import CascadeMemory.Organization.Correspondence.ClosureExactness
import CascadeMemory.Excursion.Confinement.ConfinedRoutes

/-!
# Closure exactness without covering, on part of the carrier, and against zoom

* With no covering hypothesis, closure exactness is an exchange through co-participation (`tc_exact_iff_zigzag`).
  Its left factor is not `TransGen R` but the fine routes that may pass, between two steps, from an element to one
  that co-participates with it; these are the coarse routes read below.
* `tc_le_on_iff` decides closure exactness between the points of a region only: the steps are then the excursions
  from the region, and only prefixes that already lift need extending.  At `U = Set.univ` an excursion is a step.
* The local condition of the every-pair `TransGen` lift (`zoom_corr_tc_iff`) implies closure exactness, not
  conversely.
* For regions, internal connectedness and the back condition of membership are independent.
-/

set_option autoImplicit false

namespace Cascade.Organization.Correspondence.ClosureExactness
open Cascade.Relational _root_.Organization.Incidence _root_.Organization.Correspondence ClosureLaw
open Relation Cascade.Excursion.Confinement Cascade.Organization.Correspondence.CoParticipation

section
variable {A B : Type} {C : A → B → Prop} {R : A → A → Prop}

theorem transR_zigzag (x z : B) :
    transR C (comp (ReflTransGen (comp R (ShareW C))) R) x z ↔ TransGen (transR C R) x z := by
  constructor
  · rintro ⟨a, c, ha, hc, b, hab, hr⟩
    induction hab using ReflTransGen.head_induction_on generalizing x with
    | refl => exact .single ⟨b, c, ha, hc, hr⟩
    | head h _ ih =>
      obtain ⟨d, hd, y, hy, hy'⟩ := h
      exact .head ⟨_, d, ha, hy, hd⟩ (ih _ hy')
  · intro h
    induction h with
    | single h => obtain ⟨a, c, ha, hc, r⟩ := h; exact ⟨a, c, ha, hc, a, .refl, r⟩
    | tail _ h ih =>
      obtain ⟨a, b, ha, hb, d, hd, r⟩ := ih
      obtain ⟨b', c, hb', hc, r'⟩ := h
      exact ⟨a, c, ha, hc, b', hd.tail ⟨b, r, _, hb, hb'⟩, r'⟩

theorem tc_exact_iff_zigzag :
    (∀ x z, TransGen (transR C R) x z → transR C (TransGen R) x z) ↔
      ExchangeVia (LeftF C (comp (ReflTransGen (comp R (ShareW C))) R)) (ShareW C) (RightF C R)
        (transR C (TransGen R)) := by
  rw [exch_iff_comp]
  constructor
  · rintro h x z ⟨y, h1, h2⟩; exact h x z (((transR_zigzag x y).1 h1).tail h2)
  · intro h x z hxz
    cases hxz with
    | single h => obtain ⟨a, c, ha, hc, r⟩ := h; exact ⟨a, c, ha, hc, .single r⟩
    | tail h1 h2 => exact h x z ⟨_, (transR_zigzag _ _).2 h1, h2⟩

theorem tc_exact_of_restrict (h : ∀ x z, TransGen (transR C R) x z → transR C (TransGen (Rc C R)) x z)
    (x z : B) (hxz : TransGen (transR C R) x z) : transR C (TransGen R) x z :=
  let ⟨a, c, ha, hc, r⟩ := h x z hxz
  ⟨a, c, ha, hc, TransGen.mono (fun _ _ h => h.1) _ _ r⟩

theorem tc_le_on_iff {U : Set B} {S T : B → B → Prop} :
    (∀ x ∈ U, ∀ z ∈ U, TransGen S x z → T x z) ↔
      (∀ x ∈ U, ∀ z ∈ U, Exc U S x z → T x z) ∧
        ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, TransGen S x y → T x y → Exc U S y z → T x z := by
  have exc {a b} (h : Exc U S a b) : TransGen S a b :=
    let ⟨_, h1, h2⟩ := h; .head' h1 (ReflTransGen.mono (fun _ _ h => h.2) _ _ h2)
  refine ⟨fun h => ⟨fun x hx z hz e => h x hx z hz (exc e),
    fun x hx y _ z hz h1 _ e => h x hx z hz (h1.trans (exc e))⟩, fun ⟨h1, h2⟩ x hx z hz h => ?_⟩
  have key : Exc U S x z ∨ ∃ y ∈ U, TransGen S x y ∧ T x y ∧ Exc U S y z := by
    clear hz
    induction h with
    | single h => exact .inl ⟨_, h, .refl⟩
    | @tail p q hp hpq ih =>
      by_cases hpU : p ∈ U
      · refine .inr ⟨p, hpU, hp, ?_, q, hpq, .refl⟩
        rcases ih with e | ⟨y, hy, h3, h4, e⟩
        · exact h1 x hx p hpU e
        · exact h2 x hx y hy p hpU h3 h4 e
      · have ext {a} : Exc U S a p → Exc U S a q := fun ⟨w, h3, h4⟩ => ⟨w, h3, h4.tail ⟨hpU, hpq⟩⟩
        exact ih.imp ext fun ⟨y, hy, h3, h4, e⟩ => ⟨y, hy, h3, h4, ext e⟩
  rcases key with e | ⟨y, hy, h3, h4, e⟩
  · exact h1 x hx z hz e
  · exact h2 x hx y hy z hz h3 h4 e

theorem tc_exact_of_zoom_local (h : ∀ u v, comp (comp (ShareW C) R) (ShareW C) u v → TransGen R u v)
    (x z : B) (hxz : TransGen (transR C R) x z) : transR C (TransGen R) x z := by
  obtain ⟨a, c, ha, hc, -⟩ := (transR_zigzag x z).2 hxz
  exact ⟨a, c, ha, hc, zoom_corr_tc_iff.2 h a c x z ha hc hxz⟩

end

theorem Examples.NotCBack.not_zoom_local :
    ¬ ∀ u v, comp (comp (ShareW C) R) (ShareW C) u v → TransGen R u v := by
  intro h
  have hs : ShareW C .b .b' := ⟨.y, by simp [C], by simp [C]⟩
  have ht : ShareW C .c .c := ⟨.z, by simp [C], by simp [C]⟩
  obtain ⟨d, hd, -⟩ := TransGen.head'_iff.1 (h _ _ ⟨_, ⟨_, hs, by simp [R]⟩, ht⟩)
  simp [R] at hd

/-! ## Regions -/

open _root_.Organization.Lift

theorem connected_cback_independent : ∃ 𝒱 : Set (Set (Fin 3)), Organization.Grain.Covers (mem 𝒱) ∧
    (∃ R, Connected 𝒱 R ∧ ¬ CBack (mem 𝒱) R) ∧
    ∃ R, CBack (mem 𝒱) R ∧ (∃ U W, TransGen (onRegions 𝒱 R) U W) ∧
      (∀ U W, TransGen (onRegions 𝒱 R) U W → All (TransGen R) U W) ∧ ¬ Connected 𝒱 R := by
  have share : ∀ a b : Fin 3, ShareW (mem {{0, 1}, {2}}) a b → (a = 2 ↔ b = 2) := by
    rintro a b ⟨_, ⟨ha, rfl | rfl⟩, hb, -⟩
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
    · rw [Set.mem_singleton_iff.1 ha, Set.mem_singleton_iff.1 hb]
  refine ⟨{{0, 1}, {2}}, fun a => ?_, ⟨fun a b => (a, b) ∈ [(0, 1), (1, 0), (1, 2)], ?_, fun h => ?_⟩,
    fun a b => a ≠ 2 ∧ b = 2, ?_, ⟨{0, 1}, {2}, .single ?_⟩, ?_, fun h => ?_⟩
  · by_cases h : a = 2
    · exact ⟨{2}, h, by simp⟩
    · exact ⟨{0, 1}, by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega, by simp⟩
  · rintro _ (rfl | rfl) x hx y hy
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact .refl | exact .single (by decide)
    · rw [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy]
  · obtain ⟨c, h1, h2, -⟩ := h 0 1 2 {2} ⟨{0, 1}, by simp [mem], by simp [mem]⟩ (by decide) (by simp [mem])
    rw [Set.mem_singleton_iff.1 h2] at h1
    revert h1; decide
  · rintro b b' c z hs ⟨h1, h2⟩ hz
    exact ⟨c, ⟨fun h => h1 ((share _ _ hs).1 h), h2⟩, hz⟩
  · exact ⟨by simp, by simp, 0, by simp, 2, by simp, by decide, rfl⟩
  · intro U W h a ha c hc
    refine (zoom_corr_tc_iff (C := mem {{0, 1}, {2}})).2 ?_ a c U W ⟨ha, src_mem h⟩ ⟨hc, tgt_mem h⟩
      (by rwa [transR_mem])
    rintro u v ⟨q, ⟨p, h1, h2, h3⟩, h4⟩
    exact .single ⟨fun h => h2 ((share _ _ h1).1 h), (share _ _ h4).1 h3⟩
  · rcases (h {0, 1} (by simp) 0 (by simp) 1 (by simp)).cases_tail with h | ⟨_, -, -, h⟩ <;>
      exact absurd h (by decide)

end Cascade.Organization.Correspondence.ClosureExactness

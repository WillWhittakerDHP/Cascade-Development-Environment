import CascadeMemory.Organization.ElementField.FieldFormula
import Cascade.Substitution

/-!
# Indispensability of a perspective over sets that need not be products

A value is a pair: what the remaining perspectives say (`V₁`, which may itself be a tuple) and what the deleted
one says (`V₂`).  After the deletion a record `R₁` and sets `B₁` on `V₁` remain, each implied by what was
there.  If the full family is nonempty, a fact it entails which forces every first coordinate into the projection
of its bearer's set leaves exactly the licensed reach set of the projections under `R₁`, whatever `B₁` is
(`field_eq_projected_reach`).  If moreover the grammar contains the fact "every first coordinate lies in the
projection of its bearer's set", the deleted perspective is indispensable iff the licensed reach set of the
projections under `R₁` has two points, whatever `B₁` is (`indispensable_iff_projected_reach`).

For products of nonempty sets `A₁ x ×ˢ A₂ x` the projections are the `A₁ x`.  With `B₁ = A₁` and a nonempty full family
every entailed fact then leaves the field `Lic ∩ F₁` (the same theorem), `F₁` the reach set of `A₁` under `R₁`; so a
grammar containing that fact can replace the deleted perspective iff `Lic ∩ F₁` is one point.

If instead all the sets are deleted, the licence and a record `R'` implied by `R` are kept, and the full family
determines the answer, a grammar of facts about any view can replace the sets iff it has an entailed fact which forces
every licensed bearer whose value meets `R'` into the reach set of `A` under `R` (`replaceable_iff_forces_reach`).
-/

set_option autoImplicit false

namespace Cascade.Organization.ElementField.PerspectiveDeletion
open Cascade.Answer Cascade.Substitution

variable {X V₁ V₂ : Type} {A : X → Set (V₁ × V₂)} {Lic : X → Prop} {R : V₁ × V₂ → Prop} {R₁ : V₁ → Prop}
  {B₁ : X → Set V₁}

theorem projected_reach_subset_field (hB : ∀ x, Prod.fst '' A x ⊆ B₁ x) (hR : ∀ a, R a → R₁ a.1)
    (hne : (elementFamily A Lic R).Nonempty) {φ : (X → V₁) → Prop}
    (hφ : ∀ p ∈ elementFamily A Lic R, φ fun x => (p.2 x).1) :
    {x | Lic x ∧ x ∈ reachSet (fun x => Prod.fst '' A x) R₁} ⊆
      Field (withFact (elementFamily (V := V₁ × V₂) (fun x => Prod.fst ⁻¹' B₁ x) Lic fun a => R₁ a.1)
        (fun p x => (p.2 x).1) φ) Prod.fst := by
  classical
  obtain ⟨⟨l, u⟩, hl, hr, hu⟩ := hne
  rintro x ⟨hx, _, ⟨a, ha, rfl⟩, hra⟩
  by_cases e : l = x
  · subst e
    exact ⟨(l, u), ⟨⟨hl, hR _ hr, fun y => hB y ⟨_, hu y, rfl⟩⟩, hφ (l, u) ⟨hl, hr, hu⟩⟩, rfl⟩
  · have hu' : ∀ y, Function.update u x a y ∈ A y := fun y => by
      by_cases h : y = x
      · subst h; simpa using ha
      · simpa [h] using hu y
    refine ⟨(x, Function.update u x a), ⟨⟨hx, by simpa using hra, fun y => hB y ⟨_, hu' y, rfl⟩⟩, ?_⟩, rfl⟩
    exact hφ (l, Function.update u x a) ⟨hl, by simpa [e] using hr, hu'⟩

theorem field_eq_projected_reach (hB : ∀ x, Prod.fst '' A x ⊆ B₁ x) (hR : ∀ a, R a → R₁ a.1)
    (hne : (elementFamily A Lic R).Nonempty) {φ : (X → V₁) → Prop}
    (hφ : ∀ p ∈ elementFamily A Lic R, φ fun x => (p.2 x).1)
    (hw : ∀ w, (∀ x, w x ∈ B₁ x) → φ w → ∀ x, w x ∈ Prod.fst '' A x) :
    Field (withFact (elementFamily (V := V₁ × V₂) (fun x => Prod.fst ⁻¹' B₁ x) Lic fun a => R₁ a.1)
        (fun p x => (p.2 x).1) φ) Prod.fst =
      {x | Lic x ∧ x ∈ reachSet (fun x => Prod.fst '' A x) R₁} := by
  refine Set.Subset.antisymm ?_ (projected_reach_subset_field hB hR hne hφ)
  rintro _ ⟨s, ⟨⟨hl, hr, hs⟩, hf⟩, rfl⟩
  exact ⟨hl, _, hw _ hs hf s.1, hr⟩

theorem indispensable_iff_projected_reach (hB : ∀ x, Prod.fst '' A x ⊆ B₁ x) (hR : ∀ a, R a → R₁ a.1)
    (hne : (elementFamily A Lic R).Nonempty) {G : Set ((X → V₁) → Prop)}
    (hG : (fun w => ∀ x, w x ∈ Prod.fst '' A x) ∈ G) :
    Indispensable G (elementFamily A Lic R) (elementFamily (fun x => Prod.fst ⁻¹' B₁ x) Lic fun a => R₁ a.1)
        (fun p x => (p.2 x).1) Prod.fst ↔
      {x | Lic x ∧ x ∈ reachSet (fun x => Prod.fst '' A x) R₁}.Nontrivial := by
  have hsub : elementFamily A Lic R ⊆ elementFamily (fun x => Prod.fst ⁻¹' B₁ x) Lic fun a => R₁ a.1 :=
    fun p hp => ⟨hp.1, hR _ hp.2.1, fun x => hB x ⟨_, hp.2.2 x, rfl⟩⟩
  constructor
  · rintro ⟨-, -, h⟩
    by_contra hn
    have hφ : ∀ p ∈ elementFamily A Lic R, ∀ x, (p.2 x).1 ∈ Prod.fst '' A x := fun p hp x => ⟨_, hp.2.2 x, rfl⟩
    have hs := Set.not_nontrivial_iff.1 hn
    rw [← field_eq_projected_reach hB hR hne hφ fun _ _ h => h] at hs
    obtain ⟨p, hp⟩ := hne
    exact h ⟨_, ⟨hG, hφ⟩, p.1, ⟨p, hsub hp, hφ p hp⟩, fun s hs' =>
      hs ⟨s, hs', rfl⟩ ⟨p, ⟨hsub hp, hφ p hp⟩, rfl⟩⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    refine ⟨hsub, hne, fun ⟨φ, hφ, a, ha⟩ => hxy ?_⟩
    have h := projected_reach_subset_field hB hR hne hφ.2
    obtain ⟨s, hs, rfl⟩ := h hx
    obtain ⟨t, ht, rfl⟩ := h hy
    exact (ha.2 s hs).trans (ha.2 t ht).symm

theorem replaceable_iff_forces_reach {V W : Type} {A : X → Set V} {R R' : V → Prop} (hR : ∀ a, R a → R' a) {x₀ : X}
    (h : Field.Determined (elementFamily A Lic R) Prod.fst x₀) (view : (X → V) → W) (G : Set (W → Prop)) :
    Replaceable G (elementFamily A Lic R) {p | Lic p.1 ∧ R' (p.2 p.1)} (fun p => view p.2) Prod.fst ↔
      ∃ φ ∈ Entailed G (elementFamily A Lic R) fun p => view p.2,
        ∀ v, φ (view v) → ∀ x, Lic x → R' (v x) → x ∈ reachSet A R := by
  have hsub : elementFamily A Lic R ⊆ {p | Lic p.1 ∧ R' (p.2 p.1)} := fun p hp => ⟨hp.1, hR _ hp.2.1⟩
  obtain ⟨⟨p, hp⟩, hu⟩ := h
  constructor
  · rintro ⟨-, -, φ, hφ, a, ha⟩
    refine ⟨φ, hφ, fun v hv x hl hr => ?_⟩
    have e : x = p.1 := (ha.2 (x, v) ⟨⟨hl, hr⟩, hv⟩).trans (ha.2 p ⟨hsub hp, hφ.2 p hp⟩).symm
    exact e ▸ ⟨_, hp.2.2 _, hp.2.1⟩
  · rintro ⟨φ, hφ, hv⟩
    refine ⟨hsub, ⟨p, hp⟩, φ, hφ, x₀, ⟨p, hsub hp, hφ.2 p hp⟩, fun q ⟨⟨hl, hr⟩, hq⟩ => ?_⟩
    have hx : q.1 ∈ Field (elementFamily A Lic R) Prod.fst :=
      field_elementFamily A Lic R (fun x => ⟨_, hp.2.2 x⟩) ▸ ⟨hl, hv _ hq _ hl hr⟩
    obtain ⟨s, hs, e⟩ := hx
    exact e ▸ hu s hs

end Cascade.Organization.ElementField.PerspectiveDeletion

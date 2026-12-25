import CascadeMemory.Excursion.Hiding.Counterexamples

/-!
# Families of organized wholes and their port records

A whole is made of a context, whose passages avoid every interior, and any number of parts, none of whose
interiors meets the interior or interface of another.  Over a family of configurations, the possible tables of exact
walks between vertices outside every interior are those of the image of the family in the pairs of a context and a tuple
of port records (`field_whole_eq`).  For bounded
routes, when one part of positive passages varies behind a fixed interface, a subfamily that dominates every member
already gives each possible positive answer, and one that every member dominates gives each possible negative answer
(`routes_of_dominating`).
-/

set_option autoImplicit false

namespace Cascade.Excursion.Hiding.CorrelatedFamilies

open Cascade.Excursion Cascade.Answer Passage Interfaces Counterexamples

variable {V ι : Type}

section Plug
variable {C : WRel V} {P : ι → WRel V} {In Face : ι → V → Prop}

theorem field_whole_eq {Cfg : Type} {Γ : Set Cfg} {C : Cfg → WRel V} {P : Cfg → ι → WRel V}
    (hP : ∀ g ∈ Γ, ∀ i, PartOf (P g i) (In i) (Face i)) (hC : ∀ g ∈ Γ, ∀ i, CtxOf (C g) (In i))
    (hsep : ∀ i j, i ≠ j → ∀ x, In i x ∨ Face i x → ¬ In j x) :
    Field Γ (fun g k (a c : {x // ∀ i, ¬ In i x}) => WSteps (whole (C g) (P g)) k a c) =
      Field ((fun g => (C g, fun i => Trav (P g i) (Face i))) '' Γ)
        fun t k (a c : {x // ∀ i, ¬ In i x}) => WSteps (whole t.1 t.2) k a c :=
  (Set.image_congr fun g hg => by
    funext k a c; exact propext (plug_family (hP g hg) (hC g hg) hsep a.2 c.2)).trans (Set.image_image ..).symm

end Plug

theorem routes_of_dominating {In Face : V → Prop} {C₀ : WRel V} {P : ι → WRel V} {Γ A B : Set ι}
    (hP : ∀ i ∈ Γ, PartOf (P i) In Face) (hpos : ∀ i ∈ Γ, Pos (P i)) (hA : A ⊆ Γ) (hB : B ⊆ Γ)
    (hdomA : ∀ i ∈ Γ, ∃ a ∈ A, RelMinLe C₀ (P i) (P a) Face)
    (hdomB : ∀ i ∈ Γ, ∃ b ∈ B, RelMinLe C₀ (P b) (P i) Face)
    (C : Context In) (hC : Extends C₀ C) {S T : V → Prop} (hS : ∀ a, S a → ¬ In a)
    (hT : ∀ c, T c → ¬ In c) (ℓ : ℕ) :
    ((∃ i ∈ Γ, RouteW (union C.rel (P i)) S T ℓ) ↔ ∃ a ∈ A, RouteW (union C.rel (P a)) S T ℓ) ∧
      ((∃ i ∈ Γ, ¬ RouteW (union C.rel (P i)) S T ℓ) ↔ ∃ b ∈ B, ¬ RouteW (union C.rel (P b)) S T ℓ) := by
  refine ⟨⟨fun ⟨i, hi, r⟩ => ?_, fun ⟨a, ha, r⟩ => ⟨a, hA ha, r⟩⟩,
    ⟨fun ⟨i, hi, r⟩ => ?_, fun ⟨b, hb, r⟩ => ⟨b, hB hb, r⟩⟩⟩
  · obtain ⟨a, ha, h⟩ := hdomA i hi
    exact ⟨a, ha, restricted_sound_dir (hP i hi) (hpos i hi) h C hC hS hT r⟩
  · obtain ⟨b, hb, h⟩ := hdomB i hi
    exact ⟨b, hb, fun r' => r (restricted_sound_dir (hP b (hB hb)) (hpos b (hB hb)) h C hC hS hT r')⟩

end Cascade.Excursion.Hiding.CorrelatedFamilies

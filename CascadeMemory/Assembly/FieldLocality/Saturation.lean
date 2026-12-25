import CascadeMemory.Assembly.FieldLocality.LocalAmalgamation

/-!
# Saturation, point evidences and one-sided assembly order

* Saturation of the triple (inside readout, interface value, outside readout) is a *functional dependency*: right
  saturation holds iff the family is closed under sharing an interface value with a member and, on the family, the
  outside part is a function of the interface value (`rightSat_iff_fd`); dually for left saturation (`leftSat_iff_fd`).
  Amalgamation is the corresponding *multivalued* dependency.
* The field equations for all evidences are equivalent to those for the point evidences of members
  (`fieldEq_all_iff_points`; for any one question see `LocalAmalgamation.amalg_of_point_fieldEqQ`).
* If only the inside is redescribed, with the image of the fine compatibility as the coarse one, exactness of the
  assembly order is middle exchange of the redescription map (`order_image_iff_me`).  Redescribing both parts gives a
  middle exchange of pairs instead (`Order.order_image_iff_middleExchange`).
-/

namespace Cascade.Assembly.FieldLocality
open Cascade.Assembly Cascade.Relational Cascade.Answer Cascade.Family

variable {M X Y I : Type} {Γ : Set M}

theorem rightSat_iff_fd (S : PreSurgery Γ X Y I) :
    RightSat (val S) (outRel S) ↔
      (∀ m m', val S m = val S m' → m' ∈ Γ → m ∈ Γ) ∧
        ∀ m ∈ Γ, ∀ m' ∈ Γ, val S m = val S m' → S.out m = S.out m' := by
  constructor
  · intro h
    refine ⟨fun m m' he hm' => (h m m' (S.out m') he ⟨hm', rfl⟩).1, fun m _ m' hm' he => ?_⟩
    exact (h m m' (S.out m') he ⟨hm', rfl⟩).2
  · rintro ⟨hc, hf⟩ m m' c he ⟨hm', rfl⟩
    have hm := hc m m' he hm'
    exact ⟨hm, hf m hm m' hm' he⟩

theorem leftSat_iff_fd (S : PreSurgery Γ X Y I) :
    LeftSat (insRel S) (val S) ↔
      (∀ m m', val S m = val S m' → m ∈ Γ → m' ∈ Γ) ∧
        ∀ m ∈ Γ, ∀ m' ∈ Γ, val S m = val S m' → S.ins m = S.ins m' := by
  constructor
  · intro h
    refine ⟨fun m m' he hm => (h (S.ins m) m m' ⟨hm, rfl⟩ he).1, fun m hm m' _ he => ?_⟩
    exact ((h (S.ins m) m m' ⟨hm, rfl⟩ he).2).symm
  · rintro ⟨hc, hf⟩ x m m' ⟨hm, rfl⟩ he
    have hm' := hc m m' he hm
    exact ⟨hm', (hf m hm m' hm' he).symm⟩

theorem fieldEq_all_iff_points (S : PreSurgery Γ X Y I) :
    (∀ i o, FieldEq S i o) ↔
      ∀ m ∈ Γ, ∀ m' ∈ Γ, FieldEq S (fun x => x = S.ins m) (fun y => y = S.out m') :=
  ⟨fun h _ _ _ _ => h _ _, fun h => (fieldEq_iff_amalg S).2 (LocalAmalgamation.amalg_of_point_fieldEqQ S id h)⟩

theorem order_image_iff_me {X' : Type} (f : X → X') (Γ₁ : Set X) (Γ₂ : Set Y) (K : X → Y → Prop) :
    thenAssemble f id Γ₁ Γ₂ (fun x' y => ∃ x₀ y₀, f x₀ = x' ∧ id y₀ = y ∧ K x₀ y₀) ⊆
        assembleThen f id Γ₁ Γ₂ K ↔
      MiddleExchange (fun (x' : X') (m : X) => m ∈ Γ₁ ∧ f m = x') f
        (fun (m : X) (y : Y) => K m y ∧ y ∈ Γ₂) := by
  constructor
  · rintro h x' y ⟨v, ⟨m, ⟨hm, rfl⟩, rfl⟩, ⟨m', hfm, hk, hy⟩⟩
    have hp : (f m, y) ∈ thenAssemble f id Γ₁ Γ₂
        (fun x' y => ∃ x₀ y₀, f x₀ = x' ∧ id y₀ = y ∧ K x₀ y₀) :=
      ⟨⟨m, hm, rfl⟩, ⟨y, hy, rfl⟩, ⟨m', y, hfm, rfl, hk⟩⟩
    obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, he⟩ := h hp
    simp only [Prod.map, Prod.mk.injEq, id] at he
    obtain ⟨e1, rfl⟩ := he
    exact ⟨a, ⟨ha, e1⟩, hab, hb⟩
  · rintro h ⟨x', y⟩ ⟨⟨m, hm, rfl⟩, ⟨y₁, hy₁, rfl⟩, ⟨x₀, y₀, h0, rfl, hk⟩⟩
    obtain ⟨a, ⟨ha, hfa⟩, hab, hb⟩ :=
      h (f m) (id y₀) ⟨f m, ⟨m, ⟨hm, rfl⟩, rfl⟩, ⟨x₀, h0, hk, hy₁⟩⟩
    exact ⟨⟨a, y₀⟩, ⟨ha, hb, hab⟩, by simp [Prod.map, hfa]⟩

end Cascade.Assembly.FieldLocality

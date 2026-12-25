import CascadeMemory.Organization.Correspondence.AssemblyOrder

/-!
# Assembling with a part recorded only coarsely

The inside parts `Γ₁` are given, the outside ones only through their coarse record `Γ₂'`, the image of an unknown
family under a correspondence `C₂`; compatibility `K` is with the unknown fine parts.  Assembling first is not
available, so what can be compared are the assembled families of all fine families with that record.  A coarse pair is
in some of them iff it is in the one of the largest fine family with the record (`possible_iff`), and in all of them iff
the record cannot be made up without a fine part that supports the pair (`certain_iff`).  If each fine part has at most
one coarse value, as for a map or a partial map, and each recorded value has a fine part over it, the latter says that
the coarse outside value is recorded and every fine part over it supports the pair (`certain_iff_of_functional`).  Such
a record then settles the assembled family iff each pair with a recorded value that one part over the value supports is
supported by all of them (`settled_iff_of_functional`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Order

open Cascade.Organization.Correspondence.AssemblyOrder _root_.Organization.Incidence

variable {X Y X' Y' : Type} (C₁ : X → X' → Prop) (C₂ : Y → Y' → Prop) (Γ₁ : Set X) (K : X → Y → Prop)

/-- The fine outside part `y` puts the pair `(x', y')` into the assembled family. -/
def Supports (x' : X') (y' : Y') (y : Y) : Prop := C₂ y y' ∧ ∃ x ∈ Γ₁, C₁ x x' ∧ K x y

variable {C₁ C₂ Γ₁ K} {Γ₂' : Set Y'} {x' : X'} {y' : Y'}

theorem mem_assembleThenC_iff {Γ₂ : Set Y} :
    (x', y') ∈ assembleThenC C₁ C₂ Γ₁ Γ₂ K ↔ ∃ y ∈ Γ₂, Supports C₁ C₂ Γ₁ K x' y' y := by
  constructor
  · rintro ⟨x, y, hx, hy, _, ⟨_, ⟨h₁, rfl⟩, hK⟩, h₂, rfl⟩
    exact ⟨_, h₂, hy, x, h₁, hx, hK⟩
  · rintro ⟨y, h₂, hy, x, h₁, hx, hK⟩
    exact ⟨x, y, hx, hy, y, ⟨x, ⟨h₁, rfl⟩, hK⟩, h₂, rfl⟩

theorem possible_iff :
    (∃ Γ₂, exImg C₂ Γ₂ = Γ₂' ∧ (x', y') ∈ assembleThenC C₁ C₂ Γ₁ Γ₂ K) ↔
      exImg C₂ (allPre C₂ Γ₂') = Γ₂' ∧ (x', y') ∈ assembleThenC C₁ C₂ Γ₁ (allPre C₂ Γ₂') K := by
  refine ⟨?_, fun h => ⟨_, h⟩⟩
  rintro ⟨Γ₂, rfl, h⟩
  have hle : Γ₂ ⊆ allPre C₂ (exImg C₂ Γ₂) := fun y hy z hz => ⟨y, hy, hz⟩
  refine ⟨Set.Subset.antisymm (fun z ⟨y, hy, hz⟩ => hy z hz) fun z ⟨y, hy, hz⟩ => ⟨y, hle hy, hz⟩, ?_⟩
  obtain ⟨y, hy, hs⟩ := mem_assembleThenC_iff.1 h
  exact mem_assembleThenC_iff.2 ⟨y, hle hy, hs⟩

theorem certain_iff :
    (∀ Γ₂, exImg C₂ Γ₂ = Γ₂' → (x', y') ∈ assembleThenC C₁ C₂ Γ₁ Γ₂ K) ↔
      exImg C₂ {y ∈ allPre C₂ Γ₂' | ¬ Supports C₁ C₂ Γ₁ K x' y' y} ≠ Γ₂' := by
  simp only [mem_assembleThenC_iff]
  constructor
  · intro h e
    obtain ⟨y, hy, hs⟩ := h _ e
    exact hy.2 hs
  · rintro h Γ₂ rfl
    by_contra! hn
    exact h (Set.Subset.antisymm (fun z ⟨y, hy, hz⟩ => hy.1 z hz)
      fun z ⟨y, hy, hz⟩ => ⟨y, ⟨fun w hw => ⟨y, hy, hw⟩, hn y hy⟩, hz⟩)

theorem certain_iff_of_functional (hf : Relator.RightUnique C₂) (hΓ : ∀ z ∈ Γ₂', ∃ y, C₂ y z) :
    (∀ Γ₂, exImg C₂ Γ₂ = Γ₂' → (x', y') ∈ assembleThenC C₁ C₂ Γ₁ Γ₂ K) ↔
      y' ∈ Γ₂' ∧ ∀ y, C₂ y y' → Supports C₁ C₂ Γ₁ K x' y' y := by
  rw [certain_iff, ← not_iff_not, not_not]
  constructor
  · rintro e ⟨hy', h⟩
    obtain ⟨y, hy, hz⟩ := e.symm ▸ hy'
    exact hy.2 (h y hz)
  · intro h
    refine Set.Subset.antisymm (fun z ⟨y, hy, hz⟩ => hy.1 z hz) fun z hz => ?_
    by_cases e : z = y'
    · subst e
      obtain ⟨y, hy, hn⟩ : ∃ y, C₂ y z ∧ ¬ Supports C₁ C₂ Γ₁ K x' z y := by
        by_contra! hn; exact h ⟨hz, hn⟩
      exact ⟨y, ⟨fun w hw => hf hy hw ▸ hz, hn⟩, hy⟩
    · obtain ⟨y, hy⟩ := hΓ z hz
      exact ⟨y, ⟨fun w hw => hf hy hw ▸ hz, fun hs => e (hf hy hs.1)⟩, hy⟩

theorem settled_iff_of_functional (hf : Relator.RightUnique C₂) (hΓ : ∀ z ∈ Γ₂', ∃ y, C₂ y z) :
    (∀ U V, exImg C₂ U = Γ₂' → exImg C₂ V = Γ₂' → assembleThenC C₁ C₂ Γ₁ U K = assembleThenC C₁ C₂ Γ₁ V K) ↔
      ∀ x', ∀ y' ∈ Γ₂', ∀ y, Supports C₁ C₂ Γ₁ K x' y' y → ∀ y₁, C₂ y₁ y' → Supports C₁ C₂ Γ₁ K x' y' y₁ := by
  constructor
  · intro h x' y' hy' y hs
    have hle : exImg C₂ (allPre C₂ Γ₂') = Γ₂' := Set.Subset.antisymm (fun z ⟨y, hy, hz⟩ => hy z hz) fun z hz =>
      (hΓ z hz).imp fun y hy => ⟨fun w hw => hf hy hw ▸ hz, hy⟩
    exact ((certain_iff_of_functional hf hΓ).1 fun U hU => h _ _ hle hU ▸
      mem_assembleThenC_iff.2 ⟨y, fun w hw => hf hs.1 hw ▸ hy', hs⟩).2
  · intro h
    have key : ∀ U V, exImg C₂ U = Γ₂' → exImg C₂ V = Γ₂' →
        assembleThenC C₁ C₂ Γ₁ U K ⊆ assembleThenC C₁ C₂ Γ₁ V K := by
      rintro U V hU hV ⟨x', y'⟩ hp
      obtain ⟨y, hy, hs⟩ := mem_assembleThenC_iff.1 hp
      have hy' : y' ∈ Γ₂' := hU ▸ ⟨y, hy, hs.1⟩
      exact (certain_iff_of_functional hf hΓ).2 ⟨hy', h x' y' hy' y hs⟩ V hV
    exact fun U V hU hV => Set.Subset.antisymm (key U V hU hV) (key V U hV hU)

end Cascade.Assembly.Order

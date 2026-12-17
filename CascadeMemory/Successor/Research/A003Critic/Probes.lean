import Organization.Correspondence
import Organization.Indispensable
import Organization.Integrated
import Cascade.Assembly

/-!
# A003 critic-2 probes

Independent checks of claims D4, D5, D6 of A003 (lead's files in workspace
`a003-coparticipation-order`; definitions restated here where needed, verbatim in shape).
-/

namespace A003Critic
open Cascade.Relational Organization.Incidence Organization.Correspondence Cascade.Assembly

def Trans' {A : Type} (R : A → A → Prop) : Prop := ∀ a b c, R a b → R b c → R a c

theorem trans_of_difunctional {A B : Type} {C : A → B → Prop} (hd : Difunctional C) :
    Trans' (ShareW C) := by
  rintro a a' a'' ⟨b, h1, h2⟩ ⟨b', h3, h4⟩
  exact ⟨b', hd a a' b b' h1 h2 h3, h4⟩

/-! ## D4: the §7 compatibility is not `inZone`, but has the same co-participation -/
namespace Zones
open Organization.Indispensable.OverlappingZones

/-- The §7 compatibility `K` (landing ↦ pair of records) is a different relation from `inZone`,
but its co-participation is exactly that of `inZone`. -/
theorem shareW_K_eq (a a' : Por) :
    ShareW K a a' ↔ ShareW (fun x z => inZone x z = true) a a' := by
  constructor
  · rintro ⟨⟨z₁, z₂⟩, ⟨h1, _⟩, ⟨h1', _⟩⟩; exact ⟨z₁, h1, h1'⟩
  · rintro ⟨z, h, h'⟩; exact ⟨(z, z), ⟨h, h⟩, ⟨h', h'⟩⟩

/-- Hence the release's `not_difunctional` for `K` is a consequence of the seam's
non-transitive co-participation (§6.4's obstruction implies §7's here). -/
theorem K_not_difunctional_via_shareW : ¬ Difunctional K := by
  intro hd
  have ht := trans_of_difunctional hd
  have h01 : ShareW K 0 1 := (shareW_K_eq 0 1).2 ⟨0, by decide, by decide⟩
  have h12 : ShareW K 1 2 := (shareW_K_eq 1 2).2 ⟨1, by decide, by decide⟩
  obtain ⟨z, h1, h2⟩ := (shareW_K_eq 0 2).1 (ht _ _ _ h01 h12)
  revert z h1 h2; decide

end Zones

/-- The other §7 zones relation (`Organization.Integrated.zoneK`) also has non-transitive
co-participation: `0 ~ 1` (zone 0), `1 ~ 2` (zone 1, `2` anonymous), not `0 ~ 2`. -/
theorem zoneK_shareW_not_trans : ¬ Trans' (ShareW Organization.Integrated.zoneK) := by
  intro ht
  have h01 : ShareW Organization.Integrated.zoneK 0 1 :=
    ⟨0, Or.inl ⟨rfl, Or.inl rfl⟩, Or.inl ⟨rfl, Or.inr rfl⟩⟩
  have h12 : ShareW Organization.Integrated.zoneK 1 2 :=
    ⟨1, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩), Or.inr (Or.inl ⟨rfl, Or.inr (by decide)⟩)⟩
  obtain ⟨z, h1, h2⟩ := ht _ _ _ h01 h12
  simp [Organization.Integrated.zoneK] at h1 h2
  omega

/-! ## D5: incomparability survives without empty families -/
namespace D5

def push2 {X X' Y Y' : Type} (f : X → X') (g : Y → Y') (K : X → Y → Prop) (x' : X') (y' : Y') :
    Prop := ∃ x y, f x = x' ∧ g y = y' ∧ K x y
def Δ {X : Type} (Γ : Set X) (x x' : X) : Prop := x ∈ Γ ∧ x = x'

def Exact3 {X Y X' Y' : Type} (f : X → X') (g : Y → Y') (Γ₁ : Set X) (Γ₂ : Set Y)
    (K : X → Y → Prop) : Prop :=
  ∀ x' y', comp (comp (push2 f f (Δ Γ₁)) (push2 f g K)) (push2 g g (Δ Γ₂)) x' y' →
    push2 f g (comp (comp (Δ Γ₁) K) (Δ Γ₂)) x' y'
def BinX {X Y X' Y' : Type} (f : X → X') (g : Y → Y') (Γ₁ : Set X) (K : X → Y → Prop) : Prop :=
  ∀ x' y', comp (push2 f f (Δ Γ₁)) (push2 f g K) x' y' → push2 f g (comp (Δ Γ₁) K) x' y'

def f : Bool → Unit := fun _ => ()
def g : Bool → Bool := id
def Γ₁ : Set Bool := {false}
def Γ₂ : Set Bool := {false}
def K : Bool → Bool → Prop := fun x y => x = y

/-- Non-degenerate witness: both families nonempty, the three-factor composite nonempty (the pair
`((), false)` is in it and in the transported composite), three-factor exactness holds, and binary
exactness at `X'` fails at `((), true)` (an `f`-fibre-mate `true` of the realized `false` is
compatible with `true`, which `Γ₂` excludes). -/
theorem exact3_not_binX_nondeg :
    Exact3 f g Γ₁ Γ₂ K ∧ ¬ BinX f g Γ₁ K ∧
      comp (comp (push2 f f (Δ Γ₁)) (push2 f g K)) (push2 g g (Δ Γ₂)) () false := by
  refine ⟨?_, ?_, ?_⟩
  · intro x' y' hc
    obtain ⟨m, -, hS⟩ := hc
    obtain ⟨c, d, hc, hd, hcΓ, hcd⟩ := hS
    have hc0 : c = false := hcΓ
    have hy' : y' = false := by
      rw [← hd, ← hcd, hc0]; rfl
    subst hy'
    exact ⟨false, false, rfl, rfl, false, ⟨false, ⟨rfl, rfl⟩, rfl⟩, ⟨rfl, rfl⟩⟩
  · intro h
    obtain ⟨a, b, -, hb, hcomp⟩ :=
      h () true ⟨(), ⟨false, false, rfl, rfl, rfl, rfl⟩, ⟨true, true, rfl, rfl, rfl⟩⟩
    obtain ⟨n, ⟨hn, e⟩, hk⟩ := hcomp
    have hn' : a = false := hn
    have hb' : b = true := hb
    have hk' : n = b := hk
    rw [← e, hn'] at hk'
    rw [hb'] at hk'
    exact absurd hk' (by decide)
  · exact ⟨false, ⟨(), ⟨false, false, rfl, rfl, rfl, rfl⟩, ⟨false, false, rfl, rfl, rfl⟩⟩,
      ⟨false, false, rfl, rfl, rfl, rfl⟩⟩

end D5

/-! ## D6: why the two readings separate — transport of a diagonal is overlap, not a diagonal -/
namespace D6

def tH {X X' Y Y' : Type} (C₁ : X → X' → Prop) (C₂ : Y → Y' → Prop) (K : X → Y → Prop)
    (x' : X') (y' : Y') : Prop := ∃ x y, C₁ x x' ∧ C₂ y y' ∧ K x y
def Δ {X : Type} (Γ : Set X) (x x' : X) : Prop := x ∈ Γ ∧ x = x'
def imC {X X' : Type} (C : X → X' → Prop) (Γ : Set X) : Set X' := {x' | ∃ x ∈ Γ, C x x'}

/-- Transport of a family's diagonal is the overlap of the family's coarse elements. -/
theorem tH_diag {X X' : Type} (C : X → X' → Prop) (Γ : Set X) (a b : X') :
    tH C C (Δ Γ) a b ↔ ∃ x ∈ Γ, C x a ∧ C x b := by
  constructor
  · rintro ⟨x, _, ha, hb, hx, rfl⟩; exact ⟨x, hx, ha, hb⟩
  · rintro ⟨x, hx, ha, hb⟩; exact ⟨x, x, ha, hb, hx, rfl⟩

/-- It is the diagonal of the transported family for every `Γ` iff `C` is functional. -/
theorem tH_diag_eq_iff_functional {X X' : Type} (C : X → X' → Prop) :
    (∀ Γ : Set X, ∀ a b, tH C C (Δ Γ) a b ↔ Δ (imC C Γ) a b) ↔
      ∀ x a b, C x a → C x b → a = b := by
  constructor
  · intro h x a b ha hb
    exact ((h {x} a b).1 ⟨x, x, ha, hb, rfl, rfl⟩).2
  · intro hf Γ a b
    rw [tH_diag]
    constructor
    · rintro ⟨x, hx, ha, hb⟩; exact ⟨⟨x, hx, ha⟩, hf x a b ha hb⟩
    · rintro ⟨⟨x, hx, ha⟩, rfl⟩; exact ⟨x, hx, ha, ha⟩

end D6

end A003Critic

import CascadeMemory.Histories.Equivalence.SamePresent

/-!
# Presents of two coupled parts, and hiding one of them

Two parts step together, each reading its own input and the readout of the other.  A present formed from one shared
assignment `σ` of the two readouts, in which each part's law fixes its own readout and reads the other's, is an
admissible edge of the couple (`mem_formedAdm_couple_iff`), so one is formed at an input exactly when the joint
configuration is admissible and has an admissible successor there (`formedTo`).  Hiding the second part loses no route
of the first if the first does not read it, every admissible configuration of the first has a compatible partner, and at
every compatible joint configuration the second can accompany each step of the first (`exists_couple_route`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Equivalence

open ChoiceSystem.Viability.FormedPresents (Sys)

variable {U V X₁ X₂ Y₁ Y₂ : Type}

/-- Both parts step at once.  Each reads the other's readout before the step; `R` says which configurations are
compatible. -/
def couple (A : Sys U (X₁ × Y₂)) (B : Sys V (X₂ × Y₁)) (out₁ : U → Y₁) (out₂ : V → Y₂) (R : U → V → Prop) :
    Sys (U × V) (X₁ × X₂) where
  adm := {p | p.1 ∈ A.adm ∧ p.2 ∈ B.adm ∧ R p.1 p.2}
  step p x q := A.step p.1 (x.1, out₂ p.2) q.1 ∧ B.step p.2 (x.2, out₁ p.1) q.2

variable {A : Sys U (X₁ × Y₂)} {B : Sys V (X₂ × Y₁)} {out₁ : U → Y₁} {out₂ : V → Y₂} {R : U → V → Prop}

theorem mem_formedAdm_couple_iff {p q : U × V} {x : X₁ × X₂} :
    (p, x, q) ∈ formedAdm (couple A B out₁ out₂ R) ↔ ∃ σ : Y₁ × Y₂,
      (p.1 ∈ A.adm ∧ σ.1 = out₁ p.1 ∧ A.step p.1 (x.1, σ.2) q.1) ∧
      (p.2 ∈ B.adm ∧ σ.2 = out₂ p.2 ∧ B.step p.2 (x.2, σ.1) q.2) ∧
      R p.1 p.2 ∧ q.1 ∈ A.adm ∧ q.2 ∈ B.adm ∧ R q.1 q.2 := by
  constructor
  · rintro ⟨⟨h₁, h₂, h₃⟩, ⟨h₄, h₅⟩, h₆⟩
    exact ⟨(out₁ p.1, out₂ p.2), ⟨h₁, rfl, h₄⟩, ⟨h₂, rfl, h₅⟩, h₃, h₆⟩
  · rintro ⟨⟨_, _⟩, ⟨h₁, rfl, h₄⟩, ⟨h₂, rfl, h₅⟩, h₃, h₆⟩
    exact ⟨⟨h₁, h₂, h₃⟩, ⟨h₄, h₅⟩, h₆⟩

theorem exists_couple_route (free : ∀ u x y y' u', A.step u (x, y) u' → A.step u (x, y') u')
    (acc : ∀ p ∈ (couple A B out₁ out₂ R).adm, ∀ x₁, ∀ u' ∈ A.adm, A.step p.1 (x₁, out₂ p.2) u' →
      ∃ x₂, ∃ v' ∈ B.adm, B.step p.2 (x₂, out₁ p.1) v' ∧ R u' v')
    (cov : ∀ u ∈ A.adm, ∃ v ∈ B.adm, R u v) {u : U} (hu : u ∈ A.adm) {l : List U}
    (hl : (u :: l).IsChain fun u u' => ∃ i, (u, i, u') ∈ formedAdm A) :
    ∃ p l', (p :: l').map Prod.fst = u :: l ∧
      (p :: l').IsChain fun p q => ∃ x, (p, x, q) ∈ formedAdm (couple A B out₁ out₂ R) := by
  obtain ⟨v, hv, hR⟩ := cov u hu
  refine ⟨(u, v), ?_⟩
  clear cov
  induction l generalizing u v with
  | nil => exact ⟨[], rfl, .singleton _⟩
  | cons u' l ih =>
    obtain ⟨⟨⟨x₁, y⟩, -, hs, hu'⟩, hl⟩ := List.isChain_cons_cons.1 hl
    have hs := free u x₁ y (out₂ v) u' hs
    obtain ⟨x₂, v', hv', hB, hR'⟩ := acc (u, v) ⟨hu, hv, hR⟩ x₁ u' hu' hs
    obtain ⟨l', e, h⟩ := ih hu' hl v' hv' hR'
    exact ⟨(u', v') :: l', by rw [List.map_cons, e],
      List.isChain_cons_cons.2 ⟨⟨(x₁, x₂), ⟨hu, hv, hR⟩, ⟨hs, hB⟩, hu', hv', hR'⟩, h⟩⟩

end Cascade.Histories.Equivalence

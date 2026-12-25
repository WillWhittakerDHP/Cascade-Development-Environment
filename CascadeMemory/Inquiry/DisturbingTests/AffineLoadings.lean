import CascadeMemory.Assembly.Ports.AffineWriterReader
import CascadeMemory.Inquiry.DisturbingTests.BoundedDisturbance

/-!
# Two loadings of an affine source

An affine source with a nonzero unloaded value is determined by its operating points on two distinct proportional
load lines (`eq_of_mem_two_loads`). Any two readings at distinct currents fit exactly one affine source
(`existsUnique_affine`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Affine

open Assembly.Ports.AffineWriterReader (Cons St mem_Cons)

theorem eq_of_mem_two_loads {K : Type} [Field K] {E R E' R' g₁ g₂ : K} {m₁ m₂ : St K} (hE : E ≠ 0) (hg : g₁ ≠ g₂)
    (h₁ : m₁ ∈ Cons E R g₁) (h₁' : m₁ ∈ Cons E' R' g₁) (h₂ : m₂ ∈ Cons E R g₂) (h₂' : m₂ ∈ Cons E' R' g₂) :
    E = E' ∧ R = R' := by
  obtain ⟨v₁, i₁, j₁⟩ := m₁
  obtain ⟨v₂, i₂, j₂⟩ := m₂
  simp only [mem_Cons] at h₁ h₁' h₂ h₂'
  obtain ⟨a₁, b₁, rfl⟩ := h₁
  obtain ⟨a₂, b₂, rfl⟩ := h₂
  refine two_readings_determine (I₁ := i₁) (I₂ := i₂) (fun hi => hE ?_) (a₁.symm.trans h₁'.1) (a₂.symm.trans h₂'.1)
  subst hi
  have hv : v₁ = v₂ := a₁.trans a₂.symm
  have h0 : v₁ = 0 := (mul_eq_zero.1 (show (g₁ - g₂) * v₁ = 0 by
    rw [sub_mul, ← b₁, hv, ← b₂, sub_self])).resolve_left (sub_ne_zero.2 hg)
  simpa [b₁, h0] using a₁.symm

theorem existsUnique_affine {K : Type*} [Field K] {I₁ I₂ : K} (hI : I₁ ≠ I₂) (V₁ V₂ : K) :
    ∃! p : K × K, Vaff p.1 p.2 I₁ = V₁ ∧ Vaff p.1 p.2 I₂ = V₂ := by
  have h : I₂ - I₁ ≠ 0 := sub_ne_zero.2 hI.symm
  refine ⟨(V₁ + (V₁ - V₂) / (I₂ - I₁) * I₁, (V₁ - V₂) / (I₂ - I₁)), ⟨by simp [Vaff], ?_⟩, fun p hp => ?_⟩
  · simp only [Vaff]; field_simp; ring
  · refine Prod.ext_iff.2 (two_readings_determine hI (hp.1.trans ?_) (hp.2.trans ?_))
    · simp [Vaff]
    · simp only [Vaff]; field_simp; ring

end Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Affine

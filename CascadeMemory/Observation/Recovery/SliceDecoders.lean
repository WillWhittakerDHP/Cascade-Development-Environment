import CascadeMemory.Observation.Recovery.LinearRecovery

/-!
# Recovery on cosets, and when a linear decoder exists on a family

On a coset of a subgroup of any commutative group an additive question is a function of an additive reading iff a
kernel inclusion holds.  Beside the criteria of `AffineSecants` for arbitrary and affine decoders, a linear decoder
on a family is decided on the span of the family itself, not of its secants.  A slice at a fixed nonzero value can
therefore have an affine decoder and no linear one.
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery.AffineSecants

theorem resolves_coset_iff {V W Z : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    (H : AddSubgroup V) (x₀ : V) (O : V →+ W) (F : V →+ Z) :
    Resolves {x | x - x₀ ∈ H} O F ↔ H ⊓ O.ker ≤ F.ker := by
  constructor
  · rintro h d ⟨hd, hO⟩
    have := h (x₀ + d) (by simpa using hd) x₀ (by simp) (by simpa using hO)
    simpa using this
  · intro h x hx x' hx' e
    have := @h (x - x') ⟨by simpa using H.sub_mem hx hx', by simp [e]⟩
    simpa [AddMonoidHom.mem_ker, sub_eq_zero] using this

theorem linear_decoder_iff {K V W Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] [AddCommGroup Z] [Module K Z] (Γ : Set V) (O : V →ₗ[K] W) (F : V →ₗ[K] Z) :
    (∃ R : W →ₗ[K] Z, ∀ x ∈ Γ, R (O x) = F x) ↔
      Submodule.span K Γ ⊓ LinearMap.ker O ≤ LinearMap.ker F := by
  rw [← exists_linear_recovery_on_iff]
  refine exists_congr fun R => ⟨fun h x hx => ?_, fun h x hx => h x (Submodule.subset_span hx)⟩
  exact LinearMap.eqOn_span (f := R ∘ₗ O) (g := F) h hx

theorem slice_affine_not_linear (K : Type) [Field K] :
    (∃ D : K →ᵃ[K] K, ∀ x ∈ {x : K × K | x.1 = 1}, D (LinearMap.snd K K K x) = LinearMap.fst K K K x) ∧
      ¬ ∃ R : K →ₗ[K] K, ∀ x ∈ {x : K × K | x.1 = 1}, R (LinearMap.snd K K K x) = LinearMap.fst K K K x :=
  ⟨⟨AffineMap.const K K 1, fun x hx => by simpa using hx.symm⟩,
    fun ⟨R, hR⟩ => by simpa using hR (1, 0) rfl⟩

end Cascade.Observation.Recovery.AffineSecants

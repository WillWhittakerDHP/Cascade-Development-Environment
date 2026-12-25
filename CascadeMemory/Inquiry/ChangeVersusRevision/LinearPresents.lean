import CascadeMemory.Inquiry.ChangeVersusRevision.PresentSufficiency

/-!
# Which grounds about the past a linear reading of the present settles

Let the present be `A w` for the past `w`, with the past in a submodule `P`, and let it be read through a linear `C`.
The reading determines the effect of every level set of an affine map `g + b` of the past iff `ker (C ∘ A) ⊓ P ≤ ker g`
(`linear_reading_sufficient_iff`); the fully read present is `C = id`, and `present_sufficient_linear_on_iff` is that
case for the law `w' = A w` on one module.  The inclusion says that `g` on `P` is a linear function of the reading on
the attained values (`Observation.Recovery.ker_inf_le_ker_iff_exists`).  Over a field that function extends to the whole
space (`Observation.Recovery.exists_linear_recovery_on_iff`); over a ring it need not (`no_linear_extension`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.ChangeVersusRevision

open Histories Histories.Records

variable {S M M' N Y : Type*} [Ring S] [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M']
  [AddCommGroup N] [Module S N] [AddCommGroup Y] [Module S Y]

theorem linear_reading_sufficient_iff (A : M →ₗ[S] M') (C : M' →ₗ[S] Y) (g : M →ₗ[S] N) (b : N) (P : Submodule S M) :
    (∀ c, ∀ H H' : Set (M × M'), Records.Admissible (fun w w' => w' = A w) P H →
        Records.Admissible (fun w w' => w' = A w) P H' →
        R C H = R C H' →
          R C (adm {w | g w + b = c} H) = R C (adm {w | g w + b = c} H')) ↔
      LinearMap.ker (C ∘ₗ A) ⊓ P ≤ LinearMap.ker g := by
  simp only [reading_congr_iff]
  constructor
  · rintro h x ⟨hx, hP⟩
    simpa using h b 0 x ⟨hP, _, rfl, hx⟩ 0 ⟨P.zero_mem, _, rfl, by simp⟩
  · rintro h c _ x ⟨hx, _, rfl, rfl⟩ y ⟨hy, _, rfl, e⟩
    have : g (x - y) = 0 := h ⟨by simp [e], P.sub_mem hx hy⟩
    rw [map_sub, sub_eq_zero] at this
    simp [this]

section Endomorphism

variable {R M N : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The law given by a linear endomorphism: `w'` follows `w` iff `w' = A w`. -/
def graph (A : M →ₗ[R] M) : M → M → Prop := fun w w' => w' = A w

/-- The grounds "`g` takes value `c`", one for each `c`. -/
def levelSets (g : M →ₗ[R] N) : Set (Set M) := Set.range fun c => g ⁻¹' {c}

theorem present_sufficient_linear_on_iff (A : M →ₗ[R] M) (g : M →ₗ[R] N) (P : Submodule R M) :
    (∀ H H' : Set (M × M), H ⊆ lawful (graph A) ∩ before (P : Set M) →
        H' ⊆ lawful (graph A) ∩ before (P : Set M) → present H = present H' →
        ∀ ψ ∈ levelSets g, present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔
      LinearMap.ker A ⊓ P ≤ LinearMap.ker g := by
  have := linear_reading_sufficient_iff A LinearMap.id g 0 P
  simp only [LinearMap.id_comp, admissible_iff_lawful_before, add_zero] at this
  rw [← this]
  simp only [levelSets, Set.forall_mem_range]
  exact ⟨fun h c H H' a b e => h H H' a b e c, fun h H H' a b e c => h c H H' a b e⟩

theorem present_sufficient_linear_iff (A : M →ₗ[R] M) (g : M →ₗ[R] N) :
    (∀ H H' : Set (M × M), H ⊆ lawful (graph A) → H' ⊆ lawful (graph A) →
        present H = present H' →
        ∀ ψ ∈ levelSets g, present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔
      LinearMap.ker A ≤ LinearMap.ker g := by
  have e := present_sufficient_linear_on_iff A g ⊤
  have hb : before ((⊤ : Submodule R M) : Set M) = Set.univ := by ext h; simp [before]
  simp only [hb, Set.inter_univ, inf_top_eq] at e
  exact e

end Endomorphism

theorem no_linear_extension :
    let A : ℤ →ₗ[ℤ] ℤ := 2 • LinearMap.id
    LinearMap.ker A ≤ LinearMap.ker (LinearMap.id : ℤ →ₗ[ℤ] ℤ) ∧ ¬ ∃ d : ℤ →ₗ[ℤ] ℤ, d ∘ₗ A = LinearMap.id := by
  refine ⟨fun x hx => by simpa using hx, fun ⟨d, hd⟩ => ?_⟩
  have := LinearMap.congr_fun hd 1
  have h2 : d 2 = 2 * d 1 := by simpa using d.map_smul 2 1
  have h1 : d 2 = 1 := by simpa using this
  omega

end Cascade.Inquiry.ChangeVersusRevision

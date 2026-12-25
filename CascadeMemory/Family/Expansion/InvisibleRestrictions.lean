import CascadeMemory.Family.Expansion.ConsequentialRefinement
import CascadeMemory.Inquiry.Exclusion.Diagnosis

/-!
# Restrictions that the readings do not show

A smaller family can have every reading of a larger one and yet settle a question the larger leaves open.  Such a
family keeps, for each reading that occurs, exactly one of the answers it can have, and loses some reading with
another answer (`invisible_iff`).  No test on the readings tells the two apart.  Reading more, such as `q`
itself, on a recognizable part `F` of the situations does iff some situation of the larger family in `F` has a
reading there that none of the smaller family in `F` has (`separated_on_iff`).
-/

set_option autoImplicit false

namespace Cascade.Family.Expansion.Refinement

open Cascade.Observation FutureTests.Calculus

theorem invisible_iff {M P A : Type} {Γ Δ : Set M} (h : Δ ⊆ Γ) {r : M → P} {q : M → A} :
    r '' Δ = r '' Γ ∧ Resolves Δ r q ∧ ¬ Resolves Γ r q ↔
      (∀ t ∈ r '' Γ, ∃! a, (t, a) ∈ (fun m => (r m, q m)) '' Δ) ∧
        ∃ g ∈ Γ, (r g, q g) ∉ (fun m => (r m, q m)) '' Δ := by
  have hu : r '' Δ = r '' Γ ∧ Resolves Δ r q ↔ ∀ t ∈ r '' Γ, ∃! a, (t, a) ∈ (fun m => (r m, q m)) '' Δ := by
    constructor
    · rintro ⟨hi, hr⟩ t ht
      obtain ⟨x, hx, rfl⟩ := hi ▸ ht
      refine ⟨q x, ⟨x, hx, rfl⟩, ?_⟩
      rintro _ ⟨y, hy, e⟩
      obtain ⟨e, rfl⟩ := Prod.ext_iff.1 e
      exact hr y hy x hx e
    · refine fun hu => ⟨(Set.image_mono h).antisymm fun t ht => ?_, fun x hx y hy e => ?_⟩
      · obtain ⟨_, ⟨x, hx, e⟩, -⟩ := hu t ht
        exact ⟨x, hx, congrArg Prod.fst e⟩
      · exact (hu (r x) ⟨x, h hx, rfl⟩).unique ⟨x, hx, rfl⟩ ⟨y, hy, by simp [e]⟩
  rw [← and_assoc, hu]
  refine and_congr_right fun hu => ⟨fun hn => by_contra fun hc => hn fun x hx y hy e => ?_, ?_⟩
  · push Not at hc
    exact (hu (r x) ⟨x, hx, rfl⟩).unique (hc x hx) (e ▸ hc y hy)
  · rintro ⟨g, hg, hn⟩ hr
    obtain ⟨_, ⟨x, hx, e⟩, -⟩ := hu (r g) ⟨g, hg, rfl⟩
    have e := congrArg Prod.fst e
    exact hn ⟨x, hx, Prod.ext e (hr x (h hx) g hg e)⟩

theorem separated_on_iff {M P : Type*} {Γ Δ : Set M} (h : Δ ⊆ Γ) (F : Set M) (r : M → P) :
    ¬ Same (Set.range fun V => F ∩ r ⁻¹' V) Δ Γ ↔ ∃ g ∈ Γ ∩ F, r g ∉ r '' (Δ ∩ F) := by
  simp only [Same, Set.forall_mem_range, not_forall]
  constructor
  · rintro ⟨V, hV⟩
    by_contra hc
    push Not at hc
    refine hV ⟨fun ⟨x, hx, hx'⟩ => ⟨x, h hx, hx'⟩, fun ⟨x, hx, hF, hV⟩ => ?_⟩
    obtain ⟨y, hy, e⟩ := hc x ⟨hx, hF⟩
    exact ⟨y, hy.1, hy.2, show r y ∈ V from e ▸ hV⟩
  · rintro ⟨g, hg, hn⟩
    refine ⟨{r g}, fun hs => ?_⟩
    obtain ⟨y, hy, hF, e⟩ := hs.2 ⟨g, hg.1, hg.2, rfl⟩
    exact hn ⟨y, ⟨hy, hF⟩, e⟩

end Cascade.Family.Expansion.Refinement

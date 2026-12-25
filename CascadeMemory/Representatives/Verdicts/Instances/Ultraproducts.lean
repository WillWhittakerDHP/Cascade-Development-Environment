import CascadeMemory.Language.Horn.ReducedProducts
import CascadeMemory.Representatives.Verdicts.Instances.DisjointUnion

/-!
# Instance: an ultraproduct as a constructed representative

Over a nonempty family of interpretations on a nonempty carrier, some ultraproduct of the members decides possibility
for a class of sentences iff any finitely many of them that are each possible are jointly possible
(`exists_ultraproduct_decides_iff`).  If the class is closed under conjunction, an interpretation on any carrier
decides only when an ultraproduct does, and the test is pairwise directedness (`exists_interp_decides_iff`).
-/

set_option autoImplicit false

namespace Cascade.Representatives.Instances.Ultraproducts

open Cascade.Language DisjointUnion

variable {σ : Signature} {E : Type} [Nonempty E] {Γ : Set (Interp σ E)} {Qs : Set (Formula σ)}

theorem exists_ultraproduct_decides_iff :
    (∃ U : Ultrafilter Γ, Decides sentSat Γ Qs (sentSat (Interp.reducedProduct U (fun I : Γ => I.1)))) ↔
      ∀ L : List (Formula σ), (∀ φ ∈ L, φ ∈ Qs ∧ Poss sentSat Γ φ) → ∃ I ∈ Γ, ∀ φ ∈ L, sentSat I φ := by
  have h := exists_ultraproduct_iff (Γ := Γ) (Qs := Formula.not '' Qs)
  simp only [Set.forall_mem_image, sat] at h
  refine .trans (exists_congr fun U => forall₂_congr fun φ _ => ?_) (h.trans ⟨fun h L hL => ?_, fun h L hL => ?_⟩)
  · rw [← not_iff_not (a := Poss sentSat Γ φ)]
    simp [Poss, sentSat]
  · obtain ⟨I, hI, h⟩ := h (L.map .not) (by simpa [sat, Poss, sentSat] using hL)
    exact ⟨I, hI, by simpa [sat, sentSat] using h⟩
  · obtain ⟨L, rfl⟩ : L ∈ Set.range (List.map (Formula.not (σ := σ))) := by
      rw [Set.range_list_map]
      exact fun φ hφ => (hL φ hφ).1.imp fun _ h => h.2
    obtain ⟨I, hI, h⟩ := h L (by simpa [sat, Poss, sentSat] using hL)
    exact ⟨I, hI, by simpa [sat, sentSat] using h⟩

theorem exists_interp_decides_iff (hne : Γ.Nonempty) (hQ : ∀ φ ∈ Qs, ∀ ψ ∈ Qs, .and φ ψ ∈ Qs) :
    (∃ (E' : Type) (T : Interp σ E'), Decides sentSat Γ Qs (sentSat T)) ↔ PairDirected sentSat Γ Qs := by
  refine ⟨fun ⟨_, _, h⟩ => pairDirected_of_decides .and sentSat_and hQ (fun _ _ h1 h2 => ⟨h1, h2⟩) h, fun hD => ?_⟩
  obtain ⟨U, hU⟩ := exists_ultraproduct_decides_iff.2 (jointList_of_pairDirected .and sentSat_and hQ hne hD)
  exact ⟨_, _, hU⟩

end Cascade.Representatives.Instances.Ultraproducts

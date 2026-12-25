import CascadeMemory.Dynamics.Bisimulation.CoarsestStableRefinement

/-!
# Two-block stability and coinduction on languages

* `ptStable_iff`: Paige–Tarjan's two-block stability for one unlabelled relation is stability of the partition
  (`IsBisim` of a setoid).
* `langDet_beh`: in the automaton of languages the behaviour of each state is that state; so bisimilar languages are
  equal (`lang_coinduction`; Rutten 1998, §4).

Paige and Tarjan's paper is SRC-0022 and Rutten's is SRC-0006; neither is read here.
-/

namespace Cascade.Dynamics.Bisimulation.PaigeTarjan

open Bisimulation

/-- Paige–Tarjan stability: for all blocks `B`, `C`, either `B ⊆ E⁻¹C` or `B ∩ E⁻¹C = ∅`. -/
def PTStable {S : Type*} (E : S → S → Prop) (r : Setoid S) : Prop :=
  ∀ B ∈ r.classes, ∀ C ∈ r.classes,
    B ⊆ {x | ∃ y ∈ C, E x y} ∨ B ∩ {x | ∃ y ∈ C, E x y} = ∅

theorem ptStable_iff {S : Type*} (E : S → S → Prop) (r : Setoid S) :
    PTStable E r ↔ IsBisim (⟨fun (_ : Unit) => E⟩ : LTS S Unit) r := by
  rw [isBisim_iff_blocks]
  constructor
  · intro h a C hC x y hxy hx
    rcases h {z | r z y} ⟨y, rfl⟩ C hC with h1 | h1
    · exact h1 (show r y y from r.refl' y)
    · exfalso
      have : x ∈ ({z | r z y} ∩ {x | ∃ y ∈ C, E x y} : Set S) := ⟨hxy, hx⟩
      rw [h1] at this; exact this
  · rintro h B ⟨b, rfl⟩ C hC
    by_cases hne : ∃ x, r x b ∧ ∃ y ∈ C, E x y
    · left
      obtain ⟨x, hxb, hx⟩ := hne
      intro z hz
      exact h () C hC x z (r.trans' hxb (r.symm' hz)) hx
    · right
      ext z
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hz, hz'⟩
      exact hne ⟨z, hz, hz'⟩

/-- The automaton whose states are the languages: the output of `φ` is `φ []`, and `a` takes `φ` to `w ↦ φ (a :: w)`. -/
def langDet (L O : Type*) : Deterministic (List L → O) L O where
  out φ := φ []
  next a φ := fun w => φ (a :: w)

theorem langDet_beh {L O : Type*} (φ : List L → O) : (langDet L O).beh φ = φ :=
  (congrFun (Deterministic.beh_unique (langDet L O) id (fun _ => rfl) fun _ _ _ => rfl) φ).symm

theorem lang_coinduction {L O : Type*} (φ ψ : List L → O)
    (h : Bisimilar (langDet L O).toLTS (Setoid.ker (langDet L O).out) φ ψ) : φ = ψ := by
  rw [bisimilar_iff_csr, Deterministic.csr_iff_beh, langDet_beh, langDet_beh] at h
  exact h

end Cascade.Dynamics.Bisimulation.PaigeTarjan

import CascadeMemory.Support.Relevance.DeterminingSets

/-!
# Relevance to a pair of questions

A coordinate set determines a pair of questions when it determines both, and a single flip of the pair is a single flip
of a component.  Over finitely many coordinates, what is relevant to the pair is relevant to a component.  The converse
holds on a graft-closed family with a finite set determining the pair, and fails on a correlated family.
-/

set_option autoImplicit false

namespace Cascade.Support.Relevance

variable {ι β γ δ : Type} {D : Set (ι → β)} {f : (ι → β) → γ} {g : (ι → β) → δ}

theorem determines_pair_iff {J : Set ι} :
    Determines D (fun x => (f x, g x)) J ↔ Determines D f J ∧ Determines D g J := by
  simp only [Determines, Prod.mk.injEq]
  exact ⟨fun h => ⟨fun x hx y hy e => (h x hx y hy e).1, fun x hx y hy e => (h x hx y hy e).2⟩,
    fun h x hx y hy e => ⟨h.1 x hx y hy e, h.2 x hx y hy e⟩⟩

theorem flip_pair_iff {i : ι} : Flip D (fun x => (f x, g x)) i ↔ Flip D f i ∨ Flip D g i := by
  simp only [Flip, ne_eq, Prod.mk.injEq, not_and_or, and_or_left, exists_or]

theorem pRelevant_of_pair [Finite ι] {i : ι} (h : PRelevant D (fun x => (f x, g x)) i) :
    PRelevant D f i ∨ PRelevant D g i := by
  obtain ⟨S, hS, hi⟩ := (pRelevant_iff_minDet i).1 h
  have hd := determines_pair_iff.1 hS.1
  obtain ⟨T, hTS, hT⟩ := exists_minDet_subset hd.1
  obtain ⟨U, hUS, hU⟩ := exists_minDet_subset hd.2
  have hTU : T ∪ U = S := by
    by_contra hne
    exact hS.2 _ ((Set.union_subset hTS hUS).ssubset_of_ne hne) (determines_pair_iff.2
      ⟨hT.1.mono Set.subset_union_left, hU.1.mono Set.subset_union_right⟩)
  rw [← hTU] at hi
  exact hi.imp (fun h => (pRelevant_iff_minDet i).2 ⟨T, hT, h⟩) fun h => (pRelevant_iff_minDet i).2 ⟨U, hU, h⟩

theorem pRelevant_pair_iff [DecidableEq ι] (hD : GraftClosed D) (R : Finset ι)
    (hR : Determines D (fun x => (f x, g x)) ↑R) {i : ι} :
    PRelevant D (fun x => (f x, g x)) i ↔ PRelevant D f i ∨ PRelevant D g i := by
  have h := determines_pair_iff.1 hR
  rw [graft_relevant_iff_flip hD R hR, graft_relevant_iff_flip hD R h.1, graft_relevant_iff_flip hD R h.2,
    flip_pair_iff]

namespace Examples.PairLosesRelevance

/-- The three readings `(0,0)`, `(0,1)`, `(1,2)`: the second coordinate determines the first. -/
def readings : Set (Fin 2 → Fin 3) := {![0, 0], ![0, 1], ![1, 2]}

theorem relevant_not_pair :
    PRelevant readings (fun x => x 0) 0 ∧ ¬ PRelevant readings (fun x => (x 0, x 1)) 0 := by
  have h1 : Determines readings (fun x => (x 0, x 1)) {1} := by simp [Determines, readings]
  constructor
  · refine (pRelevant_iff_setFlip 0).2 ⟨∅, by simp, by simp [Determines], ?_⟩
    simp [Determines, readings]
  · intro h
    obtain ⟨S, hS, h0⟩ := (pRelevant_iff_minDet 0).1 h
    have hS1 : (1 : Fin 2) ∈ S := flip_mem_of_determines hS.1
      ⟨![0, 0], by simp [readings], ![0, 1], by simp [readings], by simp [Fin.forall_fin_two], by simp⟩
    exact hS.2 {1} ⟨by simpa using hS1, fun h => by simpa using h h0⟩ h1

end Examples.PairLosesRelevance

end Cascade.Support.Relevance

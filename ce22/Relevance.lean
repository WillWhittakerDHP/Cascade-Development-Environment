import Cascade.Support
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

/-!
# CE-22 — relevance is decided by maximal witnesses (finite catalogues)

A **witness** is an admissible situation `m ∈ base` answering in `X`; its **compliance set** is the set of
catalogue premises it satisfies.  In a finite catalogue, a premise `p` is relevant (lies in some support)
iff some witness whose compliance set is ⊆-maximal among witnesses violates `p`.

Consequence: over a listed background, relevance is decided by comparing the compliance sets of the
listed witnesses pairwise, polynomially in `|bs|·|C|`, without enumerating supports.  This is the
formal core of research record fmp8x8y8 (argued there).  Not adopted.
-/

namespace CE22.Relevance
open Cascade.Support Classical

variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {X : Set A}

/-- **Relevance by maximal witnesses.** -/
theorem relevant_iff_maximal_witness (C : Finset P) {p : P} :
    Relevant base prem q X ↑C p ↔ p ∈ C ∧ ∃ m ∈ base, q m ∈ X ∧ ¬ prem p m ∧
      ∀ m' ∈ base, q m' ∈ X → (∀ r ∈ C, prem r m → prem r m') → ∀ r ∈ C, prem r m' → prem r m := by
  constructor
  · rintro ⟨S, hS, hpS⟩
    have hpC : p ∈ C := hS.1 hpS
    have hnx := hS.remove_member hpS
    unfold Excludes at hnx
    push Not at hnx
    obtain ⟨m0, hm0, hX0⟩ := hnx
    let T : M → Finset P := fun m => C.filter (fun r => prem r m)
    let s : Finset (Finset P) :=
      C.powerset.filter (fun B => ∃ m ∈ base, q m ∈ X ∧ T m0 ⊆ T m ∧ B = T m)
    have hs : s.Nonempty :=
      ⟨T m0, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _),
        m0, hm0.1, hX0, Finset.Subset.refl _, rfl⟩⟩
    obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image s Finset.card hs
    obtain ⟨-, m, hm, hXm, h0m, rfl⟩ := Finset.mem_filter.1 hB
    refine ⟨hpC, m, hm, hXm, fun hp => ?_, fun m' hm' hXm' hsub r hr hr' => ?_⟩
    · refine hS.2.1 m ⟨hm, fun r hr => ?_⟩ hXm
      by_cases hrp : r = p
      · subst hrp; exact hp
      · have h1 : r ∈ T m0 := Finset.mem_filter.2 ⟨hS.1 hr, hm0.2 r ⟨hr, hrp⟩⟩
        exact (Finset.mem_filter.1 (h0m h1)).2
    · have hTsub : T m ⊆ T m' := fun r hr =>
        Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hr).1,
          hsub r (Finset.mem_filter.1 hr).1 (Finset.mem_filter.1 hr).2⟩
      have hin : T m' ∈ s := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _),
        m', hm', hXm', Finset.Subset.trans h0m hTsub, rfl⟩
      have heq : T m = T m' := Finset.eq_of_subset_of_card_le hTsub (hmax _ hin)
      have h2 : r ∈ T m' := Finset.mem_filter.2 ⟨hr, hr'⟩
      rw [← heq] at h2
      exact (Finset.mem_filter.1 h2).2
  · rintro ⟨hpC, m, hm, hXm, hpm, hmax⟩
    let B : Finset P := C.filter (fun r => prem r m)
    have hBx : ¬ Excludes base prem q X ↑B :=
      fun h => h m ⟨hm, fun r hr => (Finset.mem_filter.1 hr).2⟩ hXm
    have hIx : Excludes base prem q X ↑(insert p B) := by
      intro m' hm' hXm'
      have hsub : ∀ r ∈ C, prem r m → prem r m' := fun r hr hrm =>
        hm'.2 r (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hr, hrm⟩))
      exact hpm (hmax m' hm'.1 hXm' hsub p hpC (hm'.2 p (Finset.mem_insert_self p B)))
    have hIC : (↑(insert p B) : Set P) ⊆ ↑C := by
      intro r hr
      rcases Finset.mem_insert.1 hr with rfl | hr
      · exact hpC
      · exact (Finset.mem_filter.1 hr).1
    obtain ⟨S, hSI, hS⟩ := exists_support (insert p B) hIC hIx
    refine ⟨↑S, hS, ?_⟩
    by_contra hpS
    apply hBx
    refine hS.2.1.mono fun r hr => ?_
    rcases Finset.mem_insert.1 (hSI hr) with rfl | h
    · exact absurd hr hpS
    · exact h

end CE22.Relevance

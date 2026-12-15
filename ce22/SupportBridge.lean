import Cascade.Language.Explain

/-!
# CE-22 bridge: `Listed.explain` returns supports in the sense of `Cascade.Support`

In release 1.0.1 `Cascade.Language.Listed.explain_sound` states its clauses in list/Boolean
vocabulary and never mentions `Cascade.Support.IsSupport`; `Cascade.Support.shrink_isSupport` has no
user.  These lemmas connect the two, and place `IsSupport` in Mathlib's `Minimal` vocabulary.
-/

namespace CE22
open Cascade Cascade.Support Cascade.Language

variable {σ : Signature}

/-- The listed exclusion test is `Cascade.Support.Excludes` over the listed tables. -/
theorem listed_excludes_iff (L : Listed σ) (q : Question σ) (X : Cascade.Ans → Bool) (S : List ℕ) :
    L.excludes q X S = true ↔
      Excludes {T | T ∈ L.tables} (fun i T => L.premise i T = true) (fun T => T.answer q)
        {a | X a = true} {i | i ∈ S} :=
  excludesB_iff _ _ _ _ _

/-- Whenever the full constraint list excludes `X`, the deletion filter as `explain` runs it returns a
support (in the sense of `Cascade.Support.IsSupport`) within the catalogue of constraint indices. -/
theorem listed_shrink_isSupport (L : Listed σ) (q : Question σ) (X : Cascade.Ans → Bool)
    (h : L.excludes q X (List.range L.constraints.length) = true) :
    IsSupport {T | T ∈ L.tables} (fun i T => L.premise i T = true) (fun T => T.answer q)
      {a | X a = true} {i | i ∈ List.range L.constraints.length}
      {i | i ∈ shrink (L.excludes q X) [] (List.range L.constraints.length)} :=
  shrink_isSupport L.tables L.premise (fun T => T.answer q) X h

/-- **The support of a `determined` explanation is a support of the exclusion of the other answers**,
proved from the public contract `explain_sound` alone. -/
theorem explain_determined_isSupport (L : Listed σ) (q : Question σ) {a : Cascade.Ans}
    {S : List ℕ} {W : Table σ} (h : L.explain q = .determined a S W) :
    IsSupport {T | T ∈ L.tables} (fun i T => L.premise i T = true) (fun T => T.answer q)
      {b | (b != a) = true} {i | i ∈ List.range L.constraints.length} {i | i ∈ S} := by
  have hs := L.explain_sound q
  rw [h] at hs
  obtain ⟨-, -, -, -, hlt, hall, hmin⟩ := hs
  have hx : Excludes {T | T ∈ L.tables} (fun i T => L.premise i T = true) (fun T => T.answer q)
      {b | (b != a) = true} {i | i ∈ S} := by
    rw [← listed_excludes_iff, Listed.excludes_iff]
    intro T hT hS
    simpa using hall T hT hS
  refine (isSupport_iff_single (fun i hi => List.mem_range.2 (hlt i hi)) hx).2 fun i hi hx' => ?_
  obtain ⟨T, hT, hadm, hne⟩ := hmin i hi
  have hx'' : Excludes {T | T ∈ L.tables} (fun i T => L.premise i T = true) (fun T => T.answer q)
      {b | (b != a) = true} {j | j ∈ S.filter (· ≠ i)} :=
    hx'.mono fun j hj => by
      exact List.mem_filter.2 ⟨hj.1, by simpa using hj.2⟩
  rw [← listed_excludes_iff, Listed.excludes_iff] at hx''
  have := hx'' T hT hadm
  simp [hne] at this

/-- **A support is a minimal element of the exclusion up-set lying in the catalogue** (Mathlib's
`Minimal`); this places `IsSupport` in Mathlib's order vocabulary. -/
theorem isSupport_iff_minimal {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A}
    {X : Set A} {C S : Set P} :
    IsSupport base prem q X C S ↔ S ⊆ C ∧ Minimal (Excludes base prem q X) S := by
  constructor
  · rintro ⟨hSC, hx, hmin⟩
    refine ⟨hSC, hx, fun T hT hTS => ?_⟩
    by_contra hST
    exact hmin T (Set.ssubset_iff_subset_ne.2 ⟨hTS, fun e => hST (e ▸ le_rfl)⟩) hT
  · rintro ⟨hSC, hx, hmin⟩
    exact ⟨hSC, hx, fun T hT hxT => hT.2 (hmin hxT hT.1)⟩

end CE22

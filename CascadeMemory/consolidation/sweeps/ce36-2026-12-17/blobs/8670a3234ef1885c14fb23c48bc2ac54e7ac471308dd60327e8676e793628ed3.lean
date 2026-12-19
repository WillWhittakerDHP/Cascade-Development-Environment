import Cascade.Language.Explain

/-! CE-22 APP-V4 reference solution: the determined explanation of a listed verdict is a
`Cascade.Support` support, and the constraints lying in every support are exactly those whose
single removal lets a listed table answer otherwise. -/

namespace CE22
open Cascade.Language Cascade.Support

variable {σ : Signature}

/-- Exclusion over the listed tables, with constraint indices as premises, read as `admitsAt`. -/
theorem excludes_listed_iff (L : Listed σ) (q : Question σ) (X : Set Cascade.Ans) (S : List ℕ) :
    Excludes {T | T ∈ L.tables} (fun i T => L.premise i T = true) (fun T => T.answer q) X {i | i ∈ S} ↔
      ∀ T ∈ L.tables, L.admitsAt S T = true → T.answer q ∉ X := by
  simp only [Excludes, fam, Set.mem_ofPred_eq, Listed.admitsAt, List.all_eq_true]
  constructor
  · intro h T hT hS; exact h T ⟨hT, hS⟩
  · rintro h T ⟨hT, hS⟩; exact h T hT hS

theorem setOf_filter_ne (S : List ℕ) (i : ℕ) :
    ({j | j ∈ S.filter (· ≠ i)} : Set ℕ) = {j | j ∈ S} \ {i} := by
  ext j; simp

/-- **(A)** The constraint set of a determined explanation is a support of the exclusion of the
other answers, within the catalogue of all constraints. -/
theorem explain_determined_isSupport (L : Listed σ) (q : Question σ) {a : Cascade.Ans}
    {S : List ℕ} {W : Table σ} (h : L.explain q = .determined a S W) :
    IsSupport {T | T ∈ L.tables} (fun i T => L.premise i T = true) (fun T => T.answer q)
      {b | b ≠ a} {i | i < L.constraints.length} {i | i ∈ S} := by
  have hs := Listed.explain_sound L q
  rw [h] at hs
  obtain ⟨-, -, -, -, hsub, hexc, hmin⟩ := hs
  have hx : Excludes {T | T ∈ L.tables} (fun i T => L.premise i T = true) (fun T => T.answer q)
      {b | b ≠ a} {i | i ∈ S} :=
    (excludes_listed_iff L q _ S).2 fun T hT hS hne => hne (hexc T hT hS)
  refine (isSupport_iff_single (fun i hi => hsub i hi) hx).2 fun i hi hx' => ?_
  rw [← setOf_filter_ne, excludes_listed_iff] at hx'
  obtain ⟨T, hT, hS, hne⟩ := hmin i hi
  exact hx' T hT hS hne

/-- **(B)** Within the catalogue of all constraints, a constraint lies in every support of a
determined explanation's exclusion iff some listed table satisfying all the other constraints
answers otherwise. -/
theorem mem_every_support_iff (L : Listed σ) (q : Question σ) {a : Cascade.Ans}
    {S : List ℕ} {W : Table σ} (h : L.explain q = .determined a S W) {i : ℕ}
    (hi : i < L.constraints.length) :
    (∀ S' : Set ℕ, IsSupport {T | T ∈ L.tables} (fun i T => L.premise i T = true)
        (fun T => T.answer q) {b | b ≠ a} {i | i < L.constraints.length} S' → i ∈ S') ↔
      ∃ T ∈ L.tables, L.admitsAt ((List.range L.constraints.length).filter (· ≠ i)) T = true ∧
        T.answer q ≠ a := by
  have hC : ({i | i < L.constraints.length} : Set ℕ) = ↑(Finset.range L.constraints.length) := by
    ext j; simp
  have hsup := explain_determined_isSupport L q h
  have hxC : Excludes {T | T ∈ L.tables} (fun i T => L.premise i T = true) (fun T => T.answer q)
      {b | b ≠ a} ↑(Finset.range L.constraints.length) := by
    rw [← hC]; exact hsup.2.1.mono hsup.1
  have key := essential_iff_forall_support (C := Finset.range L.constraints.length) hxC (p := i)
  rw [hC]
  have hiC : i ∈ Finset.range L.constraints.length := Finset.mem_range.2 hi
  rw [show (∀ S' : Set ℕ, IsSupport _ _ _ _ _ S' → i ∈ S') ↔ Essential {T | T ∈ L.tables}
      (fun i T => L.premise i T = true) (fun T => T.answer q) {b | b ≠ a}
      ↑(Finset.range L.constraints.length) i from
    ⟨fun hall => key.2 ⟨hiC, hall⟩, fun he => (key.1 he).2⟩]
  have hrange : (↑(Finset.range L.constraints.length) : Set ℕ) \ {i} =
      {j | j ∈ (List.range L.constraints.length).filter (· ≠ i)} := by
    ext j; simp
  constructor
  · rintro ⟨-, -, hn⟩
    rw [hrange, excludes_listed_iff] at hn
    push Not at hn
    obtain ⟨T, hT, hA, hb⟩ := hn
    exact ⟨T, hT, hA, hb⟩
  · rintro ⟨T, hT, hA, hb⟩
    refine ⟨hiC, hxC, fun hx => ?_⟩
    rw [hrange, excludes_listed_iff] at hx
    exact hx T hT hA hb

end CE22

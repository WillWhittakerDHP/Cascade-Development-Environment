import Cascade.Support
import Cascade.Language.Explain

/-!
Verbatim copy of section C8 of RECOVERIES/B1-A04/Critic1.lean at
exp:f90a81847a102dd794223a259a922b96a2686457 (file sha256 3f7c9fe9…c370), names unchanged, so that
B1-B90 corollaries can import it. Only the C6/C7 sections (unrelated) are omitted. The original was
compiled at its pinned commit by inspect_experimental in workspace b1b90-ch12.
-/

namespace B1A04C1
open Cascade.Language Cascade.Support

variable {σ : Signature}

theorem isSupport_of_listed (L : Listed σ) (q : Question σ) (X : Cascade.Ans → Bool) (S : List ℕ)
    (hsub : ∀ i ∈ S, i < L.constraints.length)
    (hex : ∀ T ∈ L.tables, L.admitsAt S T = true → X (T.answer q) = false)
    (hmin : ∀ i ∈ S, ∃ T ∈ L.tables, L.admitsAt (S.filter (· ≠ i)) T = true ∧ X (T.answer q) = true) :
    IsSupport {m | m ∈ L.tables} (fun p m => L.premise p m = true) (fun T => T.answer q)
      {a | X a = true} {p | p < L.constraints.length} {p | p ∈ S} := by
  have hx : Excludes {m | m ∈ L.tables} (fun p m => L.premise p m = true) (fun T => T.answer q)
      {a | X a = true} {p | p ∈ S} :=
    (excludesB_iff _ _ _ _ _).1 ((Listed.excludes_iff L q X S).2 hex)
  refine (isSupport_iff_single (fun p hp => hsub p hp) hx).2 fun i hi hx' => ?_
  obtain ⟨T, hT, hadm, hX⟩ := hmin i hi
  have hfam : T ∈ fam {m | m ∈ L.tables} (fun p m => L.premise p m = true) ({p | p ∈ S} \ {i}) := by
    refine ⟨hT, fun p hp => ?_⟩
    have := List.all_eq_true.1 hadm p (List.mem_filter.2 ⟨hp.1, by simpa using hp.2⟩)
    exact this
  have := hx' T hfam
  exact this hX

theorem explain_isSupport (L : Listed σ) (q : Question σ) :
    match L.explain q with
    | .noAdmissible c => IsSupport {m | m ∈ L.tables} (fun p m => L.premise p m = true)
        (fun T => T.answer q) Set.univ {p | p < L.constraints.length} {p | p ∈ c}
    | .determined a S _ => IsSupport {m | m ∈ L.tables} (fun p m => L.premise p m = true)
        (fun T => T.answer q) {b | b ≠ a} {p | p < L.constraints.length} {p | p ∈ S}
    | .underdetermined ws S => IsSupport {m | m ∈ L.tables} (fun p m => L.premise p m = true)
        (fun T => T.answer q) {b | ¬ ∃ W, (b, W) ∈ ws} {p | p < L.constraints.length} {p | p ∈ S} := by
  classical
  have hs := Listed.explain_sound L q
  split
  · rename_i c h
    rw [h] at hs
    obtain ⟨-, hsub, hno, hmin⟩ := hs
    have := isSupport_of_listed L q (fun _ => true) c hsub
      (fun T hT hS => by rw [hno T hT] at hS; exact absurd hS (by decide))
      (fun i hi => let ⟨T, hT, h⟩ := hmin i hi; ⟨T, hT, h, rfl⟩)
    simpa using this
  · rename_i a S W h
    rw [h] at hs
    obtain ⟨-, -, -, -, hsub, hdet, hmin⟩ := hs
    have := isSupport_of_listed L q (fun b => decide (b ≠ a)) S hsub
      (fun T hT hS => by simpa using hdet T hT hS)
      (fun i hi => let ⟨T, hT, h, hne⟩ := hmin i hi; ⟨T, hT, h, by simpa using hne⟩)
    simpa using this
  · rename_i ws S h
    rw [h] at hs
    obtain ⟨-, -, -, hsub, hwit, hmin⟩ := hs
    have := isSupport_of_listed L q (fun b => decide (¬ ∃ W, (b, W) ∈ ws)) S hsub
      (fun T hT hS => by simpa using hwit T hT hS)
      (fun i hi => let ⟨T, hT, h, hn⟩ := hmin i hi; ⟨T, hT, h, by simpa using hn⟩)
    simpa using this

end B1A04C1

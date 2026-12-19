import Cascade.Bracket
import Cascade.Support
import Cascade.Language.Canonical
import Cascade.Language.Locality
import Cascade.Language.Explain

/-!
# B1-A04 critic-1 — checks on the lead's C6, C7, C8

Research Lean, not adopted.  Cascade 1.0.1.
-/

namespace B1A04C1

section C6
variable {M : Type*}

/-- **C6, sharpened: `True ∈ Q` is idle.**  For a nonempty finite list and a conjunction-closed
class, meet-closed possibility gives a member deciding possibility. -/
theorem member_decider_of_meet_closed {Q : Set (M → Prop)}
    (hQ : ∀ q ∈ Q, ∀ q' ∈ Q, (fun x => q x ∧ q' x) ∈ Q) (Γ : List M) (hne : Γ ≠ [])
    (hP : ∀ q ∈ Q, ∀ q' ∈ Q, (∃ m ∈ Γ, q m) → (∃ m ∈ Γ, q' m) → ∃ m ∈ Γ, q m ∧ q' m) :
    ∃ t ∈ Γ, ∀ q ∈ Q, (∃ m ∈ Γ, q m) ↔ q t := by
  classical
  by_contra hno
  have hbad : ∀ m ∈ Γ, ∃ q ∈ Q, (∃ m' ∈ Γ, q m') ∧ ¬ q m := by
    intro m hm
    by_contra hc
    apply hno
    refine ⟨m, hm, fun q hq => ⟨fun hp => ?_, fun hqm => ⟨m, hm, hqm⟩⟩⟩
    by_contra hqm
    exact hc ⟨q, hq, hp, hqm⟩
  have key : ∀ l : List M, l ≠ [] → (∀ m ∈ l, m ∈ Γ) →
      ∃ q ∈ Q, (∃ m' ∈ Γ, q m') ∧ ∀ m ∈ l, ¬ q m := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a l ih =>
      intro _ hl
      obtain ⟨q', hq', hpq', hna⟩ := hbad a (hl a List.mem_cons_self)
      by_cases hl0 : l = []
      · subst hl0
        exact ⟨q', hq', hpq', fun m hm => by
          rcases List.mem_cons.1 hm with rfl | hm
          · exact hna
          · exact absurd hm List.not_mem_nil⟩
      obtain ⟨q, hq, hpq, hnl⟩ := ih hl0 fun m hm => hl m (List.mem_cons_of_mem _ hm)
      refine ⟨_, hQ q hq q' hq', hP q hq q' hq' hpq hpq', ?_⟩
      intro m hm hc
      rcases List.mem_cons.1 hm with rfl | hm
      · exact hna hc.2
      · exact hnl m hm hc.1
  obtain ⟨q, -, ⟨m, hm, hqm⟩, hall⟩ := key Γ hne fun m hm => hm
  exact hall m hm hqm

/-- **C6, finiteness is needed.**  On `ℕ` with the class of up-rays `{x | n ≤ x}` (contains `True`,
closed under conjunction), possibility over all of `ℕ` is meet-closed, yet no point decides
possibility. -/
theorem no_decider_infinite :
    let Q : Set (ℕ → Prop) := {q | ∃ n, q = fun x => n ≤ x}
    (fun _ => True) ∈ Q ∧ (∀ q ∈ Q, ∀ q' ∈ Q, (fun x => q x ∧ q' x) ∈ Q) ∧
    (∀ q ∈ Q, ∀ q' ∈ Q, (∃ m ∈ (Set.univ : Set ℕ), q m) → (∃ m ∈ (Set.univ : Set ℕ), q' m) →
        ∃ m ∈ (Set.univ : Set ℕ), q m ∧ q' m) ∧
    ¬ ∃ t : ℕ, ∀ q ∈ Q, (∃ m ∈ (Set.univ : Set ℕ), q m) ↔ q t := by
  intro Q
  refine ⟨⟨0, funext fun x => propext ⟨fun _ => Nat.zero_le x, fun _ => trivial⟩⟩, ?_, ?_, ?_⟩
  · rintro q ⟨n, rfl⟩ q' ⟨n', rfl⟩
    exact ⟨max n n', funext fun x => propext (by simp [max_le_iff])⟩
  · rintro q ⟨n, rfl⟩ q' ⟨n', rfl⟩ - -
    exact ⟨max n n', trivial, le_max_left _ _, le_max_right _ _⟩
  · rintro ⟨t, ht⟩
    have := (ht _ ⟨t + 1, rfl⟩).1 ⟨t + 1, trivial, le_rfl⟩
    exact Nat.lt_irrefl t this

end C6

section C7
open Cascade.Language Cascade.Language.OddCycle

/-- **C7's docstring: the infinite analogue fails *relative to the family*, but the cited witness
`OddCycle.upset_not_definable` is about definability over all interpretations.**  This is the
relative witness: in the family `odd cycles ∪ {edge}`, the up-set of the odd cycles is upward closed
within the family, yet no positive existential sentence agrees with it on the family. -/
theorem relative_not_definable :
    let Γ : Set (Interp sig ℕ) := family ∪ {edge.toInterp}
    let P : Interp sig ℕ → Prop := fun I => ∃ J ∈ family, HomLE J I
    (∀ x ∈ Γ, ∀ y ∈ Γ, HomLE x y → P x → P y) ∧
      ¬ ∃ φ : Formula sig, φ.PosEx ∧ ∀ I ∈ Γ, (sat I Assign.empty φ ↔ P I) := by
  intro Γ P
  refine ⟨fun x _ y _ hxy ⟨J, hJ, hJx⟩ => ?_, ?_⟩
  · obtain ⟨f⟩ := hJx; obtain ⟨g⟩ := hxy; exact ⟨J, hJ, ⟨g.comp f⟩⟩
  · rintro ⟨φ, hφ, hdef⟩
    have hall : ∀ I ∈ family, sat I Assign.empty φ := fun I hI =>
      (hdef I (Or.inl hI)).2 ⟨I, hI, HomLE.refl I⟩
    have hedge := (forall_iff φ hφ).1 hall
    obtain ⟨J, hJ, hJe⟩ := (hdef _ (Or.inr rfl)).1 hedge
    exact not_bottoms ⟨edge_le, J, hJ, hJe⟩

end C7

section C8
open Cascade.Language Cascade.Support

variable {σ : Signature}

/-- Single-deletion data on a listed family, as `Listed.Explanation.Sound` states it, is a
Chapter 9 support (`Cascade.Support.IsSupport`) of the exclusion of `X`, with the listed tables as
background and the constraint indices below `n` as catalogue. -/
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

/-- **Every returned set of `Listed.explain` is a Chapter 9 support.** -/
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

end C8
end B1A04C1

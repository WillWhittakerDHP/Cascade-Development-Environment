import CascadeMemory.Dynamics.Reactions.OrthogonalSteps
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation

/-!
# Cycles of influence and the number of consistent steps

For finitely many events, a reaction with no negative cycle of influence at a stimulus has at least one
consistent step there (`exists_consistent_of_no_negative_cycle`), and one with no positive cycle has at most one
(`consistent_unique_of_no_positive_cycle`).  Every influence in a broadcast composite is an influence of the same sign
in a member (`Influence.of_union`).  Influences in a monotone reaction keep the sign, so it has no negative cycle
(`sign_eq_of_monotone`).  Neither hypothesis can be dropped: `Paradox.no_consistent` has a negative cycle and no
consistent step, `Selfish.two_consistent` a positive cycle and two.
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Reactions

open Relation
open scoped Classical in
/-- Signed influence of one event on the emission of another: at some set of present events, adding `p.1`
changes whether `q.1` is emitted.  The signs `p.2` and `q.2` agree when the change makes `q.1` present and differ
when it makes `q.1` absent.  A positive cycle is a closed path on which each event keeps one sign; a path from
`(i, s)` to `(i, !s)` contains a negative cycle. -/
def Influence {Ev : Type} (F : Set Ev → Set Ev) (p q : Ev × Bool) : Prop :=
  ∃ X, p.1 ∉ X ∧ ¬ (q.1 ∈ F X ↔ q.1 ∈ F (insert p.1 X)) ∧ (p.2 = q.2 ↔ q.1 ∈ F (insert p.1 X))

variable {Ev : Type} {F : Set Ev → Set Ev} {E : Set Ev}

theorem Influence.flip {p q : Ev × Bool} (h : Influence F p q) : Influence F (p.1, !p.2) (q.1, !q.2) := by
  simpa [Influence] using h

theorem sign_eq_of_monotone (hF : Monotone F) {p q : Ev × Bool} (h : TransGen (Influence F) p q) : p.2 = q.2 := by
  have key {p q : Ev × Bool} : Influence F p q → p.2 = q.2 := fun ⟨X, _, hn, hs⟩ =>
    hs.2 (by_contra fun hc => hn (iff_of_false (fun hX => hc (hF (Set.subset_insert p.1 X) hX)) hc))
  induction h with
  | single h => exact key h
  | tail _ h ih => exact ih.trans (key h)

theorem Influence.of_union {G : Set Ev → Set Ev} {p q : Ev × Bool} (h : Influence (fun X => F X ∪ G X) p q) :
    Influence F p q ∨ Influence G p q := by
  obtain ⟨X, hp, hX, hs⟩ := h
  simp only [Set.mem_union] at hX hs
  by_cases hF : q.1 ∈ F X ↔ q.1 ∈ F (insert p.1 X)
  · exact .inr ⟨X, hp, by tauto, by tauto⟩
  · by_cases hG : q.1 ∈ G X ↔ q.1 ∈ G (insert p.1 X)
    · exact .inl ⟨X, hp, hF, by tauto⟩
    · by_cases h' : q.1 ∈ F (insert p.1 X)
      exacts [.inl ⟨X, hp, hF, by tauto⟩, by
        by_cases h'' : q.1 ∈ G (insert p.1 X)
        exacts [.inr ⟨X, hp, hG, by tauto⟩, .inl ⟨X, hp, hF, by tauto⟩]]

open scoped Classical in
theorem exists_influence [Finite Ev] {X Y : Set Ev} {i : Ev} (h : ¬ (i ∈ F X ↔ i ∈ F Y)) :
    ∃ j, ¬ (j ∈ X ↔ j ∈ Y) ∧ Influence F (j, decide (j ∈ Y)) (i, decide (i ∈ F Y)) := by
  induction hn : {j | ¬ (j ∈ X ↔ j ∈ Y)}.ncard using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    obtain ⟨j, hj⟩ : ∃ j, ¬ (j ∈ X ↔ j ∈ Y) := by
      by_contra! hc; exact h (by rw [Set.ext hc])
    -- move `X` one event closer to `Y`
    let X' : Set Ev := {k | if k = j then k ∈ Y else k ∈ X}
    by_cases hX : i ∈ F X' ↔ i ∈ F Y
    · refine ⟨j, hj, ?_⟩
      by_cases hY : j ∈ Y
      · have hjX : j ∉ X := by tauto
        have : insert j X = X' := by ext k; by_cases hk : k = j <;> simp [X', hk, hY]
        refine ⟨X, hjX, by rw [this]; tauto, by simp only [this, hY]; simp; tauto⟩
      · have hjX : j ∈ X := by tauto
        have : insert j X' = X := by ext k; by_cases hk : k = j <;> simp [X', hk, hjX]
        refine ⟨X', by simp [X', hY], by rw [this]; tauto, by simp only [this, hY]; simp; tauto⟩
    · have hs k : ¬ (k ∈ X' ↔ k ∈ Y) → ¬ (k ∈ X ↔ k ∈ Y) := by
        by_cases hkj : k = j <;> simp [X', hkj]
      obtain ⟨k, hk, hi⟩ := ih _ (hn ▸ Set.ncard_lt_ncard
        ((Set.ssubset_iff_of_subset (s := {k | ¬ (k ∈ X' ↔ k ∈ Y)})
          (t := {k | ¬ (k ∈ X ↔ k ∈ Y)}) hs).2 ⟨j, hj, by simp [X']⟩)) hX rfl
      exact ⟨k, hs k hk, hi⟩

theorem consistent_unique_of_no_positive_cycle [Finite Ev]
    (h : ∀ (s : Ev → Bool) i, ¬ TransGen (fun j i => Influence (stepMap F E) (j, s j) (i, s i)) i i)
    {G H : Set Ev} (hG : Consistent F E G) (hH : Consistent F E H) : G = H := by
  classical
  let r := TransGen (fun j i => Influence (stepMap F E) (j, decide (j ∈ H)) (i, decide (i ∈ H)))
  have : IsTrans _ r := ⟨fun _ _ _ => TransGen.trans⟩
  have : Std.Irrefl r := ⟨h _⟩
  refine Set.ext fun i => ?_
  induction i using (Finite.wellFounded_of_trans_of_irrefl r).induction with
  | _ i ih =>
    by_contra hc
    have e : stepMap F E H = H := hH.symm
    obtain ⟨j, hj, hi⟩ := exists_influence (F := stepMap F E) (X := G) (Y := H) (i := i)
      (by rwa [e, show stepMap F E G = G from hG.symm])
    exact hj (ih j (.single (by rw [e] at hi; exact hi)))

theorem exists_consistent_of_no_negative_cycle [Finite Ev]
    (h : ∀ i, ¬ TransGen (Influence (stepMap F E)) (i, true) (i, false)) : ∃ G, Consistent F E G := by
  classical
  generalize hf : stepMap F E = f at h
  suffices ∃ G, ∀ i, i ∈ f G ↔ i ∈ G by
    obtain ⟨G, hG⟩ := this
    exact ⟨G, (by rw [← hf] at hG; exact (Set.ext hG).symm)⟩
  let R := ReflTransGen (Influence f)
  have flip {p q} (hpq : R p q) : R (p.1, !p.2) (q.1, !q.2) := by
    induction hpq with
    | refl => exact .refl
    | tail _ hq ih => exact ih.tail hq.flip
  have neg {i s} : ¬ R (i, s) (i, !s) := fun hi => by
    cases s
    · exact h i ((reflTransGen_iff_eq_or_transGen.1 (flip hi)).resolve_left (by simp))
    · exact h i ((reflTransGen_iff_eq_or_transGen.1 hi).resolve_left (by simp))
  -- a largest set of events closed under influence on which some `X` is consistent
  obtain ⟨D, ⟨hD, X, hX⟩, hmax⟩ := (Set.toFinite {D : Set Ev | (∀ p q, Influence f p q → q.1 ∈ D → p.1 ∈ D) ∧
    ∃ X, ∀ i ∈ D, i ∈ f X ↔ i ∈ X}).exists_maximal ⟨∅, by simp, ∅, by simp⟩
  by_cases hU : ∀ i, i ∈ D
  · exact ⟨X, fun i => hX i (hU i)⟩
  exfalso
  -- an event `r` outside `D` reached, among events outside `D`, only by those it reaches; `C` is its component
  let reach (j i : Ev) := ∃ s, R (j, s) (i, true)
  have rtrans {a b c} : reach a b → reach b c → reach a c := by
    rintro ⟨s, hs⟩ ⟨t, ht⟩
    cases t
    · exact ⟨!s, (flip hs).trans ht⟩
    · exact ⟨s, hs.trans ht⟩
  obtain ⟨r, hr, hmin⟩ : ∃ r ∉ D, ∀ j ∉ D, reach j r → reach r j := by
    let lt (j i : Ev) := reach j i ∧ ¬ reach i j
    have : IsTrans _ lt := ⟨fun a b c hab hbc => ⟨rtrans hab.1 hbc.1, fun hc => hab.2 (rtrans hbc.1 hc)⟩⟩
    have : Std.Irrefl lt := ⟨fun _ h => h.2 h.1⟩
    push Not at hU
    obtain ⟨r, hr, hm⟩ := (Finite.wellFounded_of_trans_of_irrefl lt).has_min Dᶜ hU
    exact ⟨r, hr, fun j hj h => by_contra fun hc => hm j hj ⟨h, hc⟩⟩
  let C : Set Ev := {j | j ∉ D ∧ reach j r}
  let σ (j : Ev) : Bool := decide (R (r, true) (j, true))
  have hσ {j s} (hj : j ∈ C) (hs : R (r, true) (j, s)) : s = σ j := by
    cases s
    · refine (decide_eq_false fun ht => ?_).symm
      obtain ⟨t, h⟩ := hj.2
      cases t
      · exact neg ((flip ht).trans h)
      · exact neg ((flip hs).trans h)
    · exact (decide_eq_true hs).symm
  have hr' {j} (hj : j ∈ C) : R (r, true) (j, σ j) := by
    obtain ⟨s, hs⟩ := hmin j hj.1 hj.2
    cases s
    · exact hσ hj (flip hs) ▸ flip hs
    · exact hσ hj hs ▸ hs
  have sign {j i s s'} (hj : j ∈ C) (hi : i ∈ C) (hji : Influence f (j, s) (i, s')) :
      s = s' ↔ σ j = σ i := by
    by_cases hs : s = σ j
    · rw [← hσ hi ((hr' hj).tail (hs ▸ hji)), hs]
    · have := hσ hi ((hr' hj).tail (by simpa [Bool.eq_not.2 hs] using hji.flip))
      rw [← this, Bool.eq_not.2 hs]; cases σ j <;> cases s' <;> simp
  -- up to the signs `σ` the reaction is monotone on `C`, the rest being held at `X`
  let XC (A : Set Ev) : Set Ev := {j | if j ∈ C then (j ∈ A ↔ σ j) else j ∈ X}
  let Φ : Set Ev →o Set Ev := ⟨fun A => {i | i ∈ C ∧ (i ∈ f (XC A) ↔ σ i)}, fun A B hAB i ⟨hi, hA⟩ => by
    refine ⟨hi, by_contra fun hB => ?_⟩
    obtain ⟨j, hj, hji⟩ := exists_influence (F := f) (X := XC A) (Y := XC B) (i := i) (by tauto)
    have hjC : j ∈ C := by by_contra hc; simp [XC, hc] at hj
    have := sign hjC hi hji
    have := @hAB j
    simp only [XC, Set.mem_setOf_eq, hjC, if_true] at *
    cases hj' : σ j <;> cases hi' : σ i <;> simp_all⟩
  have hfix := Set.ext_iff.1 (OrderHom.map_lfp Φ)
  set A := OrderHom.lfp Φ
  have hsub := hmax (y := D ∪ C) ⟨fun p q hpq hq => ?_, XC A, fun i hi => ?_⟩ Set.subset_union_left
  · exact hr (hsub (.inr ⟨hr, true, .refl⟩))
  · by_cases hp : p.1 ∈ D
    · exact .inl hp
    rcases hq with hq | ⟨-, hq⟩
    · exact .inl (hD p q hpq hq)
    · exact .inr ⟨hp, rtrans (by
        obtain ⟨j, s⟩ := p; obtain ⟨i, t⟩ := q
        cases t
        exacts [⟨!s, .single hpq.flip⟩, ⟨s, .single hpq⟩]) hq⟩
  · by_cases hiC : i ∈ C
    · have := hfix i
      change (i ∈ C ∧ (i ∈ f (XC A) ↔ σ i)) ↔ i ∈ A at this
      simp only [XC, Set.mem_setOf_eq, hiC, if_true, true_and] at this ⊢
      tauto
    · have hiD := hi.resolve_right hiC
      have hXD : i ∈ XC A ↔ i ∈ X := by simp [XC, hiC]
      rw [hXD, ← hX i hiD]
      by_contra hc
      obtain ⟨j, hj, hji⟩ := exists_influence (F := f) (X := XC A) (Y := X) hc
      have hjD := hD _ _ hji hiD
      exact hj (by simp [XC, show j ∉ C from fun h => h.1 hjD])

end Cascade.Dynamics.Reactions

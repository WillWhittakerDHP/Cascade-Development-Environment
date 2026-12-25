import CascadeMemory.ChoiceSystem.Simulation.Examples.CountdownRanking
import CascadeMemory.ChoiceSystem.Viability.FiniteHistories

/-!
# What histories of labels say about viability

Viability can be read off a label on the states when the label is a simulation in both directions onto a law on labels
(`ChoiceSystem.Simulation.V_eq_preimage`); this is not necessary: a system with no viable state need not have such a law
on a single label (`exists_no_label_law`).  The labels shown along histories of every finite length are not enough.
Label the original states `false` and the countdowns of `FiniteSurvival.extend` `true`.  With a countdown
available at every state, the ascending and the descending chains show from the start the same finite sequences of
labels (`same_label_histories`), and have the same horizons, but the start is viable only in the first
(`same_horizons`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Horizons.LabelHistories

open ChoiceSystem.Predecessor ChoiceSystem.Viability.FormedPresents FiniteSurvival
open ChoiceSystem.Simulation.Examples

/-- Start `none` with a choice into each `R i = some i`, and `R i → R (i + 1)`. -/
def ascending : ChoiceSys (Option ℕ) ℕ where
  adm := Set.univ
  en s c := match s with
    | none => True
    | some k => c = k + 1
  resp _ c := {some c}

theorem same_horizons :
    (∀ n, iter (extend ascending) n = iter (extend DescendingChains.M) n) ∧
      .inl none ∈ V (extend ascending) ∧ .inl none ∉ V (extend DescendingChains.M) := by
  refine ⟨fun n => (stages ascending n).trans (stages DescendingChains.M n).symm, ?_,
    by simp [kernel, DescendingChains.V_eq_empty]⟩
  rw [kernel]
  refine ⟨none, (P _).le_gfp (a := Set.univ) (fun s _ => ?_) trivial, rfl⟩
  cases s with
  | none => exact ⟨trivial, 0, trivial, Set.subset_univ _⟩
  | some k => exact ⟨trivial, k + 1, rfl, Set.subset_univ _⟩

/-- The steps of a choice system: an enabled choice and one of its responses. -/
def steps {S C : Type} (M : ChoiceSys S C) : Sys S C := ⟨M.adm, fun s c t => M.en s c ∧ t ∈ M.resp s c⟩

theorem label_history_iff {S C : Type} {M : ChoiceSys S C} {s : S}
    (h : ∀ n, ∃ r, r 0 = s ∧ IsHistory (steps M) n r) (n : ℕ) (w : ℕ → Bool) :
    (∃ r, r 0 = .inl s ∧ IsHistory (steps (extend M)) n r ∧ ∀ k ≤ n, (r k).isRight = w k) ↔
      w 0 = false ∧ ∀ k < n, w k = true → w (k + 1) = true := by
  constructor
  · rintro ⟨r, h0, ⟨-, hr⟩, hw⟩
    refine ⟨by simp [← hw 0 (Nat.zero_le n), h0], fun k hk hc => ?_⟩
    rw [← hw k hk.le] at hc
    rw [← hw (k + 1) hk]
    obtain ⟨x, hx, ht⟩ := hr k hk
    generalize r k = y at *
    generalize r (k + 1) = z at *
    rcases y with y | y <;> rcases x with x | x <;> simp_all [extend]
  · rintro ⟨h0, hw⟩
    obtain ⟨r, rfl, ha, hr⟩ := h n
    refine ⟨fun k => if w k then .inr (n - k) else .inl (r k), by simp [h0], ⟨fun k hk => ?_, fun k hk => ?_⟩,
      fun k _ => by cases h : w k <;> simp [h]⟩
    · cases h : w k
      · simpa [h, steps, extend] using ha k hk
      · simp [h, steps, extend]
    · obtain ⟨x, hx, ht⟩ := hr k hk
      cases h : w k <;> cases h' : w (k + 1)
      · exact ⟨.inl x, by simpa [h, h', steps, extend] using ⟨hx, ht⟩⟩
      · exact ⟨.inr (n - (k + 1)), by simp [h, h', steps, extend]⟩
      · simp [hw k hk h] at h'
      · exact ⟨.inr (n - (k + 1)), by simp [h, h', steps, extend]; omega⟩

theorem same_label_histories (n : ℕ) (w : ℕ → Bool) :
    (∃ r, r 0 = .inl none ∧ IsHistory (steps (extend ascending)) n r ∧ ∀ k ≤ n, (r k).isRight = w k) ↔
      ∃ r, r 0 = .inl none ∧ IsHistory (steps (extend DescendingChains.M)) n r ∧
        ∀ k ≤ n, (r k).isRight = w k := by
  rw [label_history_iff, label_history_iff]
  · refine fun n => ⟨fun k => k.casesOn none fun k => some (n - k), rfl, fun _ _ => trivial, fun k hk => ?_⟩
    cases k with
    | zero => exact ⟨n, trivial, rfl⟩
    | succ k => exact ⟨n - (k + 1), show n - k = n - (k + 1) + 1 by omega, rfl⟩
  · refine fun n => ⟨fun k => k.casesOn none some, rfl, fun _ _ => trivial, fun k _ => ?_⟩
    cases k with
    | zero => exact ⟨0, trivial, rfl⟩
    | succ k => exact ⟨k + 1, rfl, rfl⟩

theorem exists_no_label_law : ∃ M : ChoiceSys Bool Unit, V M = ∅ ∧
    ¬ ∃ (D : Type) (N : ChoiceSys Unit D),
      (∀ s ∈ M.adm, ∀ c, M.en s c → ∃ c', N.en () c' ∧ N.resp () c' ⊆ (fun _ => ()) '' M.resp s c) ∧
      ∀ s ∈ M.adm, ∀ c', N.en () c' → ∃ c, M.en s c ∧ (fun _ => ()) '' M.resp s c ⊆ N.resp () c' := by
  let M : ChoiceSys Bool Unit := ⟨Set.univ, fun s _ => s = true, fun _ _ => {false}⟩
  refine ⟨M, Set.eq_empty_of_forall_notMem fun s hs => ?_, fun ⟨D, N, hf, hb⟩ => ?_⟩
  · obtain ⟨-, _, -, hr⟩ := (P M).map_gfp.ge hs
    obtain ⟨-, _, h, -⟩ := (P M).map_gfp.ge (hr rfl)
    cases h
  · obtain ⟨c', hc', -⟩ := hf true trivial () rfl
    obtain ⟨_, h, -⟩ := hb false trivial c' hc'
    cases h

end Cascade.Inquiry.Horizons.LabelHistories

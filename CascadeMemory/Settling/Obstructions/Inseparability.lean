import CascadeMemory.Settling.Strategies.Settleability

/-!
# Obstructions that no accessible test splits

`Inseparable t A Δ`: every accessible test is constant on `Δ`. If such a nonempty `Δ` inside the live
family has no common acceptable response, no strategy using tests from `A`, of any length, settles
(`not_settleable_of_obstruction`); in particular two live cases that no accessible test tells apart need a common
acceptable response (`not_settles_of_inseparable_within`).

`Examples.Uncalibrated`: situations `X × E`, where `E` says how a test behaves.  The question is settleable for each
behaviour alone (`each_behaviour_settles`), at no allowance when the behaviour is left open (`instrument_alone_never`),
and again within two readings when a further test reports the behaviour (`calibrated_settles`).
-/

namespace Cascade.Settling

open _root_.Inquiry.Resolution
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X Y ι O : Type}

/-- Every test in `A` takes one value on `Δ`. -/
def Inseparable (t : ι → X → O) (A : Set ι) (Δ : Set X) : Prop :=
  ∀ i ∈ A, ∀ x ∈ Δ, ∀ x' ∈ Δ, t i x = t i x'

theorem warrant_of_settles_inseparable (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) :
    ∀ (σ : Tree ι O Y) (n : ℕ) {Γ Δ : Set X}, σ.Within A n → settles R t σ Γ →
      Δ ⊆ Γ → Δ.Nonempty → Inseparable t A Δ → Δ ∈ mentionSome R
  | .done y, _, _, _, _, hs, hΔ, _, _ => ⟨y, fun x hx => hs x (hΔ hx)⟩
  | .ask _ _, 0, _, _, hw, _, _, _, _ => hw.elim
  | .ask i k, n + 1, Γ, Δ, hw, hs, hΔ, ⟨d, hd⟩, hsep => by
      refine warrant_of_settles_inseparable R t A (k (t i d)) n (hw.2 _) (hs (t i d)) ?_ ⟨d, hd⟩ hsep
      intro x hx
      exact (⟨hΔ hx, hsep i hw.1 x hx d hd⟩ : x ∈ Γ ∧ t i x = t i d)

theorem not_settles_of_inseparable_within (R : X → Y → Prop) (t : ι → X → O) {A : Set ι} {a b : X}
    (hab : ∀ i ∈ A, t i a = t i b) (hR : ∀ y, ¬ (R a y ∧ R b y)) (σ : Tree ι O Y) (n : ℕ) (Γ : Set X)
    (hw : σ.Within A n) (ha : a ∈ Γ) (hb : b ∈ Γ) : ¬ settles R t σ Γ := fun hs => by
  obtain ⟨y, hy⟩ := warrant_of_settles_inseparable R t A σ n hw hs (Set.pair_subset ha hb) ⟨a, .inl rfl⟩ (by
    rintro i hi _ (rfl | rfl) _ (rfl | rfl)
    exacts [rfl, hab i hi, (hab i hi).symm, rfl])
  exact hR y ⟨hy a (.inl rfl), hy b (.inr rfl)⟩

theorem not_settleable_of_obstruction (R : X → Y → Prop) (t : ι → X → O) (A : Set ι)
    {Γ Δ : Set X} (hΔ : Δ ⊆ Γ) (hne : Δ.Nonempty) (hsep : Inseparable t A Δ)
    (hno : Δ ∉ mentionSome R) (n : ℕ) : ¬ Settleable R t A n Γ := by
  rintro ⟨σ, hw, hs⟩
  exact hno (warrant_of_settles_inseparable R t A σ n hw hs hΔ hne hsep)

/-! ## An uncalibrated test -/

namespace Examples.Uncalibrated

/-- Situation: the true state `x`, and how the instrument behaves `e` (`false`: reports `x`,
`true`: reports `¬x`). The question asks for `x` only. Test `0` is the instrument; test `1` reports `e`. -/
def R (s : Bool × Bool) (y : Bool) : Prop := y = s.1
def t (i : Fin 2) (s : Bool × Bool) : Bool := if i = 0 then xor s.1 s.2 else s.2

theorem each_behaviour_settles (e : Bool) :
    Settleable R t {0} 1 {s : Bool × Bool | s.2 = e} := by
  refine ⟨.ask 0 (fun o => .done (xor o e)), ⟨rfl, fun _ => trivial⟩, ?_⟩
  intro o s hs
  obtain ⟨hs2, hso⟩ := hs
  simp only [Set.mem_ofPred_eq] at hs2
  subst hs2 hso
  simp [R, t]

theorem instrument_alone_never (n : ℕ) :
    ¬ Settleable R t {0} n (Set.univ : Set (Bool × Bool)) := by
  refine not_settleable_of_obstruction R t {0} (Δ := {(false, false), (true, true)})
    (Set.subset_univ _) ⟨(false, false), by simp⟩ ?_ ?_ n
  · intro i hi x hx x' hx'
    simp only [Set.mem_singleton_iff] at hi
    subst hi
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl <;> rfl
  · rintro ⟨y, hy⟩
    have a := hy (false, false) (by simp)
    have b := hy (true, true) (by simp)
    simp [R] at a b
    rw [a] at b
    exact Bool.false_ne_true b

theorem calibrated_settles : Settleable R t Set.univ 2 (Set.univ : Set (Bool × Bool)) := by
  refine ⟨.ask 1 (fun e => .ask 0 (fun o => .done (xor o e))),
    ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩, ?_⟩
  intro e o s hs
  obtain ⟨⟨-, he⟩, ho⟩ := hs
  subst he ho
  simp [R, t]

theorem one_reading_not_settles : ¬ Settleable R t Set.univ 1 (Set.univ : Set (Bool × Bool)) := by
  have key : ∀ i : Fin 2, ∃ s s' : Bool × Bool, t i s = t i s' ∧ s.1 ≠ s'.1 := by decide
  intro h
  obtain ⟨y, hy⟩ | ⟨i, -, h⟩ := (settleable_succ_iff ..).1 h
  · exact Bool.false_ne_true ((hy (false, false) trivial).symm.trans (hy (true, false) trivial))
  · obtain ⟨s, s', hs, hne⟩ := key i
    obtain ⟨y, hy⟩ := (settleable_zero_iff ..).1 (h (t i s))
    exact hne ((hy s ⟨trivial, rfl⟩).symm.trans (hy s' ⟨trivial, hs.symm⟩))

end Examples.Uncalibrated

end Cascade.Settling

import Research.DestructiveTestSettling

/-!
# Critique checks for B039 (critic-1)

1. Axiom audit of the cited declarations of `DestructiveTestSettling`.
2. `FinestPlan`: the general "finest fixed plan ⇒ no adaptive gain" theorem of w8wn9fcm,
   for arbitrary carrier, tests and reading type.
3. Counterfactual readings (tcfe7q6n 3(e)): with a correlated original family, the actual
   record determines what an action never performed would have read.
4. Withdrawal (tcfe7q6n 3(b)): the unfiltered relation plus remaining grounds suffices.
-/

namespace DestructiveTestSettling

#print axioms adSettle_iff_charAd
#print axioms fixSettle_iff_charFix
#print axioms card_adSettle
#print axioms card_fixSettle
#print axioms lateSettle_iff_fixSettle
#print axioms lateSettle_one_iff_W
#print axioms card_lateSettle
#print axioms witness_W

/-! ### 3. Counterfactual reading determined by the record (tcfe7q6n 3(e)) -/

/-- Original family `{x | b = c}` as an initial cell. -/
def Hbc : Cell := H0.filter fun p => p.1.2.1 == p.1.2.2

/-- Actual history: `B` performed, reading `y`. Alternative history: `C` performed instead
(shared prefix empty). Every original still compatible with the record would have given
`C`-reading `y`: the record determines the counterfactual reading although no shared step
bears on it (`Hbc` alone leaves the `C` reading open). -/
theorem counterfactual_C_determined (y : Bool) :
    ∀ p ∈ step .B y Hbc, Test.read .C p.1 = y := by
  cases y <;> decide

theorem counterfactual_C_open_at_branch :
    (∃ p ∈ Hbc, Test.read .C p.1 = false) ∧ (∃ p ∈ Hbc, Test.read .C p.1 = true) := by
  decide

end DestructiveTestSettling

/-! ### 2. General precedence theorem (w8wn9fcm), any finite or infinite carrier -/

namespace FinestPlan

variable {X E Y : Type*} (read : E → X → Y) (eff : E → X → X)

/-- Transcript of a fixed plan from state `x`. -/
def tr : List E → X → List Y
  | [], _ => []
  | e :: p, x => read e x :: tr p (eff e x)

/-- Adaptive strategy with readings in `Y`: the next subtree is chosen from the reading. -/
inductive Tree (E Y : Type*)
  | leaf
  | node (e : E) (k : Y → Tree E Y)

/-- Transcript of an adaptive strategy from state `x` (determines the leaf reached). -/
def run : Tree E Y → X → List Y
  | .leaf, _ => []
  | .node e k, x => read e x :: run (k (read e x)) (eff e x)

/-- Two states with the same transcript under every fixed plan have the same transcript
under every adaptive strategy. -/
theorem run_eq_of_tr_eq : ∀ (t : Tree E Y) (x y : X),
    (∀ p, tr read eff p x = tr read eff p y) → run read eff t x = run read eff t y := by
  intro t
  induction t with
  | leaf => intro x y _; rfl
  | node e k ih =>
    intro x y h
    have h1 : read e x = read e y := by
      have := h [e]; simp [tr] at this; exact this
    have h2 : ∀ p, tr read eff p (eff e x) = tr read eff p (eff e y) := by
      intro p
      have := h (e :: p); simp [tr] at this; exact this.2
    simp only [run, h1]
    rw [ih _ _ _ h2]

/-- **w8wn9fcm theorem.** If plan `s` is finest among fixed plans on the family `F`, its
transcript partition refines that of every adaptive strategy; hence any target (any codomain)
an adaptive strategy settles on `F`, `s` settles. -/
theorem finest_plan_refines_tree (F : Set X) (s : List E)
    (hs : ∀ σ, ∀ x ∈ F, ∀ y ∈ F, tr read eff s x = tr read eff s y →
      tr read eff σ x = tr read eff σ y)
    (t : Tree E Y) : ∀ x ∈ F, ∀ y ∈ F, tr read eff s x = tr read eff s y →
      run read eff t x = run read eff t y :=
  fun x hx y hy h => run_eq_of_tr_eq read eff t x y fun σ => hs σ x hx y hy h

theorem settle_of_finest {Z : Type*} (F : Set X) (s : List E)
    (hs : ∀ σ, ∀ x ∈ F, ∀ y ∈ F, tr read eff s x = tr read eff s y →
      tr read eff σ x = tr read eff σ y)
    (g : X → Z) (t : Tree E Y)
    (ht : ∀ x ∈ F, ∀ y ∈ F, run read eff t x = run read eff t y → g x = g y) :
    ∀ x ∈ F, ∀ y ∈ F, tr read eff s x = tr read eff s y → g x = g y :=
  fun x hx y hy h => ht x hx y hy (finest_plan_refines_tree read eff F s hs t x hx y hy h)

end FinestPlan

/-! ### 5. d9xcdg6t item 2: the three-point witness, and a repaired witness -/

namespace FirstTestOrder

open FinestPlan

inductive T3 | N | K | E | D (m : Fin 3)

/-- The card's model on `{0,1,2}` (the card's `{1,2,3}`), flag ignored:
`N` reads a constant, no effect; `D m` reads `[x = m]`, sets `x := 0`; `K` reads `x`, no effect. -/
def readC : T3 → Fin 3 → ℕ
  | .N, _ => 0
  | .E, _ => 0
  | .K, x => x.val
  | .D m, x => if x = m then 1 else 0

def effC : T3 → Fin 3 → Fin 3
  | .D _, _ => 0
  | _, x => x

/-- **The card's witness fails:** the strategy `N` then `K` (first test `N`) separates all three
points, so the discrete partition is in `Att(N)`, and `N ⪰ K` (as item 3 of the same card
predicts for a test with identity effect). -/
theorem card_witness_fails :
    Function.Injective (run readC effC (.node .N fun _ => .node .K fun _ => .leaf)) := by
  decide

/-- Repaired model on `Fin 3 × Bool` (flag `true` = after `E`). `E` reads a constant and sets
the flag; `K` reads `x` only on unflagged states; `D m` reads `[x = m]` and sends every state to
`(0, true)`; `N` is unused. Original family: the unflagged states. -/
def readR : T3 → Fin 3 × Bool → ℕ
  | .N, _ => 0
  | .E, _ => 0
  | .K, (x, f) => if f then 0 else x.val
  | .D m, (x, _) => if x = m then 1 else 0

def effR : T3 → Fin 3 × Bool → Fin 3 × Bool
  | .E, (x, _) => (x, true)
  | .D _, _ => (0, true)
  | _, s => s

/-- From three flagged states with distinct values no strategy separates all three. -/
theorem flagged_not_separated : ∀ (t : Tree T3 ℕ) (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k →
    run readR effR t (i, true) = run readR effR t (j, true) ∨
    run readR effR t (i, true) = run readR effR t (k, true) ∨
    run readR effR t (j, true) = run readR effR t (k, true) := by
  intro t
  induction t with
  | leaf => intro _ _ _ _ _ _; left; rfl
  | node e c ih =>
    intro i j k hij hik hjk
    cases e with
    | N => simpa [run, readR, effR] using ih 0 i j k hij hik hjk
    | E => simpa [run, readR, effR] using ih 0 i j k hij hik hjk
    | K => simpa [run, readR, effR] using ih 0 i j k hij hik hjk
    | D m =>
      by_cases hi : i = m
      · subst hi
        right; right
        simp [run, readR, effR, Ne.symm hij, Ne.symm hik]
      · by_cases hj : j = m
        · subst hj; right; left; simp [run, readR, effR, hi, Ne.symm hjk]
        · left; simp [run, readR, effR, hi, hj]

/-- `Att(E)` does not contain the discrete partition of the family. -/
theorem not_discrete_after_E (c : ℕ → Tree T3 ℕ) :
    ¬ Function.Injective fun i : Fin 3 => run readR effR (.node .E c) (i, false) := by
  intro hinj
  have h := flagged_not_separated (c 0) 0 1 2 (by decide) (by decide) (by decide)
  rcases h with h | h | h
  · exact absurd (@hinj 0 1 (by simp only [run, readR, effR]; rw [h])) (by decide)
  · exact absurd (@hinj 0 2 (by simp only [run, readR, effR]; rw [h])) (by decide)
  · exact absurd (@hinj 1 2 (by simp only [run, readR, effR]; rw [h])) (by decide)

/-- `Att(K)` contains it (`K` alone). -/
theorem discrete_after_K :
    Function.Injective fun i : Fin 3 => run readR effR (.node .K fun _ => .leaf) (i, false) := by
  decide

/-- The strategy "`E`, then `D m`". -/
def eThenD (m : Fin 3) : Tree T3 ℕ := .node .E fun _ => .node (.D m) fun _ => .leaf

/-- Every Boolean target on the family is settled by some strategy starting with `E`. -/
theorem every_boolean_target_after_E : ∀ g : Fin 3 → Bool,
    ∃ m : Fin 3, ∀ i j : Fin 3,
      run readR effR (eThenD m) (i, false) = run readR effR (eThenD m) (j, false) → g i = g j := by
  decide

end FirstTestOrder

/-! ### 4. Relations, steps and grounds (tcfe7q6n items 1 and 3(b)) -/

namespace GroundStep

variable {F X Y : Type*} (r : X → Y) (T : X → X)

def step (y : Y) (H : Set (F × X)) : Set (F × X) :=
  {p | ∃ q ∈ H, r q.2 = y ∧ p = (q.1, T q.2)}

def filt (G : Set F) (H : Set (F × X)) : Set (F × X) := {p | p ∈ H ∧ p.1 ∈ G}

/-- Item 1: admitting a ground about the original commutes with a physical step. -/
theorem filt_step (G : Set F) (y : Y) (H : Set (F × X)) :
    filt G (step r T y H) = step r T y (filt G H) := by
  ext p
  simp only [filt, step, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨q, hq, hy, rfl⟩, hG⟩
    exact ⟨q, ⟨hq, hG⟩, hy, rfl⟩
  · rintro ⟨q, ⟨hq, hG⟩, hy, rfl⟩
    exact ⟨⟨q, hq, hy, rfl⟩, hG⟩

theorem filt_comm (G G' : Set F) (H : Set (F × X)) : filt G (filt G' H) = filt G' (filt G H) := by
  ext p; simp only [filt, Set.mem_ofPred_eq]; tauto

end GroundStep

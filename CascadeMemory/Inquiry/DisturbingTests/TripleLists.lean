import CascadeMemory.Inquiry.DisturbingTests.ExperimentPlans
import CascadeMemory.Inquiry.DisturbingTests.FirstTests

/-!
# Lists of tests on the destructive triple

On states `(a, b, c)`, where reading `b` spends `c` and reading `c` spends `b`, the list "`a`, then `b`" tells apart
exactly the values of `(a, b)`, and "`a`, then `c`" those of `(a, c)`. Every list tells apart at most what one of these
two does, and none does as much as both (`maximal_lists`). The strategy that gains
on all lists reads `a` first, which leaves its question open but singles out the test to perform (`witness_after_A`).
If `a` becomes readable only after `k ≥ 1` destructive tests, the incompatible maximal lists remain and the gain is
gone (`Delayed.blocks`).

All effects here are idempotent and any two states are told apart by one test, yet some targets are settled by no
strategy (`Triple.pairs_not_enough`). So a target need not be settleable because it is constant on the classes of
states that no strategy tells apart.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests

open AdaptivePlans (Tree preset Model Triple.model disagreements)

theorem maximal_lists :
    (∀ x x', Triple.model.run (preset [.A, .B]) x = Triple.model.run (preset [.A, .B]) x' ↔
      x.1 = x'.1 ∧ x.2.1 = x'.2.1) ∧
    (∀ x x', Triple.model.run (preset [.A, .C]) x = Triple.model.run (preset [.A, .C]) x' ↔
      x.1 = x'.1 ∧ x.2.2 = x'.2.2) ∧
    (∀ w : List DestructiveSettling.Test,
      (∀ x x', Triple.model.run (preset [.A, .B]) x = Triple.model.run (preset [.A, .B]) x' →
        Triple.model.run (preset w) x = Triple.model.run (preset w) x') ∨
      ∀ x x', Triple.model.run (preset [.A, .C]) x = Triple.model.run (preset [.A, .C]) x' →
        Triple.model.run (preset w) x = Triple.model.run (preset w) x') ∧
    ¬ ∃ w : List DestructiveSettling.Test, ∀ x x', Triple.model.run (preset w) x = Triple.model.run (preset w) x' →
      Triple.model.run (preset [.A, .B]) x = Triple.model.run (preset [.A, .B]) x' ∧
        Triple.model.run (preset [.A, .C]) x = Triple.model.run (preset [.A, .C]) x' := by
  have h₁ : ∀ x x', Triple.model.run (preset [.A, .B]) x = Triple.model.run (preset [.A, .B]) x' ↔
      x.1 = x'.1 ∧ x.2.1 = x'.2.1 := by decide
  have h₂ : ∀ x x', Triple.model.run (preset [.A, .C]) x = Triple.model.run (preset [.A, .C]) x' ↔
      x.1 = x'.1 ∧ x.2.2 = x'.2.2 := by decide
  refine ⟨h₁, h₂, ?_⟩
  constructor
  · refine fun w => (fixed_blind w).imp (fun h => ?_) fun h => ?_
    · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ he
      obtain ⟨rfl, rfl⟩ := (h₁ _ _).1 he
      exact h a b c c'
    · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ he
      obtain ⟨rfl, rfl⟩ := (h₂ _ _).1 he
      exact h a b b' c
  · rintro ⟨w, hw⟩
    rcases fixed_blind w with h | h
    · exact absurd ((h₂ _ _).1 (hw _ _ (h false false false true)).2).2 (by decide)
    · exact absurd ((h₁ _ _).1 (hw _ _ (h false false true false)).1).2 (by decide)

namespace DestructiveSettling

theorem witness_after_A : ∀ y, settles (step .A y H0) w = false ∧ ∀ e, InW y w e ↔ e = if y then .B else .C := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := witness_W
  intro y
  refine ⟨by cases y <;> decide, fun e => ?_⟩
  have hA : ¬ InW y w .A := fun h => h.1 rfl
  cases y <;> cases e <;> simp_all

end DestructiveSettling

namespace AdaptivePlans

theorem Triple.pairs_not_enough :
    (∀ e x, Triple.model.effect e (Triple.model.effect e x) = Triple.model.effect e x) ∧
    (∀ x x', x ≠ x' → ∃ e, Triple.model.run (preset [e]) x ≠ Triple.model.run (preset [e]) x') ∧
    ¬ Triple.model.adaptive (disagreements (fun _ => True) fun x => xor x.2.1 x.2.2) := by
  refine ⟨by rintro (_ | _ | _) _ <;> rfl, fun x x' hne => ?_, ?_⟩
  · by_contra! h
    have hA := h .A
    have hB := h .B
    have hC := h .C
    simp only [Model.run, preset, List.cons.injEq, and_true] at hA hB hC
    exact hne (Prod.ext hA (Prod.ext hB hC))
  · rintro ⟨t, ht⟩
    suffices ∃ b c b' c', xor b c ≠ xor b' c' ∧ Triple.model.run t (false, b, c) = Triple.model.run t (false, b', c') by
      obtain ⟨b, c, b', c', hn, he⟩ := this
      exact ht _ _ ⟨trivial, trivial, hn⟩ he
    clear ht
    induction t with
    | done => exact ⟨false, false, false, true, by decide, rfl⟩
    | ask e k ih =>
      cases e with
      | A =>
        obtain ⟨b, c, b', c', hn, he⟩ := ih false
        exact ⟨b, c, b', c', hn, congrArg (false :: ·) he⟩
      | B => exact ⟨false, false, false, true, by decide, rfl⟩
      | C => exact ⟨false, false, true, false, by decide, rfl⟩

namespace Delayed
open DestructiveSettling (Test)

/-- The triple with a count of the destructive tests still to be performed before `A` reads `a`; until then `A` reads
`false`. -/
def model : Model (DestructiveSettling.X × ℕ) Test Bool where
  read
    | .A, x => x.1.1 && x.2 == 0
    | e, x => e.read x.1
  effect
    | .A, x => x
    | e, x => (e.eff x.1, x.2 - 1)

/-- Perform `e` until `a` becomes readable, and read it. -/
def block (e : Test) (k : ℕ) : Tree Test Bool := preset (List.replicate k e ++ [.A])

theorem blocks (k : ℕ) :
    (∀ t, ∃ e ∈ [Test.B, .C], ∀ x x', model.run (block e (k + 1)) (x, k + 1) = model.run (block e (k + 1)) (x', k + 1) →
      model.run t (x, k + 1) = model.run t (x', k + 1)) ∧
    ¬ ∃ t, ∀ e ∈ [Test.B, .C], ∀ x x', model.run t (x, k + 1) = model.run t (x', k + 1) →
      model.run (block e (k + 1)) (x, k + 1) = model.run (block e (k + 1)) (x', k + 1) := by
  have last : ∀ e ∈ [Test.B, .C], ∀ n x x', model.run (block e n) (x, n) = model.run (block e n) (x', n) →
      x.1 = x'.1 := by
    intro e he n
    induction n with
    | zero => intro x x' h; simpa [block, preset, Model.run, model] using h
    | succ n ih =>
      intro x x' h
      have := ih (e.eff x) (e.eff x')
      fin_cases he <;> exact this (List.cons.inj h).2
  have blind : ∀ t : Tree Test Bool,
      (∀ a b c c', model.run t ((a, b, c), k + 1) = model.run t ((a, b, c'), k + 1)) ∨
      ∀ a b b' c, model.run t ((a, b, c), k + 1) = model.run t ((a, b', c), k + 1) := by
    intro t
    induction t with
    | done => exact .inl fun _ _ _ _ => rfl
    | ask e t ih =>
      cases e with
      | A => simpa [Model.run, model] using ih false
      | B => exact .inl fun _ _ _ _ => rfl
      | C => exact .inr fun _ _ _ _ => rfl
  constructor
  · intro t
    rcases blind t with h | h
    · refine ⟨.B, by simp, ?_⟩
      rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ he
      obtain rfl : a = a' := last .B (by simp) _ _ _ he
      obtain rfl : b = b' := (List.cons.inj he).1
      exact h a b c c'
    · refine ⟨.C, by simp, ?_⟩
      rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ he
      obtain rfl : a = a' := last .C (by simp) _ _ _ he
      obtain rfl : c = c' := (List.cons.inj he).1
      exact h a b b' c
  · rintro ⟨t, ht⟩
    rcases blind t with h | h
    · exact absurd (List.cons.inj (ht .C (by simp) _ _ (h false false false true))).1 Bool.false_ne_true
    · exact absurd (List.cons.inj (ht .B (by simp) _ _ (h false false true false))).1 Bool.false_ne_true

end Delayed
end AdaptivePlans
end Cascade.Inquiry.DisturbingTests

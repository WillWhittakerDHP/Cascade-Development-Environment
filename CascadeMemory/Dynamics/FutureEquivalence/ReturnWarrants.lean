import CascadeMemory.Dynamics.FutureEquivalence.Recurrence

/-!
# What a return warrants

* A protocol, or an organization, that changes by a law of its own forms with the
  present one autonomous system (`pair_autonomous`), to whose returns `observed_repeat_of_return` applies.
* Two readings that occur, one of each of two observers, warrant the same observed future exactly if each of them does
  so by itself and some two states with these readings share it (`related_readings_warrant_iff`).  A relation between
  readings can warrant this though no relation between readings that contains it both refines the observation and is
  carried along by the law (`warrant_without_stability`).
* An observation can warrant a later fact that follows neither from future equivalence nor from what it shows one step
  later: with the stages `0, 1, 2, 3` of the controller seen as low, low, high, high, low is always followed two steps
  later by high (`Examples.Lamp.two_step_fact`).
* Two counts observed only as to whether they are powers of two are future equivalent only if equal
  (`futEq_two_pow_iff`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.FutureEquivalence

variable {X O : Type}

theorem pair_autonomous {P : Type} {G : P → X → X} {g : P → P} {x : ℕ → X} {p : ℕ → P}
    (hx : ∀ n, x (n + 1) = G (p n) (x n)) (hp : ∀ n, p (n + 1) = g (p n)) (n : ℕ) :
    (x n, p n) = (fun a : X × P => (G a.2 a.1, g a.2))^[n] (x 0, p 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih, hx, hp]

namespace Examples.Lamp

theorem two_step_fact :
    let high : Fin 4 → Bool := fun s => 2 ≤ s.val
    (∀ s, high s = false → high (ctrl^[2] s) = true) ∧
      (∃ s t, high s = false ∧ high t = false ∧ high (ctrl s) ≠ high (ctrl t) ∧ ¬ FutEq ctrl high s t) ∧
      ∃ s t, high s = false ∧ high (ctrl s) = high t ∧ high (ctrl t) = false := by
  refine ⟨by decide, ⟨0, 1, rfl, rfl, by decide, fun h => absurd (h 1) (by decide)⟩, by decide⟩

end Examples.Lamp

theorem related_readings_warrant_iff {O₁ O₂ : Type} {f : X → X} {h : X → O} {h₁ : X → O₁} {h₂ : X → O₂} (x₀ y₀ : X) :
    (∀ x y, h₁ x = h₁ x₀ → h₂ y = h₂ y₀ → FutEq f h x y) ↔
      FutEq f h x₀ y₀ ∧ (∀ x, h₁ x = h₁ x₀ → FutEq f h x x₀) ∧ ∀ y, h₂ y = h₂ y₀ → FutEq f h y y₀ :=
  ⟨fun H => ⟨H _ _ rfl rfl, fun x hx k => (H x y₀ hx rfl k).trans (H x₀ y₀ rfl rfl k).symm,
    fun y hy k => (H x₀ y rfl hy k).symm.trans (H x₀ y₀ rfl rfl k)⟩,
    fun ⟨h₀, h₁, h₂⟩ x y hx hy k => (h₁ x hx k).trans ((h₀ k).trans (h₂ y hy k).symm)⟩

theorem warrant_without_stability :
    ∃ (f : Fin 4 → Fin 4) (h : Fin 4 → Fin 3) (E : Fin 3 → Fin 3 → Prop), (∃ x, E (h x) (h x)) ∧
      (∀ x y, E (h x) (h y) → FutEq f h x y) ∧
      ∀ E' : Fin 3 → Fin 3 → Prop, (∀ a b, E a b → E' a b) → ¬ IsCongr f h fun x y => E' (h x) (h y) := by
  refine ⟨![1, 1, 3, 3], ![0, 1, 1, 2], fun a b => a = 0 ∧ b = 0, ⟨0, rfl, rfl⟩, fun x y hxy => ?_, fun E' hE H => ?_⟩
  · have : x = y := by revert x y; decide
    exact fun _ => this ▸ rfl
  · exact absurd (H.1 _ _ (H.2 1 2 (H.2 0 0 (hE _ _ ⟨rfl, rfl⟩)))) (by decide)

theorem futEq_two_pow_iff {m n : ℕ} : FutEq Nat.succ (fun n => ∃ i, n = 2 ^ i) m n ↔ m = n := by
  refine ⟨fun H => ?_, fun h => h ▸ fun _ => rfl⟩
  wlog hmn : m < n generalizing m n
  · rcases (not_lt.1 hmn).lt_or_eq with h | h
    · exact (this (fun k => (H k).symm) h).symm
    · exact h.symm
  have hn := n.lt_two_pow_self
  have := H (2 ^ n - m)
  simp only [Nat.succ_iterate, eq_iff_iff] at this
  obtain ⟨i, hi⟩ := this.1 ⟨n, by omega⟩
  have h₁ : n < i := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 (by omega)
  have h₂ : i < n + 1 := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 (by rw [pow_succ]; omega)
  omega

end Cascade.Dynamics.FutureEquivalence

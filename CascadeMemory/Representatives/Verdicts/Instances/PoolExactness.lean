import CascadeMemory.Representatives.Verdicts.Instances.ExcursionPooling

/-!
# When a pool answers one route question exactly

* For one question, and any family, the pool is exact if each minimal set of edges that yields the route and lies in the
  pool lies in one member (`pool_exact_of_minimal`).  This holds if any `m` pooled edges lie in one member
  (`minimal_of_jointUpTo`), and does not imply it (`exists_minimal_not_jointUpTo`).
* If excursions have positive length and the family is nonempty, the pool is exact for a target `T`, from every set of
  sources and within the budgets, iff every pooled excursion followed by one member's walk to `T` can be replaced by one
  member's walk to `T` from the same vertex that is no longer and uses no more excursions (`pool_exact_iff_replace`).
  The replacement may be a different walk: in `Through` the pooled walk through `u` lies in no member, and the condition
  holds (`Through.replace`).
-/

set_option autoImplicit false

namespace Cascade.Representatives.Instances.ExcursionPooling

open Excursion.Pooling

variable {V : Type} {Ein : V → V → Prop} {Fm : Set (ℕ → V → V → Prop)} {T : V → Prop} {ℓ m : ℕ}

theorem pool_exact_of_minimal {S : V → Prop}
    (h : ∀ L : Finset (Edge V), Minimal (fun L => RouteC Ein (fun j x y => (j, x, y) ∈ L) S T ℓ m) L →
      (∀ e ∈ L, edgeSat (pool Fm) e) → ∃ σ ∈ Fm, ∀ e ∈ L, edgeSat σ e) :
    RouteC Ein (pool Fm) S T ℓ m ↔ ∃ σ ∈ Fm, RouteC Ein σ S T ℓ m := by
  classical
  refine ⟨fun ⟨a, c, k, n, ha, hc, h1, h2, hn, w⟩ => ?_, fun ⟨σ, hσ, r⟩ => r.mono_exc (pool_mono hσ)⟩
  obtain ⟨L, -, hpool, hrun⟩ := edges_of_csteps w
  obtain ⟨L', hle, hmin⟩ := exists_minimal_le_of_wellFoundedLT
    (fun L => RouteC Ein (fun j x y => (j, x, y) ∈ L) S T ℓ m) L.toFinset
    ⟨a, c, k, n, ha, hc, h1, h2, hn, hrun _ fun e he => List.mem_toFinset.2 he⟩
  obtain ⟨σ, hσ, hL⟩ := h L' hmin fun e he => hpool e (List.mem_toFinset.1 (hle he))
  exact ⟨σ, hσ, hmin.1.mono_exc fun j x y he => hL (j, x, y) he⟩

theorem minimal_of_jointUpTo (hj : JointUpTo Fm edgeSat m) {S : V → Prop} {L : Finset (Edge V)}
    (hL : Minimal (fun L => RouteC Ein (fun j x y => (j, x, y) ∈ L) S T ℓ m) L)
    (hpool : ∀ e ∈ L, edgeSat (pool Fm) e) : ∃ σ ∈ Fm, ∀ e ∈ L, edgeSat σ e := by
  classical
  obtain ⟨a, c, k, n, ha, hc, h1, h2, hn, w⟩ := hL.1
  obtain ⟨L', hlen, hmem, hrun⟩ := edges_of_csteps w
  have hle := hL.2 (y := L'.toFinset)
    ⟨a, c, k, n, ha, hc, h1, h2, hn, hrun _ fun e he => List.mem_toFinset.2 he⟩
    fun e he => hmem e (List.mem_toFinset.1 he)
  obtain ⟨σ, hσ, h⟩ := hj L' (by omega) fun e he => hpool e (hmem e he)
  exact ⟨σ, hσ, fun e he => h e (List.mem_toFinset.1 (hle he))⟩

theorem exists_minimal_not_jointUpTo :
    ∃ Fm : Set (ℕ → Fin 4 → Fin 4 → Prop), ¬ JointUpTo Fm edgeSat 2 ∧
      ∀ (S T : Fin 4 → Prop) (ℓ : ℕ) (L : Finset (Edge (Fin 4))),
        Minimal (fun L => RouteC (fun _ _ => False) (fun j x y => (j, x, y) ∈ L) S T ℓ 2) L →
          (∀ e ∈ L, edgeSat (pool Fm) e) → ∃ σ ∈ Fm, ∀ e ∈ L, edgeSat σ e := by
  let A : ℕ → Fin 4 → Fin 4 → Prop := fun j x y => j = 1 ∧ x = 0 ∧ y = 1
  let B : ℕ → Fin 4 → Fin 4 → Prop := fun j x y => j = 1 ∧ x = 2 ∧ y = 3
  refine ⟨{A, B}, fun h => ?_, fun S T ℓ L hL hpool => ?_⟩
  · obtain ⟨σ, hσ, h⟩ := h [(1, 0, 1), (1, 2, 3)] le_rfl (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      obtain rfl | rfl := he
      exacts [⟨A, .inl rfl, rfl, rfl, rfl⟩, ⟨B, .inr rfl, rfl, rfl, rfl⟩])
    have h1 := h (1, 0, 1) (by simp)
    have h2 := h (1, 2, 3) (by simp)
    obtain rfl | rfl := hσ
    · exact absurd h2.2.1 (by decide)
    · exact absurd h1.2.1 (by decide)
  · obtain ⟨a, c, k, n, ha, hc, h1, h2, hn, w⟩ := hL.1
    cases w with
    | nil => omega
    | inStep he _ => exact he.elim
    | @exc n j k _ b _ he w =>
      obtain ⟨σ, hσ, hs⟩ := hpool _ he
      have hb : b = c := by
        cases w with
        | nil => rfl
        | inStep he _ => exact he.elim
        | exc he' _ =>
          obtain ⟨τ, hτ, ht⟩ := hpool _ he'
          obtain rfl | rfl := hσ <;> obtain rfl | rfl := hτ <;>
            exact absurd (hs.2.2.symm.trans ht.2.1) (by decide)
      have hj : j = 1 := by obtain rfl | rfl := hσ <;> exact hs.1
      subst hb hj
      have hle := hL.2 (y := {(1, a, b)})
        ⟨a, b, 1, 1, ha, hc, le_rfl, by omega, by omega, .exc (k := 0) (Finset.mem_singleton_self _) (.nil b)⟩
        (Finset.singleton_subset_iff.2 he)
      exact ⟨σ, hσ, fun e h => by rw [Finset.mem_singleton.1 (hle h)]; exact hs⟩

theorem pool_exact_iff_replace (hne : Fm.Nonempty) (hpos : ∀ σ ∈ Fm, ∀ x y, ¬ σ 0 x y) :
    (∀ S : V → Prop, ∀ ℓ' ≤ ℓ, ∀ m' ≤ m, (RouteC Ein (pool Fm) S T ℓ' m' ↔ ∃ σ ∈ Fm, RouteC Ein σ S T ℓ' m')) ↔
      ∀ j x y, pool Fm j x y → ∀ σ ∈ Fm, ∀ n k b, T b → CSteps Ein σ n k y b → n + 1 ≤ m → j + k ≤ ℓ →
        ∃ τ ∈ Fm, RouteC Ein τ (· = x) T (j + k) (n + 1) := by
  have pos {j x y} (h : pool Fm j x y) : 1 ≤ j := by
    obtain ⟨σ, hσ, h⟩ := h
    exact Nat.one_le_iff_ne_zero.2 fun h0 => hpos σ hσ x y (h0 ▸ h)
  constructor
  · intro h j x y he σ hσ n k b hb w hn hk
    have := pos he
    exact (h _ _ hk _ hn).1 ⟨x, b, j + k, n + 1, rfl, hb, by omega, le_rfl, le_rfl, .exc he (w.mono (pool_mono hσ))⟩
  · intro h S ℓ' hℓ m' hm
    have key : ∀ {n k a b}, CSteps Ein (pool Fm) n k a b → T b → n ≤ m → k ≤ ℓ →
        ∃ σ ∈ Fm, ∃ n' ≤ n, ∃ k' ≤ k, ∃ b', T b' ∧ (1 ≤ k → 1 ≤ k') ∧ CSteps Ein σ n' k' a b' := by
      intro n k a b w hb
      induction w with
      | nil a => exact fun _ _ => hne.imp fun σ hσ => ⟨hσ, 0, le_rfl, 0, le_rfl, a, hb, id, .nil a⟩
      | inStep he _ ih =>
        intro hn hk
        obtain ⟨σ, hσ, n', hn', k', hk', b', hb', -, w'⟩ := ih hb hn (by omega)
        exact ⟨σ, hσ, n', hn', 1 + k', by omega, b', hb', by omega, .inStep he w'⟩
      | exc he _ ih =>
        intro hn hk
        obtain ⟨σ, hσ, n', hn', k', hk', b', hb', -, w'⟩ := ih hb (by omega) (by omega)
        obtain ⟨τ, hτ, _, c, k'', n'', rfl, hc, h1, h2, h3, w''⟩ :=
          h _ _ _ he σ hσ n' k' b' hb' w' (by omega) (by omega)
        exact ⟨τ, hτ, n'', by omega, k'', by omega, c, hc, fun _ => h1, w''⟩
    refine ⟨fun ⟨a, b, k, n, ha, hb, h1, h2, hn, w⟩ => ?_, fun ⟨σ, hσ, r⟩ => r.mono_exc (pool_mono hσ)⟩
    obtain ⟨σ, hσ, n', hn', k', hk', b', hb', hp, w'⟩ := key w hb (by omega) (by omega)
    exact ⟨σ, hσ, a, b', k', n', ha, hb', hp h1, by omega, by omega, w'⟩

theorem Through.replace {j : ℕ} {x y : Fin 4} (he : pool Through.Fm j x y) {σ : ℕ → Fin 4 → Fin 4 → Prop} {n k : ℕ}
    (w : CSteps Through.Ein σ n k y 3) (hσ : σ ∈ Through.Fm) :
    ∃ τ ∈ Through.Fm, RouteC Through.Ein τ (· = x) (· = 3) (j + k) (n + 1) := by
  have one : ∀ {x}, σA 1 x 3 ∨ σB 1 x 3 → j = 1 → ∃ τ ∈ Through.Fm,
      RouteC Through.Ein τ (· = x) (· = 3) (j + k) (n + 1) := by
    rintro x (h | h) rfl
    exacts [⟨σA, .inl rfl, x, 3, 1, 1, rfl, rfl, le_rfl, by omega, by omega, .exc (k := 0) h (.nil 3)⟩,
      ⟨σB, .inr rfl, x, 3, 1, 1, rfl, rfl, le_rfl, by omega, by omega, .exc (k := 0) h (.nil 3)⟩]
  have two : x = 0 → y ≠ 3 → j = 1 → ∃ τ ∈ Through.Fm, RouteC Through.Ein τ (· = x) (· = 3) (j + k) (n + 1) := by
    rintro rfl hy rfl
    have : 1 ≤ n ∧ 1 ≤ k := by
      cases w with
      | nil => exact (hy rfl).elim
      | inStep h _ => exact h.elim
      | exc h _ =>
        obtain rfl | rfl := hσ
        all_goals have := h.1; omega
    exact ⟨σA, .inl rfl, 0, 3, 2, 2, rfl, rfl, by omega, by omega, by omega, member_walk⟩
  obtain ⟨_, rfl | rfl, h⟩ := he
  · obtain ⟨hj, ⟨hx, rfl⟩ | ⟨hx, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    exacts [two hx (by decide) hj, two hx (by decide) hj, one (.inl ⟨rfl, by simp⟩) hj]
  · obtain ⟨hj, rfl, rfl⟩ := h
    exact one (.inr ⟨rfl, rfl, rfl⟩) hj

end Cascade.Representatives.Instances.ExcursionPooling

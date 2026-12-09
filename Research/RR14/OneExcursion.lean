import Cascade.Excursion.Seal
import Cascade.Assembly

/-!
# RR-14 — union-pooling of excursion relations is exact for walks using at most one excursion

Copied verbatim from Cascade-Development-Environment commit
5e46744d534c23288fed441aa11ce0abeb1019df, `Research/RR14/OneExcursion.lean`, except that the final
section on the set-valued message of §10.4 (`shareMsg_*`), the boundary/example theorems
`empty_family_boundary`, `no_pool_route_one`, `one_excursion_example` are omitted and some long
docstrings are shortened.  Statements and proofs kept are unchanged.

* `CSteps Ein σ n k a b`: a summary walk of total length `k` from `a` to `b` whose steps are
  in-steps of `Ein` (length `1`) or excursions of `σ` (their own length), using exactly `n`
  excursion steps.  `wsteps_iff_csteps` ties it to the release's `WSteps (Summary Ein σ)`.
* `RouteC Ein σ S T ℓ m`: the release's bounded route question restricted to walks with at most
  `m` excursion steps.
* `pool Fm`: the union of the family's excursion relations.
-/

namespace Cascade.Research.RR14

open Cascade.Excursion

variable {V : Type}

/-- **Counted summary walks.**  `CSteps Ein σ n k a b`: a walk of total length `k` through in-steps
of `Ein` (length `1`) and excursions of `σ` (their own length), using exactly `n` excursions. -/
inductive CSteps (Ein : V → V → Prop) (σ : Nat → V → V → Prop) : Nat → Nat → V → V → Prop
  | nil (a : V) : CSteps Ein σ 0 0 a a
  | inStep {n k : Nat} {a m b : V} : Ein a m → CSteps Ein σ n k m b → CSteps Ein σ n (1 + k) a b
  | exc {n j k : Nat} {a m b : V} : σ j a m → CSteps Ein σ n k m b →
      CSteps Ein σ (n + 1) (j + k) a b

/-- The union of a family of excursion relations. -/
def pool (Fm : Set (Nat → V → V → Prop)) : Nat → V → V → Prop := fun j x y => ∃ σ ∈ Fm, σ j x y

namespace CSteps
variable {Ein : V → V → Prop} {σ σ' : Nat → V → V → Prop}

theorem mono (h : ∀ j x y, σ j x y → σ' j x y) {n k : Nat} {a b : V}
    (w : CSteps Ein σ n k a b) : CSteps Ein σ' n k a b := by
  induction w with
  | nil a => exact .nil a
  | inStep he _ ih => exact .inStep he ih
  | exc hs _ ih => exact .exc (h _ _ _ hs) ih

/-- A walk using no excursion goes through any excursion relation. -/
theorem zero_any {n k : Nat} {a b : V} (w : CSteps Ein σ n k a b) (hn : n = 0) :
    CSteps Ein σ' 0 k a b := by
  induction w with
  | nil a => exact .nil a
  | inStep he _ ih => exact .inStep he (ih hn)
  | exc _ _ _ => omega

end CSteps

/-- **Counted walks are the release's summary walks, with the count made explicit.** -/
theorem wsteps_iff_csteps {Ein : V → V → Prop} {σ : Nat → V → V → Prop} {k : Nat} {a b : V} :
    WSteps (Summary Ein σ) k a b ↔ ∃ n, CSteps Ein σ n k a b := by
  constructor
  · intro w
    induction w with
    | nil a => exact ⟨0, .nil a⟩
    | cons hf _ ih =>
      obtain ⟨n, w⟩ := ih
      rcases hf with ⟨rfl, he⟩ | hs
      · exact ⟨n, .inStep he w⟩
      · exact ⟨n + 1, .exc hs w⟩
  · rintro ⟨n, w⟩
    induction w with
    | nil a => exact .nil a
    | inStep he _ ih => exact .cons (j := 1) (Or.inl ⟨rfl, he⟩) ih
    | exc hs _ ih => exact .cons (Or.inr hs) ih

/-- **The bounded route question with at most `m` excursions**: some vertex of `S` reaches some
vertex of `T` by a summary walk of total length `1 … ℓ` that uses at most `m` excursions. -/
def RouteC (Ein : V → V → Prop) (σ : Nat → V → V → Prop) (S T : V → Prop) (ℓ m : Nat) : Prop :=
  ∃ a c k n, S a ∧ T c ∧ 1 ≤ k ∧ k ≤ ℓ ∧ n ≤ m ∧ CSteps Ein σ n k a c

/-- The release's route question is the union over excursion budgets. -/
theorem routeW_iff_exists_routeC {Ein : V → V → Prop} {σ : Nat → V → V → Prop} {S T : V → Prop}
    {ℓ : Nat} : RouteW (Summary Ein σ) S T ℓ ↔ ∃ m, RouteC Ein σ S T ℓ m := by
  constructor
  · rintro ⟨a, c, k, ha, hc, h1, h2, w⟩
    obtain ⟨n, w⟩ := wsteps_iff_csteps.1 w
    exact ⟨n, a, c, k, n, ha, hc, h1, h2, le_refl n, w⟩
  · rintro ⟨m, a, c, k, n, ha, hc, h1, h2, -, w⟩
    exact ⟨a, c, k, ha, hc, h1, h2, wsteps_iff_csteps.2 ⟨n, w⟩⟩

theorem RouteC.mono_budget {Ein : V → V → Prop} {σ : Nat → V → V → Prop} {S T : V → Prop}
    {ℓ m m' : Nat} (hm : m ≤ m') : RouteC Ein σ S T ℓ m → RouteC Ein σ S T ℓ m' := by
  rintro ⟨a, c, k, n, ha, hc, h1, h2, hn, w⟩
  exact ⟨a, c, k, n, ha, hc, h1, h2, le_trans hn hm, w⟩

theorem RouteC.mono_exc {Ein : V → V → Prop} {σ σ' : Nat → V → V → Prop} {S T : V → Prop}
    {ℓ m : Nat} (h : ∀ j x y, σ j x y → σ' j x y) : RouteC Ein σ S T ℓ m → RouteC Ein σ' S T ℓ m := by
  rintro ⟨a, c, k, n, ha, hc, h1, h2, hn, w⟩
  exact ⟨a, c, k, n, ha, hc, h1, h2, hn, w.mono h⟩

section Pool
variable {Ein : V → V → Prop} {Fm : Set (Nat → V → V → Prop)}

/-- A pooled walk with at most one excursion goes through a single member. -/
theorem single_of_pool {σ₀ : Nat → V → V → Prop} (h₀ : σ₀ ∈ Fm) {n k : Nat} {a b : V}
    (w : CSteps Ein (pool Fm) n k a b) (hn : n ≤ 1) : ∃ σ ∈ Fm, CSteps Ein σ n k a b := by
  induction w with
  | nil a => exact ⟨σ₀, h₀, .nil a⟩
  | inStep he _ ih =>
    obtain ⟨σ, hσ, w⟩ := ih hn
    exact ⟨σ, hσ, .inStep he w⟩
  | @exc n j k a m b hs w _ =>
    obtain ⟨σ, hσ, hs⟩ := hs
    have hn0 : n = 0 := by omega
    subst hn0
    exact ⟨σ, hσ, .exc hs (w.zero_any rfl)⟩

/-- **Union-pooling is exact for routes using at most one excursion.** -/
theorem union_exact_one (hne : Fm.Nonempty) {S T : V → Prop} {ℓ : Nat} :
    RouteC Ein (pool Fm) S T ℓ 1 ↔ ∃ σ ∈ Fm, RouteC Ein σ S T ℓ 1 := by
  obtain ⟨σ₀, h₀⟩ := hne
  constructor
  · rintro ⟨a, c, k, n, ha, hc, h1, h2, hn, w⟩
    obtain ⟨σ, hσ, w⟩ := single_of_pool h₀ w hn
    exact ⟨σ, hσ, a, c, k, n, ha, hc, h1, h2, hn, w⟩
  · rintro ⟨σ, hσ, r⟩
    exact r.mono_exc (fun j x y h => ⟨σ, hσ, h⟩)

/-- A pooled walk with `n` excursions goes through the pool of some `n` members. -/
theorem list_of_pool {n k : Nat} {a b : V} (w : CSteps Ein (pool Fm) n k a b) :
    ∃ L : List (Nat → V → V → Prop), L.length = n ∧ (∀ σ ∈ L, σ ∈ Fm) ∧
      CSteps Ein (pool {σ | σ ∈ L}) n k a b := by
  induction w with
  | nil a => exact ⟨[], rfl, by simp, .nil a⟩
  | inStep he _ ih =>
    obtain ⟨L, hL, hLF, w⟩ := ih
    exact ⟨L, hL, hLF, .inStep he w⟩
  | @exc n j k a m b hs _ ih =>
    obtain ⟨σ, hσ, hs⟩ := hs
    obtain ⟨L, hL, hLF, w⟩ := ih
    refine ⟨σ :: L, by simp [hL], ?_, .exc ⟨σ, by simp, hs⟩ (w.mono ?_)⟩
    · intro τ hτ
      rcases List.mem_cons.1 hτ with rfl | h
      · exact hσ
      · exact hLF τ h
    · rintro j x y ⟨τ, hτ, h⟩
      exact ⟨τ, List.mem_cons_of_mem _ hτ, h⟩

/-- **The general budget.** -/
theorem union_exact_le {S T : V → Prop} {ℓ m : Nat} :
    RouteC Ein (pool Fm) S T ℓ m ↔
      ∃ L : List (Nat → V → V → Prop), L.length ≤ m ∧ (∀ σ ∈ L, σ ∈ Fm) ∧
        RouteC Ein (pool {σ | σ ∈ L}) S T ℓ m := by
  constructor
  · rintro ⟨a, c, k, n, ha, hc, h1, h2, hn, w⟩
    obtain ⟨L, hL, hLF, w⟩ := list_of_pool w
    exact ⟨L, by omega, hLF, a, c, k, n, ha, hc, h1, h2, hn, w⟩
  · rintro ⟨L, -, hLF, r⟩
    exact r.mono_exc (fun j x y ⟨σ, hσ, h⟩ => ⟨σ, hLF σ hσ, h⟩)

end Pool

/-! ## Sharpness: the correlated family at two excursions -/

namespace Correlated
open Cascade.Excursion.Correlated

/-- The family `{σ₁, σ₂}` of `Cascade.Excursion.Correlated`. -/
def Fm : Set (Nat → Fin 6 → Fin 6 → Prop) := {σ₁, σ₂}

/-- No member supplies a route `0 ⇝ 5` with any excursion budget. -/
theorem no_member_route (m : Nat) : ¬ ∃ σ ∈ Fm, RouteC Ein σ (· = 0) (· = 5) 10 m := by
  rintro ⟨σ, hσ, r⟩
  have hr : RouteW (Summary Ein σ) (· = 0) (· = 5) 10 := routeW_iff_exists_routeC.2 ⟨m, r⟩
  rcases hσ with rfl | hσ
  · exact no_route₁ hr
  · rw [Set.mem_singleton_iff] at hσ; subst hσ; exact no_route₂ hr

/-- The pooled route `0 → 1 ⇝ 2 → 3 ⇝ 4 → 5` uses exactly two excursions. -/
theorem pool_route_two : RouteC Ein (pool Fm) (· = 0) (· = 5) 10 2 := by
  have e01 : Ein 0 1 := Or.inl ⟨rfl, rfl⟩
  have e23 : Ein 2 3 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have e45 : Ein 4 5 := Or.inr (Or.inr ⟨rfl, rfl⟩)
  have x12 : pool Fm 1 1 2 := ⟨σ₁, Or.inl rfl, rfl, rfl, rfl⟩
  have x34 : pool Fm 1 3 4 := ⟨σ₂, Or.inr rfl, rfl, rfl, rfl⟩
  have h5 : CSteps Ein (pool Fm) 0 0 5 5 := .nil 5
  have h4 : CSteps Ein (pool Fm) 0 1 4 5 := .inStep e45 h5
  have h3 : CSteps Ein (pool Fm) 1 2 3 5 := .exc x34 h4
  have h2 : CSteps Ein (pool Fm) 1 3 2 5 := .inStep e23 h3
  have h1 : CSteps Ein (pool Fm) 2 4 1 5 := .exc x12 h2
  have h0 : CSteps Ein (pool Fm) 2 5 0 5 := .inStep e01 h1
  exact ⟨0, 5, 5, 2, rfl, rfl, by omega, by omega, le_refl _, h0⟩

/-- **At two excursions union-pooling is not exact.** -/
theorem two_not_exact :
    RouteC Ein (pool Fm) (· = 0) (· = 5) 10 2 ∧ ¬ ∃ σ ∈ Fm, RouteC Ein σ (· = 0) (· = 5) 10 2 :=
  ⟨pool_route_two, no_member_route 2⟩

/-- **Sharpness for every budget `m ≥ 2`.** -/
theorem not_exact_of_two_le {m : Nat} (hm : 2 ≤ m) :
    RouteC Ein (pool Fm) (· = 0) (· = 5) 10 m ∧ ¬ ∃ σ ∈ Fm, RouteC Ein σ (· = 0) (· = 5) 10 m :=
  ⟨pool_route_two.mono_budget hm, no_member_route m⟩

end Correlated

end Cascade.Research.RR14

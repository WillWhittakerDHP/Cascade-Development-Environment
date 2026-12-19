import Research.A005.SepSupport

open Inquiry (separated_of_sepCheck)


/-!
# critic-3 (A005): probes of `A005.SepSupport`

1. The coverage hypothesis `hcov` of `gluable_fix` / `fix_not_relevant` cannot be dropped.
2. In `Examples.uncertified_relevant` every other hypothesis of `fix_not_relevant` does hold.
3. The closure's accepted certificate supplies (3)'s hypotheses on the certificate side
   (`Separated` on `reduceG` gives it on `map fixG`; `monoOK` on all gives it on inside-reduced).
-/

namespace A005.SepSupport.Critic
open Cascade Cascade.Support Inquiry A005.SepSupport A005.SepSupport.Examples

/-! ## 1. Coverage is needed -/

/-- `ex 0` is fixed but not listed in `vs`, so the background does not keep it Boolean. -/
def vsH : List GV := [.ans, .aux 0]

/-- "answer 1, unless `ex 0` is out of range": certified (negative occurrence of a `[0,1]`-test). -/
def cA : G := .or (.inSet .ans [1]) (.not (.inSet (.ex 0) [0, 1]))
/-- "`aux 0`, and `aux 0` implies `ex 0 ∈ [0,1]`": reduced form outside. -/
def cB : G := .and (.bit (.aux 0)) (.or (.not (.bit (.aux 0))) (.inSet (.ex 0) [0, 1]))

theorem cA_certified : monoOK σE true cA = true := by decide
theorem cA_reduced_inside : inside Pans (fixG σE cA) = true := by decide
theorem cB_reduced_outside : inside Pans (fixG σE cB) = false := by decide
theorem sepH : Separated Pans ([cA, cB].map (fixG σE)) :=
  (separated_of_sepCheck (by decide)).1

theorem hboolE : ∀ u k, σE u = some k → dom2 u = [0, 1] ∧ k ≤ 1 := by
  intro u k hu
  simp only [σE] at hu
  split at hu
  · cases hu; exact ⟨rfl, by omega⟩
  · cases hu

theorem houtH : ReducedOutsideSat vsH dom2 [cA, cB] Pans σE :=
  ⟨fun _ => 1, fun u _ _ _ => by simp [dom2], by decide⟩

/-- Coverage fails: `ex 0` occurs in `cA` but is not in `vsH`. -/
theorem not_cov : ¬ ∀ c ∈ [cA, cB], ∀ u ∈ c.vars, u ∈ vsH := by
  intro h
  have := h cA (by simp) (.ex 0) (by simp [cA, G.vars])
  simp [vsH] at this

/-- **Without coverage, (3b) fails**: every hypothesis of `fix_not_relevant` except `hcov` holds,
`cB`'s reduced form is outside, and `cB` is relevant to excluding answer 0. -/
theorem uncovered_relevant :
    Relevant (base vsH dom2) prem (qv .ans) {0} (cat [cA, cB]) cB := by
  classical
  have hex : Excludes (base vsH dom2) prem (qv .ans) {0} {cA, cB} := by
    intro w hw h0
    have h1 := hw.2 cA (by simp)
    have h2 := hw.2 cB (by simp)
    simp only [qv, Set.mem_singleton_iff] at h0
    simp [cA, cB, G.eval, prem, h0] at h1 h2
    omega
  refine ⟨{cA, cB}, (isSupport_iff_single (by intro c hc; simp [cat] at hc ⊢; exact hc) hex).2 ?_,
    by simp⟩
  intro p hp hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · -- without cA: answer 0, everything else 1
    refine hx (fun u => if u = .ans then 0 else 1) ⟨fun u _ => ?_, fun c hc => ?_⟩ (by simp [qv])
    · by_cases h : u = .ans <;> simp [dom2, h]
    · simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with ⟨rfl | rfl, h⟩
      · exact absurd rfl h
      · simp [prem, cB, G.eval]
  · -- without cB: answer 0, ex 0 = 5 (unconstrained by the background)
    refine hx (fun u => if u = .ex 0 then 5 else 0) ⟨fun u hu => ?_, fun c hc => ?_⟩
      (by simp [qv])
    · by_cases h : u = .ex 0
      · subst h; simp [vsH] at hu
      · simp [dom2, h]
    · simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with ⟨rfl | rfl, h⟩
      · simp [prem, cA, G.eval]
      · exact absurd rfl h

/-! ## 2. The uncertified example meets every other hypothesis -/

theorem covE : ∀ c ∈ [c1, c2], ∀ u ∈ c.vars, u ∈ vsE := by decide
theorem outE : ReducedOutsideSat vsE dom2 [c1, c2] Pans σE :=
  ⟨fun _ => 1, fun u _ _ _ => by simp [dom2], by decide⟩
theorem σE_ans : σE .ans = none := rfl

/-! ## 3. The closure's certificate side gives (3)'s certificate hypotheses -/

theorem sep_map_of_reduceG {P : GV → Bool} {σ : Fixing} {cs : List G}
    (h : Separated P (reduceG σ cs)) : Separated P (cs.map (fixG σ)) := by
  intro c hc
  by_cases ht : isTT c = true
  · left
    intro u hu
    cases c <;> simp [isTT] at ht
    simp [G.vars] at hu
  · exact h c (List.mem_filter.mpr ⟨hc, by simpa using ht⟩)

theorem hm_of_all {P : GV → Bool} {σ : Fixing} {cs : List G}
    (h : ∀ c ∈ cs, monoOK σ true c = true) :
    ∀ c ∈ cs, inside P (fixG σ c) = true → monoOK σ true c = true :=
  fun c hc _ => h c hc

end A005.SepSupport.Critic

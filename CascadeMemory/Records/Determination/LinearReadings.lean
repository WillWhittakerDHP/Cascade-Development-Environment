import Mathlib

/-!
# What a linear reading of an unknown law settles

A law is a nonnegative weight on a finite type `Ω` of joint configurations, a reading is a linear map `L` on weights
(marginals, probabilities of named events, total mass, or several of these together), and the probability of a question
`q` is `μ ⬝ᵥ q`.  The file proves which questions a reading fixes for all its values (`reading_determines_iff`) or at
one value (`reading_determines_at_iff`), the sharp bounds otherwise (`le_of_reading_iff`, and for strict lower bounds
`lt_of_reading_iff`), and which values are realized at all (`exists_law_iff`).  A reading that fixes every question of
a set has at least the rank of their span (`finrank_span_le_of_reading_determines`), and some reading attains it
(`exists_reading_finrank_eq`).  Farkas' lemma over `ℚ` is `exists_nonneg_combination_iff`.

The law of the first of two bits does not fix the probability of the second (`first_passage_not_determines_second`).
-/

set_option autoImplicit false

namespace Cascade.Records.Determination

open Finset Module

section Farkas

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

private lemma combination_or_separation {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    ∀ (a : ι → W) (b : W), (∃ x : ι → ℚ, (∀ i, 0 ≤ x i) ∧ ∑ i ∈ s, x i • a i = b) ∨
      ∃ g : Dual ℚ W, (∀ i ∈ s, 0 ≤ g (a i)) ∧ g b < 0 := by
  induction s using Finset.induction_on with
  | empty =>
    intro a b
    by_cases hb : b = 0
    · exact .inl ⟨0, fun _ => le_rfl, by simp [hb]⟩
    · right
      have h : ¬ ∀ g : Dual ℚ W, g b = 0 := fun h => hb ((forall_dual_apply_eq_zero_iff ℚ b).1 h)
      push Not at h
      obtain ⟨g, hg⟩ := h
      rcases lt_or_gt_of_ne hg with h | h
      · exact ⟨g, by simp, h⟩
      · exact ⟨-g, by simp, by simpa using h⟩
  | insert n s hn ih =>
    intro a b
    rcases ih a b with ⟨x, hx, hb⟩ | ⟨g, hg, hgb⟩
    · refine .inl ⟨fun i => if i = n then 0 else x i, fun i => ?_, ?_⟩
      · dsimp only; split_ifs <;> simp [hx]
      · rw [sum_insert hn, ← hb]
        simp only [if_true, zero_smul, zero_add]
        exact sum_congr rfl fun i hi => by rw [if_neg (ne_of_mem_of_not_mem hi hn)]
    · by_cases hgn : 0 ≤ g (a n)
      · exact .inr ⟨g, by simpa using ⟨hgn, hg⟩, hgb⟩
      push Not at hgn
      let π : W →ₗ[ℚ] W := LinearMap.id - (g.smulRight ((g (a n))⁻¹ • a n))
      have hπ : ∀ v, π v = v - (g v * (g (a n))⁻¹) • a n := fun v => by simp [π, smul_smul]
      rcases ih (fun i => π (a i)) (π b) with ⟨x, hx, hb⟩ | ⟨h, hh, hhb⟩
      · left
        have hs : ∀ i ∈ s, i ≠ n := fun i hi h => hn (h ▸ hi)
        refine ⟨fun i => if i = n then (g b - ∑ i ∈ s, x i * g (a i)) * (g (a n))⁻¹ else x i,
          fun i => ?_, ?_⟩
        · dsimp only
          split_ifs
          · refine mul_nonneg_of_nonpos_of_nonpos ?_ (inv_nonpos.2 hgn.le)
            have := sum_nonneg fun i hi => mul_nonneg (hx i) (hg i hi)
            linarith
          · exact hx i
        · rw [sum_insert hn]
          dsimp only
          rw [if_pos rfl, sum_congr (g := fun i => x i • a i) rfl
            fun i hi => by rw [if_neg (hs i hi)]]
          simp only [hπ, smul_sub, sum_sub_distrib, smul_smul] at hb
          rw [← sum_smul] at hb
          have e : ∑ i ∈ s, x i * (g (a i) * (g (a n))⁻¹) =
              (∑ i ∈ s, x i * g (a i)) * (g (a n))⁻¹ := by
            rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
          rw [e] at hb
          rw [sub_mul, sub_smul, sub_eq_iff_eq_add.1 hb]
          abel
      · refine .inr ⟨h ∘ₗ π, ?_, hhb⟩
        intro i hi
        rcases mem_insert.1 hi with rfl | hi
        · simp [hπ, mul_inv_cancel₀ hgn.ne]
        · exact hh i hi

theorem exists_nonneg_combination_iff {ι : Type*} [Fintype ι] (a : ι → W) (b : W) :
    (∃ x : ι → ℚ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i • a i = b) ↔
      ∀ g : Dual ℚ W, (∀ i, 0 ≤ g (a i)) → 0 ≤ g b := by
  classical
  constructor
  · rintro ⟨x, hx, rfl⟩ g hg
    rw [map_sum]
    exact sum_nonneg fun i _ => by simpa using mul_nonneg (hx i) (hg i)
  · intro h
    rcases combination_or_separation univ a b with h' | ⟨g, hg, hb⟩
    · exact h'
    · exact absurd (h g fun i => hg i (mem_univ i)) (not_le.2 hb)

end Farkas

variable {Ω W : Type*} [Fintype Ω] [DecidableEq Ω] [AddCommGroup W] [Module ℚ W]

omit [Fintype Ω] [DecidableEq Ω] in
private lemma pos_sub_neg (d : Ω → ℚ) :
    d = (fun ω => max (d ω) 0) - fun ω => max (-d ω) 0 := by
  funext ω
  rcases le_total 0 (d ω) with h | h
  · simp [h]
  · simp [h]

private lemma dual_reading (L : (Ω → ℚ) →ₗ[ℚ] W) (g : Dual ℚ W) (μ : Ω → ℚ) :
    g (L μ) = μ ⬝ᵥ fun ω => g (L (Pi.single ω 1)) := by
  have := LinearMap.pi_apply_eq_sum_univ (g ∘ₗ L) μ
  simp only [LinearMap.comp_apply, smul_eq_mul] at this
  rw [this]
  refine sum_congr rfl fun ω _ => ?_
  congr 3
  funext ω'
  simp [Pi.single_apply, eq_comm]

theorem reading_determines_iff (G : Set Ω) (L : (Ω → ℚ) →ₗ[ℚ] W) (q : Ω → ℚ) :
    (∀ μ ν : Ω → ℚ, (∀ ω, 0 ≤ μ ω) → (∀ ω, 0 ≤ ν ω) → (∀ ω ∉ G, μ ω = 0) → (∀ ω ∉ G, ν ω = 0) →
        L μ = L ν → μ ⬝ᵥ q = ν ⬝ᵥ q) ↔
      ∃ g : Dual ℚ W, ∀ ω ∈ G, q ω = g (L (Pi.single ω 1)) := by
  classical
  constructor
  · intro h
    -- the functional `q` on weights supported in `G` vanishes on the kernel of the reading there
    let S : (Ω → ℚ) →ₗ[ℚ] (Ω → ℚ) :=
      LinearMap.pi fun ω => if ω ∈ G then LinearMap.proj ω else 0
    have hS : ∀ d ω, S d ω = if ω ∈ G then d ω else 0 := by
      intro d ω; simp only [S, LinearMap.pi_apply]; split_ifs <;> rfl
    let φ : Dual ℚ (Ω → ℚ) := ∑ ω, (q ω) • LinearMap.proj ω
    have hφ : ∀ d, φ d = d ⬝ᵥ q := by
      intro d; simp [φ, dotProduct, LinearMap.sum_apply, mul_comm]
    have hker : LinearMap.ker (L ∘ₗ S) ≤ LinearMap.ker (φ ∘ₗ S) := by
      intro d hd
      have hd' : L (S d) = 0 := hd
      have e := pos_sub_neg (S d)
      have hz : ∀ ω ∉ G, S d ω = 0 := fun ω hω => by rw [hS, if_neg hω]
      have := h (fun ω => max (S d ω) 0) (fun ω => max (-S d ω) 0) (fun _ => le_max_right _ _)
        (fun _ => le_max_right _ _)
        (fun ω hω => by simp [hz ω hω]) (fun ω hω => by simp [hz ω hω])
        (sub_eq_zero.1 (by rw [← map_sub, ← e, hd']))
      show φ (S d) = 0
      rw [hφ, e, sub_dotProduct, this, sub_self]
    obtain ⟨g, hg⟩ := LinearMap.mem_range.1
      ((LinearMap.range_dualMap_eq_dualAnnihilator_ker (L ∘ₗ S)).symm ▸
        (Submodule.mem_dualAnnihilator _).2 fun d hd => hker hd :
        φ ∘ₗ S ∈ LinearMap.range (L ∘ₗ S).dualMap)
    refine ⟨g, fun ω hω => ?_⟩
    have h1 : S (Pi.single ω 1) = Pi.single ω 1 := by
      funext ω'
      rw [hS]
      by_cases e : ω' = ω
      · subst e; simp [hω]
      · simp [e]
    have := LinearMap.congr_fun hg (Pi.single ω 1)
    simp only [LinearMap.dualMap_apply, LinearMap.comp_apply, h1, hφ] at this
    rw [this]; simp
  · rintro ⟨g, hg⟩ μ ν _ _ hμ hν hL
    have key : ∀ w : Ω → ℚ, (∀ ω ∉ G, w ω = 0) → w ⬝ᵥ q = g (L w) := by
      intro w hw
      rw [dual_reading]
      refine sum_congr rfl fun ω _ => ?_
      by_cases hω : ω ∈ G
      · rw [hg ω hω]
      · simp [hw ω hω]
    rw [key μ hμ, key ν hν, hL]

/-- The configurations that carry weight in some law with the same reading as `μ₀`; the value `L μ₀` forces
every other configuration to weight zero. -/
def possibleSupport (L : (Ω → ℚ) →ₗ[ℚ] W) (μ₀ : Ω → ℚ) : Set Ω :=
  {ω | ∃ ν : Ω → ℚ, (∀ ω, 0 ≤ ν ω) ∧ L ν = L μ₀ ∧ ν ω ≠ 0}

theorem reading_determines_at_iff (L : (Ω → ℚ) →ₗ[ℚ] W) (q μ₀ : Ω → ℚ) (h₀ : ∀ ω, 0 ≤ μ₀ ω) :
    (∀ ν : Ω → ℚ, (∀ ω, 0 ≤ ν ω) → L ν = L μ₀ → ν ⬝ᵥ q = μ₀ ⬝ᵥ q) ↔
      ∃ g : Dual ℚ W, ∀ ω ∈ possibleSupport L μ₀, q ω = g (L (Pi.single ω 1)) := by
  classical
  rw [← reading_determines_iff]
  constructor
  · intro h μ ν hμ hν hμG hνG hL
    -- an average of witnesses is positive on the whole possible support
    have hw : ∀ ω, ∃ ν : Ω → ℚ, (∀ ω, 0 ≤ ν ω) ∧ L ν = L μ₀ ∧
        (ω ∈ possibleSupport L μ₀ → ν ω ≠ 0) := by
      intro ω
      by_cases hω : ω ∈ possibleSupport L μ₀
      · obtain ⟨ν, a, b, c⟩ := hω; exact ⟨ν, a, b, fun _ => c⟩
      · exact ⟨μ₀, h₀, rfl, fun h => absurd h hω⟩
    choose w hw0 hwL hwp using hw
    set S : Ω → ℚ := ∑ ω, w ω with hSdef
    have hS : ∀ ω, S ω = ∑ ω', w ω' ω := fun ω => by simp [S]
    have hSL : L S = (#(univ : Finset Ω) : ℚ) • L μ₀ := by
      simp [S, map_sum, hwL, Nat.cast_smul_eq_nsmul]
    have hS0 : ∀ ω, 0 ≤ S ω := fun ω => by rw [hS]; exact sum_nonneg fun ω' _ => hw0 ω' ω
    have hSp : ∀ ω ∈ possibleSupport L μ₀, 0 < S ω := fun ω hω => by
      rw [hS]
      exact lt_of_lt_of_le (lt_of_le_of_ne (hw0 ω ω) (hwp ω hω).symm)
        (single_le_sum (f := fun ω' => w ω' ω) (fun ω' _ => hw0 ω' ω) (mem_univ ω))
    rcases isEmpty_or_nonempty Ω with hΩ | hΩ
    · simp [dotProduct]
    have hN : (0 : ℚ) < #(univ : Finset Ω) := by exact_mod_cast univ_nonempty.card_pos
    -- a common step size
    obtain ⟨ε, hε, hεS⟩ : ∃ ε : ℚ, 0 < ε ∧ ∀ ω, 0 ≤ S ω + ε * (μ ω - ν ω) := by
      have : ∀ ω, ∃ ε : ℚ, 0 < ε ∧ ∀ δ, 0 < δ → δ ≤ ε → 0 ≤ S ω + δ * (μ ω - ν ω) := by
        intro ω
        by_cases hω : ω ∈ possibleSupport L μ₀
        · refine ⟨S ω / (ν ω + 1), div_pos (hSp ω hω) (by linarith [hν ω]), fun δ hδ hle => ?_⟩
          rw [le_div_iff₀ (by linarith [hν ω])] at hle
          nlinarith [mul_nonneg hδ.le (hμ ω)]
        · exact ⟨1, one_pos, fun δ _ _ => by simp [hμG ω hω, hνG ω hω, hS0 ω]⟩
      choose e he hee using this
      refine ⟨univ.inf' univ_nonempty e, (lt_inf'_iff _).2 fun ω _ => he ω, fun ω =>
        hee ω _ ((lt_inf'_iff _).2 fun ω _ => he ω) (inf'_le _ (mem_univ ω))⟩
    have key : ∀ v : Ω → ℚ, (∀ ω, 0 ≤ v ω) → L v = (#(univ : Finset Ω) : ℚ) • L μ₀ →
        v ⬝ᵥ q = (#(univ : Finset Ω) : ℚ) * (μ₀ ⬝ᵥ q) := by
      intro v hv hvL
      have := h ((#(univ : Finset Ω) : ℚ)⁻¹ • v)
        (fun ω => mul_nonneg (inv_nonneg.2 hN.le) (hv ω))
        (by rw [map_smul, hvL, smul_smul, inv_mul_cancel₀ hN.ne', one_smul])
      rw [smul_dotProduct, smul_eq_mul] at this
      rw [← this]; field_simp
    have h1 := key S hS0 hSL
    have h2 := key (S + ε • (μ - ν)) hεS (by simp [hSL, hL])
    rw [add_dotProduct, smul_dotProduct, sub_dotProduct, h1, smul_eq_mul] at h2
    have : ε * (μ ⬝ᵥ q - ν ⬝ᵥ q) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hε.ne'
    · linarith
  · intro h ν hν hL
    refine h ν μ₀ hν h₀ (fun ω hω => ?_) (fun ω hω => ?_) hL
    · by_contra hne; exact hω ⟨ν, hν, hL, hne⟩
    · by_contra hne; exact hω ⟨μ₀, h₀, rfl, hne⟩

private lemma reading_eq_sum (L : (Ω → ℚ) →ₗ[ℚ] W) (μ : Ω → ℚ) :
    L μ = ∑ ω, μ ω • L (Pi.single ω 1) := by
  conv_lhs => rw [← univ_sum_single μ, map_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [← map_smul]; congr 1
  funext ω'; simp [Pi.single_apply]

theorem exists_law_iff (L : (Ω → ℚ) →ₗ[ℚ] W) (m : W) :
    (∃ μ : Ω → ℚ, (∀ ω, 0 ≤ μ ω) ∧ L μ = m) ↔
      ∀ g : Dual ℚ W, (∀ ω, 0 ≤ g (L (Pi.single ω 1))) → 0 ≤ g m := by
  rw [← exists_nonneg_combination_iff (fun ω => L (Pi.single ω 1)) m]
  exact exists_congr fun μ => and_congr_right fun _ => by rw [reading_eq_sum L μ]

theorem le_of_reading_iff (L : (Ω → ℚ) →ₗ[ℚ] W) (q μ₀ : Ω → ℚ) (h₀ : ∀ ω, 0 ≤ μ₀ ω) (c : ℚ) :
    (∀ μ : Ω → ℚ, (∀ ω, 0 ≤ μ ω) → L μ = L μ₀ → μ ⬝ᵥ q ≤ c) ↔
      ∃ g : Dual ℚ W, (∀ ω, q ω ≤ g (L (Pi.single ω 1))) ∧ g (L μ₀) ≤ c := by
  constructor
  · intro h
    by_contra hn
    -- without a dual bound, `(0, 1)` is a nonnegative combination of the points `(L e_ω, q ω)` and `(-L μ₀, -c)`
    let a : Option Ω → W × ℚ := fun o => o.elim (-L μ₀, -c) fun ω => (L (Pi.single ω 1), q ω)
    have hcomb : ∃ x : Option Ω → ℚ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i • a i = (0, 1) := by
      rw [exists_nonneg_combination_iff]
      intro g hg
      by_contra hlt
      push Not at hlt
      set t := g (0, 1) with ht
      have hsplit : ∀ (w : W) (r : ℚ), g (w, r) = g (w, 0) + r * t := by
        intro w r
        rw [ht, ← smul_eq_mul, ← map_smul, ← map_add]; simp
      refine hn ⟨(-t)⁻¹ • (g ∘ₗ LinearMap.inl ℚ W ℚ), fun ω => ?_, ?_⟩
      · have := hg (some ω)
        simp only [a, Option.elim_some, hsplit _ (q ω)] at this
        simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.inl_apply, smul_eq_mul]
        rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
      · have := hg none
        simp only [a, Option.elim_none, hsplit _ (-c)] at this
        have e : g (-L μ₀, 0) = - g (L μ₀, 0) := by
          rw [← map_neg g, Prod.neg_mk, neg_zero]
        simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.inl_apply, smul_eq_mul]
        rw [inv_mul_eq_div, div_le_iff₀ (by linarith)]; linarith
    obtain ⟨x, hx, hsum⟩ := hcomb
    rw [Fintype.sum_option] at hsum
    let y : Ω → ℚ := fun ω => x (some ω)
    have h1 : L y = x none • L μ₀ := by
      have := congrArg Prod.fst hsum
      simp only [a, Option.elim_none, Option.elim_some, Prod.fst_add, Prod.smul_fst,
        Prod.fst_sum, smul_neg] at this
      rw [reading_eq_sum L y]
      exact (neg_add_eq_zero.1 this).symm
    have h2 : y ⬝ᵥ q = x none * c + 1 := by
      have := congrArg Prod.snd hsum
      simp only [a, Option.elim_none, Option.elim_some, Prod.snd_add, Prod.smul_snd,
        Prod.snd_sum, smul_eq_mul] at this
      simp only [dotProduct, y]; linarith
    rcases (hx none).lt_or_eq with hpos | hzero
    · have := h ((x none)⁻¹ • y) (fun ω => mul_nonneg (inv_nonneg.2 hpos.le) (hx _))
        (by rw [map_smul, h1, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul])
      rw [smul_dotProduct, h2, smul_eq_mul, inv_mul_le_iff₀ hpos] at this
      linarith
    · rw [← hzero] at h1 h2
      have hc := h μ₀ h₀ rfl
      have := h (μ₀ + (c - μ₀ ⬝ᵥ q + 1) • y)
        (fun ω => add_nonneg (h₀ ω) (mul_nonneg (by linarith) (hx _))) (by simp [h1])
      rw [add_dotProduct, smul_dotProduct, h2, smul_eq_mul] at this
      linarith
  · rintro ⟨g, hg, hc⟩ μ hμ hL
    refine le_trans ?_ hc
    rw [← hL, dual_reading]
    exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hg ω) (hμ ω)

theorem lt_of_reading_iff (L : (Ω → ℚ) →ₗ[ℚ] W) (q μ₀ : Ω → ℚ) (h₀ : ∀ ω, 0 ≤ μ₀ ω) (ℓ : ℚ) :
    (∀ μ : Ω → ℚ, (∀ ω, 0 ≤ μ ω) → L μ = L μ₀ → ℓ < μ ⬝ᵥ q) ↔
      ∃ g : Dual ℚ W, (∀ ω, g (L (Pi.single ω 1)) ≤ q ω) ∧ ℓ < g (L μ₀) := by
  constructor
  · intro h
    -- no nonnegative unknowns with these readings and a slack give the question the value `ℓ`
    have hn := (exists_nonneg_combination_iff
      (fun o : Option Ω => o.elim ((0, 1) : W × ℚ) fun ω => (L (Pi.single ω 1), q ω)) (L μ₀, ℓ)).not.1 (by
        rintro ⟨x, hx, e⟩
        simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
          Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, zero_add, smul_eq_mul, mul_one] at e
        have := h (fun ω => x (some ω)) (fun _ => hx _) ((reading_eq_sum L _).trans e.1)
        have h0 := hx none
        simp only [dotProduct] at this
        linarith [e.2])
    push Not at hn
    obtain ⟨g, hg, hlt⟩ := hn
    have split (w : W) (r : ℚ) : g (w, r) = g (w, 0) + r * g (0, 1) := by
      rw [← smul_eq_mul, ← map_smul, ← map_add]; simp
    have ht : 0 ≤ g (0, 1) := hg none
    have hω (ω) : 0 ≤ g (L (Pi.single ω 1), 0) + q ω * g (0, 1) := split _ _ ▸ hg (some ω)
    rw [split] at hlt
    rcases ht.eq_or_lt with ht | ht
    · -- without the slack the readings `L μ₀` would themselves be impossible
      have : 0 ≤ (g ∘ₗ LinearMap.inl ℚ W ℚ) (L μ₀) := by
        rw [reading_eq_sum, map_sum]
        exact sum_nonneg fun ω _ => by
          simpa using mul_nonneg (h₀ ω) (by simpa [← ht] using hω ω)
      simp [← ht] at hlt this
      linarith
    · refine ⟨-((g (0, 1))⁻¹ • (g ∘ₗ LinearMap.inl ℚ W ℚ)), fun ω => ?_, ?_⟩ <;>
        simp only [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.inl_apply, smul_eq_mul,
          inv_mul_eq_div, ← neg_div]
      · rw [div_le_iff₀ ht]; linarith [hω ω]
      · rw [lt_div_iff₀ ht]; linarith
  · rintro ⟨g, hg, hlt⟩ μ hμ e
    refine hlt.trans_le ?_
    rw [← e, reading_eq_sum, map_sum, dotProduct]
    exact sum_le_sum fun ω _ => by simpa using mul_le_mul_of_nonneg_left (hg ω) (hμ ω)

theorem finrank_span_le_of_reading_determines [FiniteDimensional ℚ W] (L : (Ω → ℚ) →ₗ[ℚ] W)
    (𝒬 : Set (Ω → ℚ))
    (h : ∀ q ∈ 𝒬, ∀ μ ν : Ω → ℚ, (∀ ω, 0 ≤ μ ω) → (∀ ω, 0 ≤ ν ω) → L μ = L ν →
      μ ⬝ᵥ q = ν ⬝ᵥ q) :
    finrank ℚ (Submodule.span ℚ 𝒬) ≤ finrank ℚ (LinearMap.range L) := by
  let T : Dual ℚ W →ₗ[ℚ] (Ω → ℚ) := LinearMap.pi fun ω => (Dual.eval ℚ W) (L (Pi.single ω 1))
  let e : Dual ℚ (Ω → ℚ) →ₗ[ℚ] (Ω → ℚ) := LinearMap.pi fun ω => (Dual.eval ℚ _) (Pi.single ω 1)
  have hle : Submodule.span ℚ 𝒬 ≤ (LinearMap.range L.dualMap).map e := by
    refine Submodule.span_le.2 fun q hq => ?_
    obtain ⟨g, hg⟩ := (reading_determines_iff Set.univ L q).1
      fun μ ν a b _ _ c => h q hq μ ν a b c
    exact ⟨L.dualMap g, ⟨g, rfl⟩, funext fun ω => (hg ω trivial).symm⟩
  calc _ ≤ finrank ℚ ((LinearMap.range L.dualMap).map e) := Submodule.finrank_mono hle
    _ ≤ finrank ℚ (LinearMap.range L.dualMap) := Submodule.finrank_map_le _ _
    _ = _ := LinearMap.finrank_range_dualMap_eq_finrank_range L

theorem exists_reading_finrank_eq (𝒬 : Set (Ω → ℚ)) :
    ∃ L : (Ω → ℚ) →ₗ[ℚ] Dual ℚ (Submodule.span ℚ 𝒬),
      (∀ q ∈ 𝒬, ∀ μ ν : Ω → ℚ, L μ = L ν → μ ⬝ᵥ q = ν ⬝ᵥ q) ∧
        finrank ℚ (LinearMap.range L) = finrank ℚ (Submodule.span ℚ 𝒬) := by
  let L : (Ω → ℚ) →ₗ[ℚ] Dual ℚ (Submodule.span ℚ 𝒬) :=
    LinearMap.mk₂ ℚ (fun μ q => μ ⬝ᵥ (q : Ω → ℚ)) (fun _ _ _ => add_dotProduct _ _ _)
      (fun _ _ _ => smul_dotProduct _ _ _) (fun _ _ _ => dotProduct_add _ _ _) fun _ _ _ => dotProduct_smul _ _ _
  have h : ∀ q ∈ 𝒬, ∀ μ ν : Ω → ℚ, L μ = L ν → μ ⬝ᵥ q = ν ⬝ᵥ q := fun q hq _ _ e =>
    LinearMap.congr_fun e ⟨q, Submodule.subset_span hq⟩
  exact ⟨L, h, ((Submodule.finrank_le _).trans_eq Subspace.dual_finrank_eq).antisymm
    (finrank_span_le_of_reading_determines L 𝒬 fun q hq μ ν _ _ => h q hq μ ν)⟩

/-- The law of the record `ρ` under a weight. -/
def recordLaw {C : Type*} [DecidableEq C] (ρ : Ω → C) : (Ω → ℚ) →ₗ[ℚ] (C → ℚ) :=
  LinearMap.pi fun v => ∑ ω, if ρ ω = v then LinearMap.proj ω else 0

omit [DecidableEq Ω] in
theorem recordLaw_apply {C : Type*} [DecidableEq C] (ρ : Ω → C) (μ : Ω → ℚ) (v : C) :
    recordLaw ρ μ v = ∑ ω, if ρ ω = v then μ ω else 0 := by
  simp only [recordLaw, LinearMap.pi_apply, LinearMap.sum_apply]
  exact sum_congr rfl fun ω _ => by split_ifs <;> rfl

theorem recordLaw_determines_iff {C : Type*} [DecidableEq C] (G : Set Ω) (ρ : Ω → C) (q : Ω → ℚ) :
    (∀ μ ν : Ω → ℚ, (∀ ω, 0 ≤ μ ω) → (∀ ω, 0 ≤ ν ω) → (∀ ω ∉ G, μ ω = 0) → (∀ ω ∉ G, ν ω = 0) →
        recordLaw ρ μ = recordLaw ρ ν → μ ⬝ᵥ q = ν ⬝ᵥ q) ↔
      ∀ ω ∈ G, ∀ ω' ∈ G, ρ ω = ρ ω' → q ω = q ω' := by
  classical
  have hs : ∀ ω, recordLaw ρ (Pi.single ω 1) = Pi.single (ρ ω) 1 := by
    intro ω; funext v
    rw [recordLaw_apply, sum_eq_single ω (fun ω' _ h => by simp [h]) (by simp)]
    simp [Pi.single_apply, eq_comm]
  constructor
  · intro h ω hω ω' hω' e
    obtain ⟨g, hg⟩ := (reading_determines_iff G (recordLaw ρ) q).1 h
    rw [hg ω hω, hg ω' hω', hs, hs, e]
  · intro h
    -- choose a value for each record that occurs
    let f : C → ℚ := fun v => if hv : ∃ ω ∈ G, ρ ω = v then q hv.choose else 0
    have hf : ∀ ω ∈ G, q ω = f (ρ ω) := by
      intro ω hω
      have hv : ∃ ω' ∈ G, ρ ω' = ρ ω := ⟨ω, hω, rfl⟩
      simp only [f, dif_pos hv]
      exact h ω hω _ hv.choose_spec.1 hv.choose_spec.2.symm
    intro μ ν _ _ hμ hν hL
    have key : ∀ w : Ω → ℚ, (∀ ω ∉ G, w ω = 0) →
        w ⬝ᵥ q = ∑ v ∈ univ.image ρ, recordLaw ρ w v * f v := by
      intro w hw
      simp only [recordLaw_apply, ← sum_filter, sum_mul, dotProduct]
      rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image ρ) (g := ρ) (by simp)]
      refine sum_congr rfl fun v _ => sum_congr rfl fun ω hω => ?_
      by_cases hG : ω ∈ G
      · rw [hf ω hG, (mem_filter.1 hω).2]
      · simp [hw ω hG]
    rw [key μ hμ, key ν hν, hL]

theorem first_passage_not_determines_second :
    ∃ μ ν : Bool × Bool → ℚ, (∀ ω, 0 ≤ μ ω) ∧ (∀ ω, 0 ≤ ν ω) ∧ ∑ ω, μ ω = 1 ∧ ∑ ω, ν ω = 1 ∧
      recordLaw Prod.fst μ = recordLaw Prod.fst ν ∧
        (μ ⬝ᵥ fun ω => if ω.2 then 1 else 0) ≠ ν ⬝ᵥ fun ω => if ω.2 then 1 else 0 := by
  refine ⟨fun ω => if ω = (true, true) then 1 else 0, fun ω => if ω = (true, false) then 1 else 0,
    fun ω => by dsimp only; split_ifs <;> norm_num, fun ω => by dsimp only; split_ifs <;> norm_num,
    by simp, by simp, ?_, by
      simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool]; norm_num⟩
  funext v
  simp only [recordLaw_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  cases v <;> norm_num

end Cascade.Records.Determination

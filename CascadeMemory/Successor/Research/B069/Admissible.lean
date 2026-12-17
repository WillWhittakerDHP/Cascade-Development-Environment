import Research.B069.Records

/-!
# B069: records determine `P(Q)` on admissible configurations — the converse

`Research/B069/Records.lean` proves sufficiency (`recordsDetermineOn_of_decomp`): if `1_Q`
agrees on the admissible set `G` with a sum `∑ j, f j` where each `f j` depends only on the
coordinates in `R j`, then the records on the `R j` determine `P(Q)` over nonnegative laws
vanishing off `G`.

Here we prove the converse (`decomp_of_recordsDetermineOn`) and the characterization
`recordsDetermineOn_iff`. The argument is linear algebra over `ℚ`:

* the functions decomposable on `G` form a subspace `decompSubmodule G R` of `(ι → Bool) → ℚ`;
* if `qv Q` lies outside it, a linear functional `φ` kills the subspace but not `qv Q`
  (`Submodule.exists_le_ker_of_notMem`); its coordinate vector `d ω = φ(e_ω)` vanishes off `G`
  (point masses off `G` are decomposable, with `f = 0`) and has zero record on every `R j`
  (fibre indicators of `res (R j)` are decomposable);
* the positive and negative parts of `d` are nonnegative laws vanishing off `G` with equal
  records, but `P d⁺ Q − P d⁻ Q = φ (qv Q) ≠ 0`.

Consequences: nonnegativity is irrelevant (`recordsDetermineOn_iff_signed`), and with `G`
everything the criterion of `recordsDetermine_iff` is recovered as a global decomposition
(`recordsDetermine_iff_decomp`).
-/

namespace B069.Records

open Finset

section Admissible

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*}

omit [Fintype ι] [DecidableEq ι] in
lemma dependsOn_zero (R : Finset ι) : DependsOn R (0 : (ι → Bool) → ℚ) := fun _ _ _ => rfl

omit [Fintype ι] [DecidableEq ι] in
lemma DependsOn.add {R : Finset ι} {f g : (ι → Bool) → ℚ} (hf : DependsOn R f)
    (hg : DependsOn R g) : DependsOn R (f + g) :=
  fun ω ω' h => by simp [hf ω ω' h, hg ω ω' h]

omit [Fintype ι] [DecidableEq ι] in
lemma DependsOn.smul {R : Finset ι} {f : (ι → Bool) → ℚ} (c : ℚ) (hf : DependsOn R f) :
    DependsOn R (c • f) :=
  fun ω ω' h => by simp [hf ω ω' h]

/-- `g` agrees on `G` with a sum of functions, the `j`-th depending only on the `R j`
coordinates. -/
def DecomposableOn [Fintype κ] (G : Set (ι → Bool)) (R : κ → Finset ι)
    (g : (ι → Bool) → ℚ) : Prop :=
  ∃ f : κ → (ι → Bool) → ℚ, (∀ j, DependsOn (R j) (f j)) ∧ ∀ ω ∈ G, g ω = ∑ j, f j ω

/-- The functions decomposable on `G` form a `ℚ`-subspace. -/
def decompSubmodule [Fintype κ] (G : Set (ι → Bool)) (R : κ → Finset ι) :
    Submodule ℚ ((ι → Bool) → ℚ) where
  carrier := {g | DecomposableOn G R g}
  zero_mem' := ⟨fun _ => 0, fun _ => dependsOn_zero _, fun ω _ => by simp⟩
  add_mem' := by
    rintro g h ⟨f, hf, hfg⟩ ⟨f', hf', hfh⟩
    refine ⟨fun j => f j + f' j, fun j => (hf j).add (hf' j), fun ω hω => ?_⟩
    simp [hfg ω hω, hfh ω hω, sum_add_distrib]
  smul_mem' := by
    rintro c g ⟨f, hf, hfg⟩
    refine ⟨fun j => c • f j, fun j => (hf j).smul c, fun ω hω => ?_⟩
    simp [hfg ω hω, mul_sum]

omit [Fintype ι] [DecidableEq ι] in
/-- The indicator of a fibre of `res R` depends only on the `R` coordinates. -/
lemma fibre_dependsOn (R : Finset ι) (v : R → Bool) :
    DependsOn R (fun ω => if res R ω = v then (1 : ℚ) else 0) := by
  intro ω ω' h
  have : res R ω = res R ω' := funext fun i => h i i.2
  simp only [this]

/-- **Converse of `recordsDetermineOn_of_decomp`.** If the records on the `R j` determine
`P(Q)` over nonnegative laws vanishing off `G`, then `1_Q` agrees on `G` with a sum of
functions, the `j`-th depending only on the `R j` coordinates. -/
theorem decomp_of_recordsDetermineOn [Fintype κ] (G : Set (ι → Bool)) (R : κ → Finset ι)
    (Q : (ι → Bool) → Bool) (h : RecordsDetermineOn G R Q) :
    ∃ f : κ → (ι → Bool) → ℚ, (∀ j, DependsOn (R j) (f j)) ∧ ∀ ω ∈ G, qv Q ω = ∑ j, f j ω := by
  classical
  by_contra hn
  have hnot : qv Q ∉ decompSubmodule G R := hn
  obtain ⟨φ, hφQ, hφS⟩ := Submodule.exists_le_ker_of_notMem hnot
  obtain ⟨d, hd⟩ : ∃ d : (ι → Bool) → ℚ,
      d = fun ω => φ (fun ω' => if ω = ω' then 1 else 0) := ⟨_, rfl⟩
  have hφ : ∀ g, φ g = ∑ ω, d ω * g ω := by
    intro g
    rw [LinearMap.pi_apply_eq_sum_univ φ g]
    refine sum_congr rfl fun ω _ => ?_
    rw [hd, smul_eq_mul, mul_comm]
  have hdG : ∀ ω, ω ∉ G → d ω = 0 := by
    intro ω hω
    rw [hd]
    apply hφS
    refine ⟨fun _ => 0, fun _ => dependsOn_zero _, fun ω' hω' => ?_⟩
    have : ω ≠ ω' := fun e => hω (e ▸ hω')
    simp [this]
  have hrec : ∀ j v, record d (R j) v = 0 := by
    intro j v
    have hmem : (fun ω => if res (R j) ω = v then (1 : ℚ) else 0) ∈ decompSubmodule G R := by
      refine ⟨fun j' => if j' = j then (fun ω => if res (R j) ω = v then (1 : ℚ) else 0)
        else 0, fun j' => ?_, fun ω _ => ?_⟩
      · by_cases hj : j' = j
        · subst hj; simp only [ite_true]; exact fibre_dependsOn _ v
        · simp only [hj, ite_false]; exact dependsOn_zero _
      · rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
        simp
    have h0 := hφS hmem
    rw [LinearMap.mem_ker, hφ] at h0
    rw [← h0]
    unfold record
    refine sum_congr rfl fun ω _ => ?_
    split_ifs <;> simp
  set μ : (ι → Bool) → ℚ := fun ω => max (d ω) 0 with hμ
  set ν : (ι → Bool) → ℚ := fun ω => max (-d ω) 0 with hν
  have hdμν : d = fun ω => μ ω - ν ω := by
    funext ω
    simp only [μ, ν]
    rcases le_total 0 (d ω) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
  have hsame : SameRecords R μ ν := by
    intro j
    funext v
    have h0 := hrec j v
    rw [hdμν, record_sub] at h0
    simpa [sub_eq_zero] using h0
  have hμG : ∀ ω, ω ∉ G → μ ω = 0 := fun ω hω => by simp [μ, hdG ω hω]
  have hνG : ∀ ω, ω ∉ G → ν ω = 0 := fun ω hω => by simp [ν, hdG ω hω]
  have heq := h μ ν (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) hμG hνG hsame
  apply hφQ
  rw [hφ, ← P_eq_sum_mul, hdμν, P_sub, heq, sub_self]

/-- **Characterization on admissible configurations.** -/
theorem recordsDetermineOn_iff [Fintype κ] (G : Set (ι → Bool)) (R : κ → Finset ι)
    (Q : (ι → Bool) → Bool) :
    RecordsDetermineOn G R Q ↔
      ∃ f : κ → (ι → Bool) → ℚ, (∀ j, DependsOn (R j) (f j)) ∧
        ∀ ω ∈ G, qv Q ω = ∑ j, f j ω :=
  ⟨decomp_of_recordsDetermineOn G R Q, fun ⟨f, hf, hQ⟩ =>
    recordsDetermineOn_of_decomp G R Q f hf hQ⟩

/-- Records determine `P(Q)` over **signed** weights vanishing off `G`. -/
def SignedRecordsDetermineOn (G : Set (ι → Bool)) (R : κ → Finset ι)
    (Q : (ι → Bool) → Bool) : Prop :=
  ∀ μ ν : (ι → Bool) → ℚ, (∀ ω, ω ∉ G → μ ω = 0) → (∀ ω, ω ∉ G → ν ω = 0) →
    SameRecords R μ ν → P μ Q = P ν Q

/-- Nonnegativity is irrelevant on admissible configurations too. -/
theorem recordsDetermineOn_iff_signed [Fintype κ] (G : Set (ι → Bool)) (R : κ → Finset ι)
    (Q : (ι → Bool) → Bool) :
    RecordsDetermineOn G R Q ↔ SignedRecordsDetermineOn G R Q := by
  constructor
  · intro h μ ν hμ hν hr
    obtain ⟨f, hf, hQ⟩ := decomp_of_recordsDetermineOn G R Q h
    -- `recordsDetermineOn_of_decomp` never uses nonnegativity; rerun it on signed weights.
    have key : ∀ w : (ι → Bool) → ℚ, (∀ ω, ω ∉ G → w ω = 0) →
        P w Q = ∑ j, ∑ v : R j → Bool, f j (ext (R j) v) * record w (R j) v := by
      intro w hw
      rw [P_eq_sum_mul]
      have : ∀ ω, w ω * qv Q ω = ∑ j, w ω * f j ω := by
        intro ω
        by_cases hω : ω ∈ G
        · rw [hQ ω hω, mul_sum]
        · simp [hw ω hω]
      simp_rw [this]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_of_dependsOn w (R j) (f j) (hf j)
    rw [key μ hμ, key ν hν]
    exact sum_congr rfl fun j _ => by rw [hr j]
  · intro h μ ν _ _ hμ hν hr
    exact h μ ν hμ hν hr

/-- With every configuration admissible, `RecordsDetermineOn` is `RecordsDetermine`. -/
theorem recordsDetermineOn_univ (R : κ → Finset ι) (Q : (ι → Bool) → Bool) :
    RecordsDetermineOn Set.univ R Q ↔ RecordsDetermine R Q :=
  ⟨fun h μ ν hμ hν hr => h μ ν hμ hν (fun _ h' => absurd (Set.mem_univ _) h')
      (fun _ h' => absurd (Set.mem_univ _) h') hr,
    fun h μ ν hμ hν _ _ hr => h μ ν hμ hν hr⟩

/-- Global form: the records determine `P(Q)` iff `1_Q` is everywhere a sum of
record-local functions; hence (by `recordsDetermine_iff`) iff the inclusion–exclusion
coefficients are covered. -/
theorem recordsDetermine_iff_decomp [Fintype κ] (R : κ → Finset ι) (Q : (ι → Bool) → Bool) :
    RecordsDetermine R Q ↔
      ∃ f : κ → (ι → Bool) → ℚ, (∀ j, DependsOn (R j) (f j)) ∧ ∀ ω, qv Q ω = ∑ j, f j ω := by
  rw [← recordsDetermineOn_univ, recordsDetermineOn_iff]
  simp

/-- Decomposability everywhere is equivalent to the coefficient criterion. -/
theorem coeffCovered_iff_decomp [Fintype κ] (R : κ → Finset ι) (Q : (ι → Bool) → Bool) :
    CoeffCovered R Q ↔
      ∃ f : κ → (ι → Bool) → ℚ, (∀ j, DependsOn (R j) (f j)) ∧ ∀ ω, qv Q ω = ∑ j, f j ω := by
  rw [← recordsDetermine_iff, recordsDetermine_iff_decomp]

/-- With no admissible configuration everything is determined. -/
theorem recordsDetermineOn_empty (R : κ → Finset ι) (Q : (ι → Bool) → Bool) :
    RecordsDetermineOn (∅ : Set (ι → Bool)) R Q := by
  intro μ ν _ _ hμ hν _
  have h1 : μ = 0 := funext fun ω => hμ ω (Set.notMem_empty ω)
  have h2 : ν = 0 := funext fun ω => hν ω (Set.notMem_empty ω)
  rw [h1, h2]

end Admissible

section Four

/-- Adverse case: `Q0 = AB ∨ CD` admits **no** decomposition over `{A,B,C}`, `{B,C,D}` on all
configurations (only once "all four work" is excluded, `Q0_determinedOn_G4`). -/
theorem Q0_not_decomposable_R2 :
    ¬ ∃ f : Fin 2 → (Fin 4 → Bool) → ℚ, (∀ j, DependsOn (R2 j) (f j)) ∧
      ∀ ω, qv Q0 ω = ∑ j, f j ω := by
  rw [← recordsDetermine_iff_decomp]
  exact Q0_not_determined_R2

/-- The converse recovers a decomposition on `G4` from determination alone. -/
theorem Q0_decomposable_G4 :
    ∃ f : Fin 2 → (Fin 4 → Bool) → ℚ, (∀ j, DependsOn (R2 j) (f j)) ∧
      ∀ ω ∈ G4, qv Q0 ω = ∑ j, f j ω :=
  decomp_of_recordsDetermineOn G4 R2 Q0 Q0_determinedOn_G4

end Four

end B069.Records

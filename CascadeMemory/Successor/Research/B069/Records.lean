import Mathlib

/-!
# B069: which records determine `P(Q)` — the inclusion–exclusion criterion

Configurations `ω : ι → Bool` on a finite set of parts; a law is `w : (ι → Bool) → ℚ`;
`P w E = ∑ ω, if E ω then w ω else 0` (as in `B069.Reliability.P`, re-declared here).
The record of `w` on `R : Finset ι` is its marginal on the `R`-coordinates.

1. `expansion`, `P_expansion`: `1_Q = ∑_T coeff Q T · [all of T work]` (Möbius inversion),
   hence `P(Q) = ∑_T coeff Q T · P(all of T work)` for any signed weight.
   `coeff_unique`: the coefficients are the only such representation.
2. `recordsDetermine_iff`: the records on `R j` fix `P(Q)` over all nonnegative laws iff every
   `T` with `coeff Q T ≠ 0` lies inside some `R j` (same criterion for signed weights).
   The witness for (⇒) is the positive/negative part of the parity measure on the cube of `T`.
   Instances: `Q0 = AB ∨ CD` is not determined by `{A,B,C},{B,C,D}` nor by all four 3-subsets;
   `Q1 = AB ∨ CD ∨ BC` is determined by both.
3. `recordsDetermineOn_of_decomp`: on admissible configurations `G`, a decomposition
   `1_Q = ∑_j f_j` (on `G`) with `f_j` a function of the `R j`-coordinates suffices.
   Instance `Q0_determinedOn_G4`: excluding "all four work", `Q0` becomes determined.
4. `law_eq_of_parallel`: total mass plus all `P(some part of S works)` determine the law;
   `parallel_not_enough`: without the total mass they do not.
-/

namespace B069.Records

open Finset

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weight of an event (same definition as `B069.Reliability.P`). -/
def P (w : (ι → Bool) → ℚ) (E : (ι → Bool) → Bool) : ℚ := ∑ ω, if E ω then w ω else 0

/-- A Boolean question as a `0/1` rational. -/
def qv (Q : (ι → Bool) → Bool) (ω : ι → Bool) : ℚ := if Q ω then 1 else 0

lemma P_eq_sum_mul (w : (ι → Bool) → ℚ) (E : (ι → Bool) → Bool) :
    P w E = ∑ ω, w ω * qv E ω := by
  unfold P qv; refine sum_congr rfl fun ω _ => ?_; split_ifs <;> simp

/-- The configuration in which exactly the parts of `S` work. -/
def ind (S : Finset ι) : ι → Bool := fun i => decide (i ∈ S)

/-- The working parts of a configuration. -/
def supp (ω : ι → Bool) : Finset ι := univ.filter fun i => ω i = true

lemma ind_supp (ω : ι → Bool) : ind (supp ω) = ω := by funext i; simp [ind, supp]

/-- "All parts of `T` work". -/
def allWork (T : Finset ι) (ω : ι → Bool) : Bool := decide (∀ i ∈ T, ω i = true)

/-- The inclusion–exclusion (Möbius) coefficient of `Q` at `T`. -/
def coeff (Q : (ι → Bool) → Bool) (T : Finset ι) : ℚ :=
  ∑ S ∈ T.powerset, (-1 : ℚ) ^ (T \ S).card * qv Q (ind S)

omit [Fintype ι] in
/-- Möbius inversion on the subset lattice. -/
theorem mobius (U : Finset ι) : ∀ f : Finset ι → ℚ,
    ∑ T ∈ U.powerset, ∑ S ∈ T.powerset, (-1 : ℚ) ^ (T \ S).card * f S = f U := by
  induction U using Finset.induction_on with
  | empty => intro f; simp
  | insert a U ha ih =>
    intro f
    rw [sum_powerset_insert ha]
    have key : ∀ T ∈ U.powerset,
        ∑ S ∈ (insert a T).powerset, (-1 : ℚ) ^ (insert a T \ S).card * f S
          = -(∑ S ∈ T.powerset, (-1 : ℚ) ^ (T \ S).card * f S)
            + ∑ S ∈ T.powerset, (-1 : ℚ) ^ (T \ S).card * f (insert a S) := by
      intro T hT
      have haT : a ∉ T := fun h => ha (mem_powerset.1 hT h)
      rw [sum_powerset_insert haT, ← sum_neg_distrib]
      congr 1
      · refine sum_congr rfl fun S hS => ?_
        have hS' : S ⊆ T := mem_powerset.1 hS
        have haS : a ∉ S := fun h => haT (hS' h)
        rw [insert_sdiff_of_notMem _ haS, card_insert_of_notMem (by simp [haT]), pow_succ]
        ring
      · refine sum_congr rfl fun S _ => ?_
        rw [insert_sdiff_insert, sdiff_insert_of_notMem haT]
    rw [sum_congr rfl key, sum_add_distrib, sum_neg_distrib, ih f, ih (fun S => f (insert a S))]
    ring

lemma qv_allWork (T : Finset ι) (ω : ι → Bool) :
    qv (allWork T) ω = if T ⊆ supp ω then 1 else 0 := by
  unfold qv allWork
  congr 1
  simp [subset_iff, supp]

/-- **Target 1 (pointwise expansion).** -/
theorem expansion (Q : (ι → Bool) → Bool) (ω : ι → Bool) :
    qv Q ω = ∑ T : Finset ι, coeff Q T * qv (allWork T) ω := by
  simp_rw [qv_allWork, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  have : (univ.filter fun T : Finset ι => T ⊆ supp ω) = (supp ω).powerset := by ext; simp
  rw [this]
  unfold coeff
  rw [mobius (supp ω) (fun S => qv Q (ind S)), ind_supp]

/-- **Target 1 (probability expansion)**, for every signed weight. -/
theorem P_expansion (w : (ι → Bool) → ℚ) (Q : (ι → Bool) → Bool) :
    P w Q = ∑ T : Finset ι, coeff Q T * P w (allWork T) := by
  simp_rw [P_eq_sum_mul, expansion Q, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => sum_congr rfl fun ω _ => ?_
  ring

/-! ## Records -/

/-- Restriction of a configuration to `R`. -/
def res (R : Finset ι) (ω : ι → Bool) : R → Bool := fun i => ω i

/-- The record (marginal) of `w` on `R`: for each `v : R → Bool`, the weight of the
configurations whose restriction to `R` is `v`. -/
def record (w : (ι → Bool) → ℚ) (R : Finset ι) (v : R → Bool) : ℚ :=
  ∑ ω, if res R ω = v then w ω else 0

/-- Extend `v : R → Bool` by `false` off `R`. -/
def ext (R : Finset ι) (v : R → Bool) : ι → Bool := fun i => if h : i ∈ R then v ⟨i, h⟩ else false

/-- `g` depends only on the coordinates in `R`. -/
def DependsOn (R : Finset ι) (g : (ι → Bool) → ℚ) : Prop :=
  ∀ ω ω', (∀ i ∈ R, ω i = ω' i) → g ω = g ω'

/-- The expectation of a function of the `R`-coordinates is read off the record on `R`. -/
lemma sum_of_dependsOn (w : (ι → Bool) → ℚ) (R : Finset ι) (g : (ι → Bool) → ℚ)
    (hg : DependsOn R g) :
    ∑ ω, w ω * g ω = ∑ v : R → Bool, g (ext R v) * record w R v := by
  rw [← Finset.sum_fiberwise univ (res R) (fun ω => w ω * g ω)]
  refine sum_congr rfl fun v _ => ?_
  unfold record
  rw [← sum_filter, mul_sum]
  refine sum_congr rfl fun ω hω => ?_
  have hv : res R ω = v := (mem_filter.1 hω).2
  rw [hg ω (ext R v) (fun i hi => by simp [ext, hi, ← hv, res])]
  ring

lemma allWork_dependsOn {T R : Finset ι} (h : T ⊆ R) : DependsOn R (qv (allWork T)) := by
  intro ω ω' hω
  unfold qv allWork
  have : (∀ i ∈ T, ω i = true) ↔ (∀ i ∈ T, ω' i = true) :=
    forall₂_congr fun i hi => by rw [hω i (h hi)]
  simp only [this]

variable {κ : Type*}

/-- Two laws have the same records on every `R j`. -/
def SameRecords (R : κ → Finset ι) (μ ν : (ι → Bool) → ℚ) : Prop :=
  ∀ j, record μ (R j) = record ν (R j)

/-- The records on the `R j` determine `P(Q)` over **nonnegative** laws vanishing off the
admissible configurations `G`.  With `G = Set.univ` (every configuration admissible, no
vanishing condition) this is determination over all nonnegative laws. -/
def RecordsDetermineOn (G : Set (ι → Bool)) (R : κ → Finset ι)
    (Q : (ι → Bool) → Bool) : Prop :=
  ∀ μ ν : (ι → Bool) → ℚ, (∀ ω, 0 ≤ μ ω) → (∀ ω, 0 ≤ ν ω) →
    (∀ ω, ω ∉ G → μ ω = 0) → (∀ ω, ω ∉ G → ν ω = 0) → SameRecords R μ ν →
    P μ Q = P ν Q

/-- (⇐), signed form: if every `T` with nonzero coefficient lies inside some record (the
coefficient condition), the records on the `R j` determine `P(Q)` over all signed weights. -/
theorem P_eq_of_sameRecords_of_covered (R : κ → Finset ι) (Q : (ι → Bool) → Bool)
    (h : ∀ T, coeff Q T ≠ 0 → ∃ j, T ⊆ R j) (μ ν : (ι → Bool) → ℚ) (hr : SameRecords R μ ν) :
    P μ Q = P ν Q := by
  rw [P_expansion, P_expansion]
  refine sum_congr rfl fun T _ => ?_
  by_cases hc : coeff Q T = 0
  · simp [hc]
  · obtain ⟨j, hj⟩ := h T hc
    congr 1
    rw [P_eq_sum_mul, P_eq_sum_mul, sum_of_dependsOn μ (R j) _ (allWork_dependsOn hj),
      sum_of_dependsOn ν (R j) _ (allWork_dependsOn hj), hr j]

/-- The parity measure on the subcube of `T` (all coordinates off `T` false). -/
def parity (T : Finset ι) (ω : ι → Bool) : ℚ :=
  ∑ S ∈ T.powerset, (-1 : ℚ) ^ (T \ S).card * if ω = ind S then 1 else 0

lemma sum_parity_mul (T : Finset ι) (g : (ι → Bool) → ℚ) :
    ∑ ω, parity T ω * g ω = ∑ S ∈ T.powerset, (-1 : ℚ) ^ (T \ S).card * g (ind S) := by
  unfold parity
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  simp_rw [mul_assoc, ← mul_sum]
  congr 1
  simp [ite_mul]

lemma P_parity (T : Finset ι) (Q : (ι → Bool) → Bool) : P (parity T) Q = coeff Q T := by
  rw [P_eq_sum_mul, sum_parity_mul]; rfl

omit [Fintype ι] in
lemma res_ind_insert {R S : Finset ι} {i : ι} (hiR : i ∉ R) :
    res R (ind (insert i S)) = res R (ind S) := by
  funext k
  have hk : (k : ι) ≠ i := fun h => hiR (h ▸ k.2)
  simp [res, ind, hk]

lemma record_parity_insert {T R : Finset ι} {i : ι} (hiT : i ∉ T) (hiR : i ∉ R)
    (v : R → Bool) : record (parity (insert i T)) R v = 0 := by
  have h1 : record (parity (insert i T)) R v =
      ∑ ω, parity (insert i T) ω * (if res R ω = v then 1 else 0) := by
    unfold record; refine sum_congr rfl fun ω _ => ?_; split_ifs <;> simp
  rw [h1, sum_parity_mul, sum_powerset_insert hiT, ← sum_add_distrib]
  refine sum_eq_zero fun S hS => ?_
  have hS' : S ⊆ T := mem_powerset.1 hS
  have hiS : i ∉ S := fun h => hiT (hS' h)
  rw [res_ind_insert hiR, insert_sdiff_of_notMem _ hiS, insert_sdiff_insert,
    sdiff_insert_of_notMem hiT, card_insert_of_notMem (by simp [hiT]), pow_succ]
  ring

lemma record_parity_eq_zero {T R : Finset ι} (h : ¬ T ⊆ R) : record (parity T) R = 0 := by
  obtain ⟨i, hiT, hiR⟩ := not_subset.1 h
  funext v
  have := record_parity_insert (T := T.erase i) (notMem_erase i T) hiR v
  rwa [insert_erase hiT] at this

lemma record_sub (μ ν : (ι → Bool) → ℚ) (R : Finset ι) (v : R → Bool) :
    record (fun ω => μ ω - ν ω) R v = record μ R v - record ν R v := by
  unfold record; rw [← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_; split_ifs <;> simp

lemma P_sub (μ ν : (ι → Bool) → ℚ) (Q : (ι → Bool) → Bool) :
    P (fun ω => μ ω - ν ω) Q = P μ Q - P ν Q := by
  unfold P; rw [← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_; split_ifs <;> simp

/-- **Target 2: general record-determination theorem.** The records on the `R j` determine
`P(Q)` over all nonnegative laws iff the coefficient condition holds: every `T` with nonzero
coefficient lies inside some record. (⇒): nonnegative laws already detect every uncovered
nonzero coefficient. -/
theorem recordsDetermine_iff (R : κ → Finset ι) (Q : (ι → Bool) → Bool) :
    RecordsDetermineOn Set.univ R Q ↔ ∀ T, coeff Q T ≠ 0 → ∃ j, T ⊆ R j := by
  refine ⟨fun h => ?_, fun h μ ν _ _ _ _ hr => P_eq_of_sameRecords_of_covered R Q h μ ν hr⟩
  intro T hc
  by_contra hn
  simp only [not_exists] at hn
  set μ : (ι → Bool) → ℚ := fun ω => max (parity T ω) 0
  set ν : (ι → Bool) → ℚ := fun ω => max (-parity T ω) 0
  have hd : parity T = fun ω => μ ω - ν ω := by
    funext ω
    simp only [μ, ν]
    rcases le_total 0 (parity T ω) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
  have hsame : SameRecords R μ ν := by
    intro j
    funext v
    have h0 := congrFun (record_parity_eq_zero (hn j)) v
    rw [hd, record_sub] at h0
    simpa [sub_eq_zero] using h0
  have heq := h μ ν (fun _ => le_max_right _ _) (fun _ => le_max_right _ _)
    (fun _ hω => absurd (Set.mem_univ _) hω) (fun _ hω => absurd (Set.mem_univ _) hω) hsame
  apply hc
  rw [← P_parity, hd, P_sub, heq, sub_self]

/-- The signed version has the same criterion: the records determine `P(Q)` over nonnegative
laws iff they determine it over all signed weights. -/
theorem recordsDetermine_iff_signed (R : κ → Finset ι) (Q : (ι → Bool) → Bool) :
    RecordsDetermineOn Set.univ R Q ↔
      ∀ μ ν : (ι → Bool) → ℚ, SameRecords R μ ν → P μ Q = P ν Q :=
  ⟨fun h => P_eq_of_sameRecords_of_covered R Q ((recordsDetermine_iff R Q).1 h),
    fun h μ ν _ _ _ _ hr => h μ ν hr⟩

/-! ## Uniqueness of the coefficients -/

omit [Fintype ι] in
/-- The dual Möbius identity. -/
theorem mobius_dual (T : Finset ι) : ∀ c : Finset ι → ℚ,
    ∑ S ∈ T.powerset, (-1 : ℚ) ^ (T \ S).card * ∑ T' ∈ S.powerset, c T' = c T := by
  induction T using Finset.induction_on with
  | empty => intro c; simp
  | insert a T ha ih =>
    intro c
    rw [sum_powerset_insert ha]
    have h1 : ∀ S ∈ T.powerset, (-1 : ℚ) ^ (insert a T \ S).card * ∑ T' ∈ S.powerset, c T'
        = -((-1 : ℚ) ^ (T \ S).card * ∑ T' ∈ S.powerset, c T') := by
      intro S hS
      have haS : a ∉ S := fun h => ha (mem_powerset.1 hS h)
      rw [insert_sdiff_of_notMem _ haS, card_insert_of_notMem (by simp [ha]), pow_succ]
      ring
    have h2 : ∀ S ∈ T.powerset,
        (-1 : ℚ) ^ (insert a T \ insert a S).card * ∑ T' ∈ (insert a S).powerset, c T'
        = (-1 : ℚ) ^ (T \ S).card * ∑ T' ∈ S.powerset, c T'
          + (-1 : ℚ) ^ (T \ S).card * ∑ T' ∈ S.powerset, c (insert a T') := by
      intro S hS
      have haS : a ∉ S := fun h => ha (mem_powerset.1 hS h)
      rw [insert_sdiff_insert, sdiff_insert_of_notMem ha, sum_powerset_insert haS]
      ring
    rw [sum_congr rfl h1, sum_congr rfl h2, sum_add_distrib, sum_neg_distrib,
      ih (fun T' => c (insert a T'))]
    ring

/-- **Uniqueness**: any representation of `Q` in the basis `[T ⊆ working parts]` has
the inclusion–exclusion coefficients. -/
theorem coeff_unique (Q : (ι → Bool) → Bool) (c : Finset ι → ℚ)
    (h : ∀ ω, qv Q ω = ∑ T : Finset ι, c T * qv (allWork T) ω) (T : Finset ι) :
    coeff Q T = c T := by
  unfold coeff
  have : ∀ S : Finset ι, qv Q (ind S) = ∑ T' ∈ S.powerset, c T' := by
    intro S
    rw [h]
    simp_rw [qv_allWork, mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    have hs : supp (ind S) = S := by ext; simp [supp, ind]
    have : (univ.filter fun T : Finset ι => T ⊆ supp (ind S)) = S.powerset := by
      ext; simp [hs]
    rw [this]
  simp_rw [this]
  exact mobius_dual T c

/-- Uniqueness for a representation listed over a finite family `L` of subsets. -/
theorem coeff_of_repr (Q : (ι → Bool) → Bool) (L : Finset (Finset ι)) (a : Finset ι → ℚ)
    (h : ∀ ω, qv Q ω = ∑ T ∈ L, a T * qv (allWork T) ω) (T : Finset ι) :
    coeff Q T = if T ∈ L then a T else 0 := by
  refine coeff_unique Q (fun T => if T ∈ L then a T else 0) (fun ω => ?_) T
  show qv Q ω = ∑ T, (if T ∈ L then a T else 0) * qv (allWork T) ω
  have hz : ∀ T ∈ (univ : Finset (Finset ι)), T ∉ L →
      (if T ∈ L then a T else 0) * qv (allWork T) ω = 0 := fun T _ hT => by simp [hT]
  rw [h ω, ← Finset.sum_subset (subset_univ L) hz]
  exact sum_congr rfl fun T hT => by simp [hT]

/-- Covering read off a listed representation. -/
theorem covered_of_repr (Q : (ι → Bool) → Bool) (L : Finset (Finset ι)) (a : Finset ι → ℚ)
    (h : ∀ ω, qv Q ω = ∑ T ∈ L, a T * qv (allWork T) ω) {κ : Type*} (R : κ → Finset ι)
    (hL : ∀ T ∈ L, ∃ j, T ⊆ R j) : ∀ T, coeff Q T ≠ 0 → ∃ j, T ⊆ R j := by
  intro T hc
  rw [coeff_of_repr Q L a h T] at hc
  by_cases hT : T ∈ L
  · exact hL T hT
  · simp [hT] at hc

/-! ## Target 3: admissible configurations -/

/-- **Target 3 (sufficiency)**: a decomposition of `1_Q` on `G` into functions each depending
only on one record's coordinates makes the records determine `P(Q)` on `G` (signed laws
vanishing off `G` too; nonnegativity is not used). -/
theorem recordsDetermineOn_of_decomp {κ : Type*} [Fintype κ] (G : Set (ι → Bool))
    (R : κ → Finset ι) (Q : (ι → Bool) → Bool) (f : κ → (ι → Bool) → ℚ)
    (hf : ∀ j, DependsOn (R j) (f j)) (hQ : ∀ ω ∈ G, qv Q ω = ∑ j, f j ω) :
    RecordsDetermineOn G R Q := by
  intro μ ν _ _ hμG hνG hr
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
  rw [key μ hμG, key ν hνG]
  exact sum_congr rfl fun j _ => by rw [hr j]

/-! ## Target 4: parallel groups -/

/-- "Some part of `S` works". -/
def anyWork (S : Finset ι) (ω : ι → Bool) : Bool := decide (∃ i ∈ S, ω i = true)

/-- Flip every part. -/
def flip (ω : ι → Bool) : ι → Bool := fun i => !ω i

omit [Fintype ι] [DecidableEq ι] in
lemma flip_flip (ω : ι → Bool) : flip (flip ω) = ω := by funext i; simp [flip]

lemma P_flip (w : (ι → Bool) → ℚ) (E : (ι → Bool) → Bool) :
    P (fun ω => w (flip ω)) E = P w (fun ω => E (flip ω)) := by
  unfold P
  exact Fintype.sum_equiv (Function.Involutive.toPerm flip flip_flip) _ _
    (fun ω => by
      show _ = if E (flip (flip ω)) = true then w (flip ω) else 0
      rw [flip_flip])

lemma P_not (w : (ι → Bool) → ℚ) (E : (ι → Bool) → Bool) :
    P w (fun ω => !E ω) = P w (fun _ => true) - P w E := by
  unfold P; rw [← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rcases Bool.eq_false_or_eq_true (E ω) with h | h <;> simp [h]

lemma allWork_flip (T : Finset ι) (ω : ι → Bool) : allWork T (flip ω) = !anyWork T ω := by
  rw [Bool.eq_iff_iff]; simp [allWork, anyWork, flip]

/-- A law is recovered from its total mass and the parallel-group probabilities. -/
theorem point_eq (w : (ι → Bool) → ℚ) (ω₀ : ι → Bool) :
    w ω₀ = ∑ T : Finset ι, coeff (fun ω => decide (ω = flip ω₀)) T *
      (P w (fun _ => true) - P w (anyWork T)) := by
  have h0 : w ω₀ = P w (fun ω => decide (ω = ω₀)) := by
    unfold P; simp
  have h1 : (fun ω => decide (ω = ω₀)) = fun ω => decide (flip ω = flip ω₀) := by
    funext ω
    congr 1
    exact propext ⟨fun h => h ▸ rfl, fun h => by rw [← flip_flip ω, h, flip_flip]⟩
  rw [h0, h1, ← P_flip w (fun ω => decide (ω = flip ω₀)), P_expansion]
  refine sum_congr rfl fun T _ => ?_
  rw [P_flip, show (fun ω => allWork T (flip ω)) = fun ω => !anyWork T ω from
    funext (allWork_flip T), P_not]

/-- **Target 4 (corrected)**: two laws with the same total mass and the same
`P(some part of S works)` for every `S` are equal. -/
theorem law_eq_of_parallel (w w' : (ι → Bool) → ℚ)
    (htot : P w (fun _ => true) = P w' (fun _ => true))
    (h : ∀ S, P w (anyWork S) = P w' (anyWork S)) : w = w' := by
  funext ω₀
  rw [point_eq w ω₀, point_eq w' ω₀, htot]
  simp_rw [h]

/-- **Target 4 as stated is false**: the parallel-group probabilities never see the
all-fail configuration, so they do not fix the total mass. -/
theorem parallel_not_enough :
    ∃ w w' : (ι → Bool) → ℚ, (∀ ω, 0 ≤ w ω) ∧ (∀ ω, 0 ≤ w' ω) ∧
      (∀ S, P w (anyWork S) = P w' (anyWork S)) ∧ w ≠ w' := by
  refine ⟨fun _ => 0, fun ω => if ω = fun _ => false then 1 else 0, fun _ => le_rfl,
    fun ω => by dsimp only; split_ifs <;> norm_num, fun S => ?_, fun h => ?_⟩
  · unfold P
    refine sum_congr rfl fun ω _ => ?_
    by_cases hω : ω = fun _ => false
    · subst hω; simp [anyWork]
    · simp [hω]
  · have := congrFun h (fun _ => false)
    simp at this

end General

section Four

/-- `Q0 = AB ∨ CD` on parts `A,B,C,D = 0,1,2,3`. -/
def Q0 (ω : Fin 4 → Bool) : Bool := ω 0 && ω 1 || ω 2 && ω 3

/-- `Q1 = AB ∨ CD ∨ BC`. -/
def Q1 (ω : Fin 4 → Bool) : Bool := ω 0 && ω 1 || ω 2 && ω 3 || ω 1 && ω 2

/-- Records `{A,B,C}` and `{B,C,D}`. -/
def R2 : Fin 2 → Finset (Fin 4) := ![{0, 1, 2}, {1, 2, 3}]

/-- All four 3-subsets. -/
def R4 : Fin 4 → Finset (Fin 4) := fun j => univ.erase j

lemma qv_eq {ι : Type*} (Q : (ι → Bool) → Bool) (ω : ι → Bool) :
    qv Q ω = ((Q ω).toNat : ℚ) := by
  unfold qv; cases Q ω <;> simp

lemma allWork_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) (ω : ι → Bool) :
    allWork {i, j} ω = (ω i && ω j) := by
  rw [Bool.eq_iff_iff]; simp [allWork]

lemma allWork_triple {ι : Type*} [Fintype ι] [DecidableEq ι] (i j k : ι) (ω : ι → Bool) :
    allWork {i, j, k} ω = (ω i && ω j && ω k) := by
  rw [Bool.eq_iff_iff]; simp [allWork, and_assoc]

lemma allWork_univ4 (ω : Fin 4 → Bool) : allWork univ ω = (ω 0 && ω 1 && ω 2 && ω 3) := by
  rw [Bool.eq_iff_iff]
  simp only [allWork, decide_eq_true_eq, mem_univ, true_implies, Bool.and_eq_true]
  constructor
  · intro h; exact ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ i
    fin_cases i <;> assumption

/-- `Q0 = AB + CD − ABCD`. -/
theorem Q0_repr (ω : Fin 4 → Bool) :
    qv Q0 ω = ∑ T ∈ ({{0, 1}, {2, 3}, univ} : Finset (Finset (Fin 4))),
      (if T = univ then -1 else 1) * qv (allWork T) ω := by
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
  have e1 : (if ({0, 1} : Finset (Fin 4)) = univ then (-1 : ℚ) else 1) = 1 :=
    ite_eq_right (by decide)
  have e2 : (if ({2, 3} : Finset (Fin 4)) = univ then (-1 : ℚ) else 1) = 1 :=
    ite_eq_right (by decide)
  rw [e1, e2, ite_eq_left rfl]
  simp only [qv_eq, allWork_pair, allWork_univ4, Q0]
  cases ω 0 <;> cases ω 1 <;> cases ω 2 <;> cases ω 3 <;> norm_num

/-- `Q1 = AB + CD + BC − ABC − BCD`. -/
theorem Q1_repr (ω : Fin 4 → Bool) :
    qv Q1 ω = ∑ T ∈ ({{0, 1}, {2, 3}, {1, 2}, {0, 1, 2}, {1, 2, 3}} : Finset (Finset (Fin 4))),
      (if T = {0, 1, 2} ∨ T = {1, 2, 3} then -1 else 1) * qv (allWork T) ω := by
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  have e1 : (if ({0, 1} : Finset (Fin 4)) = {0, 1, 2} ∨ ({0, 1} : Finset (Fin 4)) = {1, 2, 3}
    then (-1 : ℚ) else 1) = 1 := ite_eq_right (by decide)
  have e2 : (if ({2, 3} : Finset (Fin 4)) = {0, 1, 2} ∨ ({2, 3} : Finset (Fin 4)) = {1, 2, 3}
    then (-1 : ℚ) else 1) = 1 := ite_eq_right (by decide)
  have e3 : (if ({1, 2} : Finset (Fin 4)) = {0, 1, 2} ∨ ({1, 2} : Finset (Fin 4)) = {1, 2, 3}
    then (-1 : ℚ) else 1) = 1 := ite_eq_right (by decide)
  have e4 : (if ({0, 1, 2} : Finset (Fin 4)) = {0, 1, 2} ∨
    ({0, 1, 2} : Finset (Fin 4)) = {1, 2, 3} then (-1 : ℚ) else 1) = -1 := ite_eq_left (Or.inl rfl)
  have e5 : (if ({1, 2, 3} : Finset (Fin 4)) = {0, 1, 2} ∨
    ({1, 2, 3} : Finset (Fin 4)) = {1, 2, 3} then (-1 : ℚ) else 1) = -1 := ite_eq_left (Or.inr rfl)
  rw [e1, e2, e3, e4, e5]
  simp only [qv_eq, allWork_pair, allWork_triple, Q1]
  cases ω 0 <;> cases ω 1 <;> cases ω 2 <;> cases ω 3 <;> norm_num

theorem coeff_Q0_univ : coeff Q0 univ = -1 := by
  rw [coeff_of_repr Q0 _ _ Q0_repr]; simp

theorem Q0_not_determined_R2 : ¬ RecordsDetermineOn Set.univ R2 Q0 := by
  rw [recordsDetermine_iff]
  intro h
  obtain ⟨j, hj⟩ := h univ (by rw [coeff_Q0_univ]; norm_num)
  revert hj; revert j; decide

theorem Q0_not_determined_R4 : ¬ RecordsDetermineOn Set.univ R4 Q0 := by
  rw [recordsDetermine_iff]
  intro h
  obtain ⟨j, hj⟩ := h univ (by rw [coeff_Q0_univ]; norm_num)
  revert hj; revert j; decide

theorem Q1_determined_R2 : RecordsDetermineOn Set.univ R2 Q1 :=
  (recordsDetermine_iff R2 Q1).2 (covered_of_repr Q1 _ _ Q1_repr R2 (by decide))

theorem Q1_determined_R4 : RecordsDetermineOn Set.univ R4 Q1 :=
  (recordsDetermine_iff R4 Q1).2 (covered_of_repr Q1 _ _ Q1_repr R4 (by decide))

/-- Admissible configurations: not all four parts work. -/
def G4 : Set (Fin 4 → Bool) := {ω | ¬ ∀ i, ω i = true}

/-- **Target 3 instance**: once "all four work" is excluded, `Q0` is determined by the records
`{A,B,C}`, `{B,C,D}`, via `1_{Q0} = [AB] + [CD]` on `G4`. -/
theorem Q0_determinedOn_G4 : RecordsDetermineOn G4 R2 Q0 := by
  refine recordsDetermineOn_of_decomp G4 R2 Q0 ![qv (allWork {0, 1}), qv (allWork {2, 3})] ?_ ?_
  · intro j
    fin_cases j
    · exact allWork_dependsOn (by decide)
    · exact allWork_dependsOn (by decide)
  · intro ω hω
    have hG : (ω 0 && ω 1 && ω 2 && ω 3) = false := by
      have h' : ¬ ∀ i, ω i = true := hω
      rw [← allWork_univ4]
      unfold allWork
      simpa using h'
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, qv_eq, allWork_pair,
      Q0]
    revert hG
    cases ω 0 <;> cases ω 1 <;> cases ω 2 <;> cases ω 3 <;> norm_num

end Four

end B069.Records

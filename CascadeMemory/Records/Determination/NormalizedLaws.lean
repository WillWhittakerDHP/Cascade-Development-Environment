import CascadeMemory.Records.Determination.InclusionExclusion

/-!
# Determination over probability laws

A nonzero signed weight of total mass `0` is a positive multiple of a difference of two probability laws
(`exists_laws_of_sum_eq_zero`).  Hence, given at least one record, asking for agreement on probability laws only is
no weaker than asking for it on all nonnegative weights (`recordsDetermineOn_iff_normalized`).

The reliabilities of the parallel groups fix a probability law, and none of them can be left out
(`exists_laws_differ_at_group`, `groups_determine_iff`).

When the records partition the parts, the product of the records gives the right reliability for every probability
law exactly when no set of parts with nonzero coefficient crosses records (`product_reliability_iff`).
-/

set_option autoImplicit false

namespace Cascade.Records.Determination

open Finset
open Reliability (P)

theorem exists_laws_of_sum_eq_zero {α : Type*} [Fintype α] (d : α → ℚ) (h0 : ∑ a, d a = 0)
    (hd : d ≠ 0) : ∃ μ ∈ stdSimplex ℚ α, ∃ ν ∈ stdSimplex ℚ α, ∃ c > 0,
      (∀ a, d a = c * (μ a - ν a)) ∧ ∀ a, d a = 0 → μ a = 0 ∧ ν a = 0 := by
  have hsub : ∀ a, d a = max (d a) 0 - max (-d a) 0 := fun a => by
    rcases le_total 0 (d a) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have heq : ∑ a, max (-d a) 0 = ∑ a, max (d a) 0 := by
    have : ∑ a, (max (d a) 0 - max (-d a) 0) = 0 := by
      simp only [← hsub, h0]
    rw [sum_sub_distrib] at this; linarith
  have hc : 0 < ∑ a, max (d a) 0 := by
    refine lt_of_le_of_ne (sum_nonneg fun _ _ => le_max_right _ _) fun h => hd (funext fun a => ?_)
    have h1 := (sum_eq_zero_iff_of_nonneg fun a _ => le_max_right (d a) 0).1 h.symm a (mem_univ a)
    have h2 := (sum_eq_zero_iff_of_nonneg fun a _ => le_max_right (-d a) 0).1 (heq.trans h.symm) a
      (mem_univ a)
    rw [hsub a, h1, h2]; simp
  set c := ∑ a, max (d a) 0 with hcdef
  refine ⟨fun a => max (d a) 0 / c, ⟨fun a => div_nonneg (le_max_right _ _) hc.le, ?_⟩,
    fun a => max (-d a) 0 / c, ⟨fun a => div_nonneg (le_max_right _ _) hc.le, ?_⟩, c, hc,
    fun a => ?_, fun a ha => by simp [ha]⟩
  · rw [← sum_div, ← hcdef, div_self hc.ne']
  · rw [← sum_div, heq, div_self hc.ne']
  · conv_lhs => rw [hsub a]
    field_simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*}

lemma sum_record (w : (ι → Bool) → ℚ) (R : Finset ι) : ∑ v, record w R v = ∑ ω, w ω := by
  simpa using (sum_of_dependsOn w R (fun _ => 1) fun _ _ _ => rfl).symm

lemma P_smul_sub (c : ℚ) (μ ν : (ι → Bool) → ℚ) (Q : (ι → Bool) → Bool) :
    P (fun ω => c * (μ ω - ν ω)) Q = c * (P μ Q - P ν Q) := by
  rw [← P_sub, P, P, mul_sum]
  exact sum_congr rfl fun ω _ => by split_ifs <;> simp

lemma record_smul_sub (c : ℚ) (μ ν : (ι → Bool) → ℚ) (R : Finset ι) (v : R → Bool) :
    record (fun ω => c * (μ ω - ν ω)) R v = c * (record μ R v - record ν R v) := by
  rw [← record_sub]; exact congrFun (map_smul (recordLaw (res R)) c fun ω => μ ω - ν ω) v

theorem recordsDetermineOn_iff_normalized [Nonempty κ] (G : Set (ι → Bool)) (R : κ → Finset ι)
    (Q : (ι → Bool) → Bool) :
    RecordsDetermineOn G R Q ↔ ∀ μ ∈ stdSimplex ℚ (ι → Bool), ∀ ν ∈ stdSimplex ℚ (ι → Bool),
      (∀ ω, ω ∉ G → μ ω = 0) → (∀ ω, ω ∉ G → ν ω = 0) → SameRecords R μ ν → P μ Q = P ν Q := by
  refine ⟨fun h μ hμ ν hν => h μ ν hμ.1 hν.1, fun h μ ν _ _ hμG hνG hr => ?_⟩
  obtain ⟨j⟩ := ‹Nonempty κ›
  by_cases hd : (fun ω => μ ω - ν ω) = 0
  · rw [← sub_eq_zero, ← P_sub, hd]; simp [P]
  obtain ⟨μ', hμ', ν', hν', c, hc, he, hz⟩ := exists_laws_of_sum_eq_zero _
    (by rw [sum_sub_distrib, ← sum_record μ (R j), ← sum_record ν (R j), hr j, sub_self]) hd
  have he' := funext he
  have h1 := h μ' hμ' ν' hν' (fun ω hω => (hz ω (by simp [hμG ω hω, hνG ω hω])).1)
    (fun ω hω => (hz ω (by simp [hμG ω hω, hνG ω hω])).2) fun i => funext fun v => by
      have := record_sub μ ν (R i) v
      rw [he', record_smul_sub, hr i, sub_self, mul_eq_zero] at this
      linarith [this.resolve_left hc.ne']
  rw [← sub_eq_zero, ← P_sub, he', P_smul_sub, h1, sub_self, mul_zero]

/-! ## Parallel groups -/

lemma coeff_allWork (S T : Finset ι) : coeff (allWork S) T = if T = S then 1 else 0 :=
  coeff_unique _ (fun T => if T = S then 1 else 0) (fun ω => by simp) T

theorem exists_laws_differ_at_group {S₀ : Finset ι} (h₀ : S₀.Nonempty) :
    ∃ μ ∈ stdSimplex ℚ (ι → Bool), ∃ ν ∈ stdSimplex ℚ (ι → Bool),
      P μ (anyWork S₀) ≠ P ν (anyWork S₀) ∧ ∀ S ≠ S₀, P μ (anyWork S) = P ν (anyWork S) := by
  set d : (ι → Bool) → ℚ := fun ω => parity S₀ (Determination.flip ω)
  have htot : P d (fun _ => true) = 0 := by
    have : (fun _ : ι → Bool => true) = allWork ∅ := by funext; simp [allWork]
    rw [show d = fun ω => parity S₀ (Determination.flip ω) from rfl, P_flip, P_parity, this,
      coeff_allWork, if_neg h₀.ne_empty]
  have hP : ∀ S, P d (anyWork S) = if S = S₀ then -1 else 0 := by
    intro S
    have h1 := P_not d (anyWork S)
    simp only [← allWork_flip] at h1
    rw [htot, ← P_flip, show (fun ω => d (Determination.flip ω)) = parity S₀ from
      funext fun ω => by simp only [d, flip_flip], P_parity, coeff_allWork] at h1
    simp only [eq_comm (a := S)]
    split_ifs at h1 ⊢ <;> linarith
  obtain ⟨μ, hμ, ν, hν, c, hc, he, -⟩ := exists_laws_of_sum_eq_zero d
    (by simpa [P] using htot) (fun h => by have := hP S₀; rw [h] at this; simp [P] at this)
  have hP' : ∀ S, c * (P μ (anyWork S) - P ν (anyWork S)) = if S = S₀ then -1 else 0 := fun S => by
    rw [← P_smul_sub, ← funext he, hP]
  refine ⟨μ, hμ, ν, hν, fun h => ?_, fun S hS => ?_⟩
  · have := hP' S₀; rw [h] at this; simp at this
  · have := hP' S
    rw [if_neg hS, mul_eq_zero] at this
    linarith [this.resolve_left hc.ne']

theorem groups_determine_iff (𝓢 : Set (Finset ι)) :
    (∀ μ ∈ stdSimplex ℚ (ι → Bool), ∀ ν ∈ stdSimplex ℚ (ι → Bool),
      (∀ S ∈ 𝓢, P μ (anyWork S) = P ν (anyWork S)) → μ = ν) ↔ ∀ S : Finset ι, S.Nonempty → S ∈ 𝓢 := by
  refine ⟨fun h S hS => ?_, fun h μ hμ ν hν he => law_eq_of_parallel μ ν ?_ fun S => ?_⟩
  · by_contra hn
    obtain ⟨μ, hμ, ν, hν, hne, he⟩ := exists_laws_differ_at_group hS
    exact hne (by rw [h μ hμ ν hν fun S' hS' => he S' fun e => hn (e ▸ hS')])
  · simpa [P] using hμ.2.trans hν.2.symm
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [P, anyWork]
    · exact he S (h S hS)

/-! ## The product of the records -/

/-- The law under which the records on the `R j` are independent of one another. -/
def recordProduct [Fintype κ] (R : κ → Finset ι) (w : (ι → Bool) → ℚ) (ω : ι → Bool) : ℚ :=
  ∏ j, record w (R j) (res (R j) ω)

lemma sum_prod_res [Fintype κ] (R : κ → Finset ι) (hR : ∀ i, ∃! j, i ∈ R j)
    (g : ∀ j, (R j → Bool) → ℚ) : ∑ ω, ∏ j, g j (res (R j) ω) = ∏ j, ∑ v, g j v := by
  classical
  rw [prod_univ_sum, Fintype.piFinset_univ]
  choose b hb hu using hR
  refine Fintype.sum_equiv ⟨fun ω j => res (R j) ω, fun v i => v (b i) ⟨i, hb i⟩, fun ω => rfl,
    fun v => ?_⟩ _ _ fun ω => rfl
  funext j i
  have : ∀ k (h : (i : ι) ∈ R k), k = j → v k ⟨i, h⟩ = v j i := by rintro k h rfl; rfl
  exact this _ _ (hu i j i.2).symm

lemma recordProduct_mem [Fintype κ] (R : κ → Finset ι) (hR : ∀ i, ∃! j, i ∈ R j)
    {w : (ι → Bool) → ℚ} (hw : w ∈ stdSimplex ℚ (ι → Bool)) :
    recordProduct R w ∈ stdSimplex ℚ (ι → Bool) := by
  refine ⟨fun ω => prod_nonneg fun j _ => ?_, ?_⟩
  · rw [record_apply]
    exact sum_nonneg fun ω' _ => by split_ifs; exacts [hw.1 _, le_rfl]
  · unfold recordProduct
    rw [sum_prod_res R hR fun j => record w (R j)]
    exact prod_eq_one fun j _ => (sum_record w _).trans hw.2

lemma record_recordProduct [Fintype κ] (R : κ → Finset ι) (hR : ∀ i, ∃! j, i ∈ R j)
    {w : (ι → Bool) → ℚ} (hw : ∑ ω, w ω = 1) (j : κ) :
    record (recordProduct R w) (R j) = record w (R j) := by
  classical
  funext v
  let g : ∀ k, (R k → Bool) → ℚ := fun k u =>
    record w (R k) u * if h : j = k then (if u = h ▸ v then 1 else 0) else 1
  have h1 : record (recordProduct R w) (R j) v = ∑ ω, ∏ k, g k (res (R k) ω) := by
    rw [record_apply]
    refine sum_congr rfl fun ω _ => ?_
    simp only [g, prod_mul_distrib, recordProduct, prod_dite_eq, mem_univ, if_true]
    split_ifs <;> simp
  rw [h1, sum_prod_res R hR g, prod_eq_single j]
  · simp [g]
  · intro k _ hk
    simp only [g, dif_neg (Ne.symm hk), mul_one]
    exact (sum_record w _).trans hw
  · simp

theorem product_reliability_iff [Fintype κ] [Nonempty κ] (R : κ → Finset ι)
    (hR : ∀ i, ∃! j, i ∈ R j) (Q : (ι → Bool) → Bool) :
    (∀ w ∈ stdSimplex ℚ (ι → Bool), P (recordProduct R w) Q = P w Q) ↔
      ∀ T, coeff Q T ≠ 0 → ∃ j, T ⊆ R j := by
  refine ⟨fun h => ?_, fun h w hw => P_eq_of_sameRecords_of_covered R Q h _ _
    fun j => record_recordProduct R hR hw.2 j⟩
  rw [← recordsDetermine_iff, recordsDetermineOn_iff_normalized]
  intro μ hμ ν hν _ _ hr
  have : recordProduct R μ = recordProduct R ν := by
    funext ω; exact prod_congr rfl fun j _ => by rw [hr j]
  rw [← h μ hμ, ← h ν hν, this]

end Cascade.Records.Determination

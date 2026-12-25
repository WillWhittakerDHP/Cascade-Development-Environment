import CascadeMemory.RankedRuns.Field.SharedFaults
import Mathlib.Logic.Function.DependsOn

/-!
# Reports that can each be read in several ways, at a price

An explanation chooses a run and a reading of every report. Questions about the run see only the cheapest reading of
each report (`projCost_run`). When the readings concern two parts of the subject whose laws add, questions about one
part see the readings about the other through one price (`dropPrice`, `projCost_part`), which is not determined by the
prices of dropping the reports one at a time (`dropPrice_pair`).

When the law couples the parts, rejecting a report and re-addressing it can settle a question about the first part
differently (`coupled_law_separates`). For one report and a law that adds over the parts, `field_B_eq_iff` says when the
two give the same answers about the other part. A price that depends only on one part and also only on a disjoint one is
the same in every run (`eq_of_dependsOn_disjoint`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns.Field.Readings

open Readdress

section Model

variable {H HA HB J K KA KB : Type*} [Fintype J]

/-- Cost of a run with a reading of each report. Reading `k` of report `j` costs `price j k h`, which is `⊤` when
the reading's content fails in `h`. A report kept as declared costs `0` where its content holds, and a rejected one
costs the same in every run. -/
def readingsCost (law : H → ℕ∞) (price : J → K → H → ℕ∞) (x : H × (J → K)) : ℕ∞ :=
  law x.1 + ∑ j, price j (x.2 j) x.1

theorem projCost_run [Nonempty K] (law : H → ℕ∞) (price : J → K → H → ℕ∞) (h : H) :
    projCost (readingsCost law price) Prod.fst h = law h + ∑ j, ⨅ k, price j k h := by
  choose ρ hρ using fun j => ciInf_mem fun k => price j k h
  refine projCost_eq_of ⟨(h, ρ), rfl, by simp only [readingsCost, hρ]⟩ ?_
  rintro ⟨h, σ⟩ rfl
  exact add_le_add le_rfl (Finset.sum_le_sum fun j _ => iInf_le _ _)

/-- What the readings about part B add to a run of part A in which the cheapest reading of report `j` about A
costs `x j`: the cheapest run of B, each report being read the cheaper way. -/
noncomputable def dropPrice (lawB : HB → ℕ∞) (priceB : J → KB → HB → ℕ∞) (x : J → ℕ∞) : ℕ∞ :=
  ⨅ b, lawB b + ∑ j, min (x j) (⨅ k, priceB j k b)

theorem dropPrice_pair :
    let price : Bool → Unit → Bool → ℕ∞ := fun j _ b => if b = j then 1 else ⊤
    let one : Bool → Unit → Bool → ℕ∞ := fun _ _ _ => 1
    dropPrice 0 price (fun j => if j then 0 else ⊤) = 1 ∧ dropPrice 0 price (fun j => if j then ⊤ else 0) = 1 ∧
      dropPrice 0 price (fun _ => ⊤) = ⊤ ∧
      dropPrice 0 one (fun j => if j then 0 else ⊤) = 1 ∧ dropPrice 0 one (fun j => if j then ⊤ else 0) = 1 ∧
      dropPrice 0 one (fun _ => ⊤) = 2 := by
  simp [dropPrice, iInf_bool_eq, one_add_one_eq_two]

theorem projCost_part [Nonempty KB] (lawA : HA → ℕ∞) (lawB : HB → ℕ∞) (priceA : J → KA → HA → ℕ∞)
    (priceB : J → KB → HB → ℕ∞) (a : HA) :
    projCost (readingsCost (fun h : HA × HB => lawA h.1 + lawB h.2)
        fun j => Sum.elim (fun k h => priceA j k h.1) (fun k h => priceB j k h.2)) (Prod.fst ∘ Prod.fst) a =
      lawA a + dropPrice lawB priceB fun j => ⨅ k, priceA j k a := by
  rw [projCost_comp, funext (projCost_run _ _), dropPrice, ENat.add_iInf]
  simp only [iInf_sum, Sum.elim_inl, Sum.elim_inr, ← add_assoc]
  apply le_antisymm
  · exact le_iInf fun b => projCost_le_of (e := (a, b)) rfl
  · refine le_projCost ?_
    rintro ⟨a, b⟩ rfl
    exact iInf_le _ b

end Model

theorem eq_of_dependsOn_disjoint {I α : Type*} {X : I → Type*} {f : (∀ i, X i) → α} {A B : Set I}
    (hA : DependsOn f A) (hB : DependsOn f B) (h : Disjoint A B) (w w' : ∀ i, X i) : f w = f w' := by
  classical
  exact (hA fun i hi => (A.piecewise_eq_of_mem w w' hi).symm).trans
    (hB fun i hi => A.piecewise_eq_of_notMem w w' (Set.disjoint_right.1 h hi))

theorem coupled_law_separates :
    let law : Fin 3 × Bool → ℕ∞ := fun h => ![![0, 3], ![3, 3], ![10, 1]] h.1 (if h.2 then 1 else 0)
    let price (other : Fin 3 × Bool → ℕ∞) (_ : Unit) (k : Bool) (h : Fin 3 × Bool) : ℕ∞ :=
      if k then if h.1 = 1 then 0 else ⊤ else other h
    2 + minB law = 1 + minBr law (fun h => h.2 = true) ∧
      Settled (readingsCost law (price fun _ => 2)) (fun x => x.1.1) 0 ∧
      Settled (readingsCost law (price fun h => if h.2 = true then 1 else ⊤)) (fun x => x.1.1) 2 := by
  intro law price
  refine ⟨?_, ?_, ?_⟩
  · have h1 : minB law = 0 := nonpos_iff_eq_zero.1 ((iInf_le law (0, false)).trans (by simp [law]))
    have h2 : minBr law (fun h => h.2 = true) = 1 :=
      le_antisymm (iInf₂_le (f := fun h (_ : h.2 = true) => law h) (2, true) rfl)
        (le_iInf₂ (by decide))
    rw [h1, h2]; rfl
  all_goals
    unfold Settled; ext a; rw [mem_field_iff_exists]; simp only [Set.mem_singleton_iff]; revert a; decide

theorem tied_parts_equal_prices :
    let law : Bool × Bool → ℕ∞ := fun h => if h.1 = h.2 then 0 else ⊤
    let price : Bool → ℕ∞ := fun b => if b then 0 else 1
    (∀ h, law h < ⊤ → price h.1 = price h.2) ∧ ∃ h h', law h < ⊤ ∧ law h' < ⊤ ∧ price h.1 ≠ price h'.1 :=
  ⟨by simp +contextual, (true, true), (false, false), by simp⟩

section OtherPart

theorem best_add_ite_iff {E : Type*} (κ : E → ℕ∞) (P : E → Prop) [DecidablePred P] {y z : ℕ∞} (hyz : y ≤ z)
    (hy : y < ⊤) :
    Best (fun e => κ e + if P e then y else z) = Best κ ↔ y = z ∨ (∀ e ∈ Best κ, P e) ∨
      z < ⊤ ∧ ∀ e ∈ Best κ, ¬ P e ∧ ∀ e', P e' → κ e + z < κ e' + y := by
  have hle {e₀ e : E} (h₀ : e₀ ∈ Best κ) (h : κ e ≤ κ e₀) : e ∈ Best κ :=
    ⟨h.trans_lt h₀.1, fun e' => h.trans (h₀.2 e')⟩
  constructor
  · intro h
    by_contra! hn
    obtain ⟨hne, ⟨e, he, hPe⟩, h3⟩ := hn
    have hb : e ∈ Best fun e => κ e + if P e then y else z := h ▸ he
    have hz : z < ⊤ := (ENat.add_lt_top.1 (by simpa [Feasible, hPe] using hb.1)).2
    obtain ⟨e', hP', hle'⟩ : ∃ e', P e' ∧ κ e' + y ≤ κ e + z := by
      obtain ⟨e₁, h₁, h₃⟩ := h3 hz
      have h₁e := h₁.2 e
      by_cases hP₁ : P e₁
      · exact ⟨e₁, hP₁, add_le_add h₁e hyz⟩
      · obtain ⟨e', hP', h'⟩ := h₃ hP₁
        exact ⟨e', hP', h'.trans (add_le_add h₁e le_rfl)⟩
    have hb' : e' ∈ Best κ := by
      rw [← h]
      refine ⟨?_, fun x => ?_⟩
      · simpa [Feasible, hP'] using hle'.trans_lt (ENat.add_lt_top.2 ⟨he.1, hz⟩)
      · exact (by simpa [hP', hPe] using hle' : _ ≤ κ e + if P e then y else z).trans (hb.2 x)
    have h1 : κ e + z ≤ κ e' + y := by simpa [hP', hPe] using hb.2 e'
    exact hne (hyz.antisymm ((ENat.add_le_add_iff_left he.1.ne).1 (h1.trans (add_le_add (hb'.2 e) le_rfl))))
  · rintro (rfl | hP | ⟨hz, h3⟩)
    · ext e; simp [Best, Feasible, ENat.add_lt_top, hy, ENat.add_le_add_iff_right hy.ne]
    all_goals refine Set.Subset.antisymm (fun e he => ?_) fun e he => ⟨?_, fun e' => ?_⟩
    · obtain ⟨e₀, h₀⟩ := (best_nonempty_iff κ).2 ⟨e, (le_self_add.trans_lt he.1 : κ e < ⊤)⟩
      have h1 := he.2 e₀
      simp only [if_pos (hP e₀ h₀)] at h1
      exact hle h₀ ((ENat.add_le_add_iff_right hy.ne).1
        ((add_le_add le_rfl (by split_ifs <;> simp [hyz])).trans h1))
    · simpa [Feasible, hP e he] using ENat.add_lt_top.2 ⟨he.1, hy⟩
    · simp only [if_pos (hP e he)]
      exact add_le_add (he.2 e') (by split_ifs <;> simp [hyz])
    · obtain ⟨e₀, h₀⟩ := (best_nonempty_iff κ).2 ⟨e, (le_self_add.trans_lt he.1 : κ e < ⊤)⟩
      have h1 := he.2 e₀
      simp only [if_neg (h3 e₀ h₀).1] at h1
      by_cases hPe : P e
      · exact absurd ((h3 e₀ h₀).2 e hPe) (not_lt.2 (by simpa [hPe] using h1))
      · exact hle h₀ ((ENat.add_le_add_iff_right hz.ne).1 (by simpa [hPe] using h1))
    · simpa [Feasible, (h3 e he).1] using ENat.add_lt_top.2 ⟨he.1, hz⟩
    · simp only [if_neg (h3 e he).1]
      split_ifs with hP'
      · exact ((h3 e he).2 e' hP').le
      · exact add_le_add (he.2 e') le_rfl

variable {HA HB : Type*} (lawA : HA → ℕ∞) (lawB : HB → ℕ∞) (pA : HA → Prop) (pB : HB → Prop)
  [DecidablePred pA] [DecidablePred pB]

theorem projCost_B (e ra : ℕ∞) (b : HB) :
    projCost (readCost lawA lawB pA pB e ra) (fun x => x.2.1) b =
      lawB b + min (minBr lawA pA) (min (e + minB lawA) (if pB b then ra + minB lawA else ⊤)) := by
  apply le_antisymm
  · rw [← min_add_add_left, ← min_add_add_left]
    refine le_min ?_ (le_min ?_ ?_)
    · simp only [minBr, ENat.add_iInf]
      exact le_iInf₂ fun a ha => (projCost_le_of (e := (a, b, Reading.asA)) rfl).trans
        (by simp [readCost, ha, add_comm])
    · simp only [minB, ENat.add_iInf]
      exact le_iInf fun a => (projCost_le_of (e := (a, b, Reading.reject)) rfl).trans
        (by simp only [readCost]; exact le_of_eq (by ac_rfl))
    · split_ifs with hb
      · simp only [minB, ENat.add_iInf]
        exact le_iInf fun a => (projCost_le_of (e := (a, b, Reading.toB)) rfl).trans
          (by simp only [readCost, if_pos hb]; exact le_of_eq (by ac_rfl))
      · simp
  · refine le_projCost ?_
    rintro ⟨a, b, r⟩ rfl
    have hA : minB lawA ≤ lawA a := iInf_le _ a
    cases r <;> simp only [readCost]
    · by_cases h : pA a <;> simp only [h, if_true, if_false, add_top, le_top, add_zero]
      rw [add_comm (lawA a)]
      gcongr
      exact (min_le_left _ _).trans (iInf₂_le (f := fun a (_ : pA a) => lawA a) a h)
    · by_cases h : pB b <;> simp only [h, if_true, if_false, add_top, le_top]
      rw [show lawA a + lawB b + ra = lawB b + (ra + lawA a) by ac_rfl]
      gcongr
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by gcongr)
    · rw [show lawA a + lawB b + e = lawB b + (e + lawA a) by ac_rfl]
      gcongr
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by gcongr)

theorem field_B_eq_iff {e ra : ℕ∞} (he : e + minB lawA < ⊤) (hra : ra + minB lawA < ⊤) :
    field (readCost lawA lawB pA pB e ⊤) (fun x => x.2.1) = field (readCost lawA lawB pA pB ⊤ ra) (fun x => x.2.1) ↔
      minBr lawA pA ≤ ra + minB lawA ∨ (∀ b ∈ Best lawB, pB b) ∨
        minBr lawA pA < ⊤ ∧ ∀ b ∈ Best lawB, ¬ pB b ∧
          ∀ b', pB b' → lawB b + minBr lawA pA < lawB b' + (ra + minB lawA) := by
  have hx : min (minBr lawA pA) (e + minB lawA) < ⊤ := (min_le_right _ _).trans_lt he
  have hy : min (minBr lawA pA) (ra + minB lawA) < ⊤ := (min_le_right _ _).trans_lt hra
  have hf {κ : HA × HB × Reading → ℕ∞} : field κ (fun x => x.2.1) = Best (projCost κ fun x => x.2.1) := by
    ext b; rw [mem_field_iff]; rfl
  have h1 : Best (projCost (readCost lawA lawB pA pB e ⊤) fun x => x.2.1) = Best lawB := by
    ext b
    simp [Best, Feasible, projCost_B, ENat.add_lt_top, hx, ENat.add_le_add_iff_right hx.ne]
  have h2 : projCost (readCost lawA lawB pA pB ⊤ ra) (fun x => x.2.1) = fun b => lawB b +
      if pB b then min (minBr lawA pA) (ra + minB lawA) else minBr lawA pA := by
    funext b; rw [projCost_B]; split_ifs <;> simp
  rw [hf, hf, h1, h2, eq_comm, best_add_ite_iff lawB pB (min_le_left _ _) hy, min_eq_left_iff]
  by_cases hc : minBr lawA pA ≤ ra + minB lawA
  · simp [hc]
  · rw [min_eq_right (not_le.1 hc).le]

end OtherPart

end Cascade.RankedRuns.Field.Readings

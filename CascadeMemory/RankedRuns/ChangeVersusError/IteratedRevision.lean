import CascadeMemory.RankedRuns.ChangeVersusError.OtherUpdates

/-!
# Change against error when the latest report is always accepted

Conditionalizing a ranking on a set (`conditionalize`), as in Spohn's theory, makes that set true in every least
element, if it is nonempty and the firmness is not `0` (`minimisers_conditionalize`). If the law alone allows the first
of two reports to be true and to be false at no cost, some run of finite rank makes the second true, and the firmness
of the second is not `0`, the best runs after both are those of the ranked model whose later report is infallible
(`minimisers_conditionalize_two`). When no most plausible explanation keeps every report, the runs of `latestChange` are
not best (`disjoint_latestChange_best`).

Spohn's rule satisfies Darwiche and Pearl's postulates when the set is nonempty and the firmness is finite, not `0`,
and at least the least rank outside the set (`darwichePearl_conditionalize`); with a smaller firmness it can break them
(`not_darwichePearl_conditionalize`). Under the postulates, an element of the first set that is no more implausible than
any element of the second stays so (`DarwichePearl.least_of_least`), and a least element of the first set becomes least
(`DarwichePearl.least`). In general two such revisions can give opposite answers about change and error
(`darwichePearl_open`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns

variable {W J : Type*} {n : ℕ}

theorem minimisers_conditionalize {E : Type*} (κ : E → ℕ∞) {A : Set E} (hA : A.Nonempty) {m : ℕ∞} (hm : m ≠ 0) :
    {x | ∀ y, conditionalize κ A m x ≤ conditionalize κ A m y} = {x ∈ A | ∀ y ∈ A, κ x ≤ κ y} := by
  have h0 {x : E} : conditionalize κ A m x = 0 ↔ x ∈ A ∧ ∀ y ∈ A, κ x ≤ κ y := by
    by_cases hx : x ∈ A <;> simp [conditionalize, hx, hm, tsub_eq_zero_iff_le]
  obtain ⟨a, ha, hmin⟩ := (InvImage.wf κ wellFounded_lt).has_min A hA
  have ha0 := h0.2 ⟨ha, fun y hy => not_lt.1 (hmin y hy)⟩
  ext x
  exact ⟨fun h => h0.1 (nonpos_iff_eq_zero.1 ((h a).trans ha0.le)), fun h y => (h0.2 h).le.trans zero_le⟩

theorem minimisers_conditionalize_two (c : Law W n) (ρ ρ' : Report W n) {m : ℕ∞} (hm : m ≠ 0)
    (h1 : ∃ h, h ρ.t ∈ ρ.φ ∧ stepCost c h = 0) (h2 : ∃ h, h ρ.t ∉ ρ.φ ∧ stepCost c h = 0)
    (h3 : ∃ h, h ρ'.t ∈ ρ'.φ ∧ rankSeq c [ρ] h < ⊤) :
    {h | ∀ h', conditionalize (conditionalize (stepCost c) {h | h ρ.t ∈ ρ.φ} ρ.e) {h | h ρ'.t ∈ ρ'.φ} m h ≤
      conditionalize (conditionalize (stepCost c) {h | h ρ.t ∈ ρ.φ} ρ.e) {h | h ρ'.t ∈ ρ'.φ} m h'} =
      bestRec c [ρ] ρ' := by
  have hz {S : Run W n → Prop} (h : ∃ h, S h ∧ stepCost c h = 0) : ⨅ (h) (_ : S h), stepCost c h = 0 :=
    let ⟨h, hS, h0⟩ := h; nonpos_iff_eq_zero.1 ((iInf₂_le h hS).trans h0.le)
  have hc : conditionalize (stepCost c) {h | h ρ.t ∈ ρ.φ} ρ.e = rankSeq c [ρ] := by
    funext h
    by_cases hh : h ρ.t ∈ ρ.φ <;>
      simp [conditionalize, rankSeq, pen, hh, hz h1, hz h2, add_comm]
  have hr (h : Run W n) : rankRec c [ρ] ρ' h = open Classical in if h ρ'.t ∈ ρ'.φ then rankSeq c [ρ] h else ⊤ := by
    rw [rankRec, rankSeq_append]; by_cases hh : h ρ'.t ∈ ρ'.φ <;> simp [pen, hh]
  obtain ⟨a, ha, hat⟩ := h3
  rw [hc, minimisers_conditionalize _ ⟨a, ha⟩ hm]
  ext h
  simp only [bestRec, hr, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hh, H⟩ y
    rw [if_pos hh]; split_ifs with hy
    exacts [H y hy, le_top]
  · intro H
    have hh : h ρ'.t ∈ ρ'.φ := by
      by_contra hh
      have := H a
      rw [if_neg hh, if_pos ha] at this
      exact this.not_gt hat
    exact ⟨hh, fun y hy => by simpa [hh, show y ρ'.t ∈ ρ'.φ from hy] using H y⟩

/-- `κ'` orders the runs as some revision of `κ` by `A` may under Darwiche and Pearl's postulates: its least elements
are the least of `κ` in `A`, the order within `A` and within its complement is kept, and an element of `A` that was
less implausible, or no more implausible, than one outside `A` stays so. Only the order of the values matters. -/
structure DarwichePearl {E : Type*} (κ : E → ℕ∞) (A : Set E) (κ' : E → ℕ∞) : Prop where
  least : ∀ x, (∀ y, κ' x ≤ κ' y) ↔ x ∈ A ∧ ∀ y ∈ A, κ x ≤ κ y
  inside : ∀ x ∈ A, ∀ y ∈ A, κ' x ≤ κ' y ↔ κ x ≤ κ y
  outside : ∀ x ∉ A, ∀ y ∉ A, κ' x ≤ κ' y ↔ κ x ≤ κ y
  lt : ∀ x ∈ A, ∀ y ∉ A, κ x < κ y → κ' x < κ' y
  le : ∀ x ∈ A, ∀ y ∉ A, κ x ≤ κ y → κ' x ≤ κ' y

theorem darwichePearl_conditionalize {E : Type*} (κ : E → ℕ∞) {A : Set E} (hA : A.Nonempty) {m : ℕ∞} (hm : m ≠ 0)
    (hm' : m ≠ ⊤) (h : ⨅ x ∈ Aᶜ, κ x ≤ m) : DarwichePearl κ A (conditionalize κ A m) := by
  have key {x y : E} (hx : x ∈ A) (hy : y ∉ A) :
      conditionalize κ A m x ≤ κ x ∧ κ y ≤ conditionalize κ A m y := by
    rw [conditionalize, conditionalize, if_pos hx, if_neg hy]
    exact ⟨tsub_le_self, le_add_tsub.trans (add_le_add_left h _)⟩
  refine ⟨fun x => Set.ext_iff.1 (minimisers_conditionalize κ hA hm) x, fun x hx y hy => ?_, fun x hx y hy => ?_,
    fun x hx y hy l => (key hx hy).1.trans_lt (l.trans_le (key hx hy).2),
    fun x hx y hy l => (key hx hy).1.trans (l.trans (key hx hy).2)⟩
  · rw [conditionalize, conditionalize, if_pos hx, if_pos hy]
    exact tsub_le_tsub_iff_right (iInf₂_le y hy)
  · rw [conditionalize, conditionalize, if_neg hx, if_neg hy, ENat.add_le_add_iff_left hm']
    exact tsub_le_tsub_iff_right (iInf₂_le y hy)

theorem not_darwichePearl_conditionalize :
    ¬ DarwichePearl (![0, 1, 2] : Fin 3 → ℕ∞) {0, 1} (conditionalize ![0, 1, 2] {0, 1} 1) := fun H => by
  have h0 : ⨅ a ∈ ({0, 1} : Set (Fin 3)), (![0, 1, 2] : Fin 3 → ℕ∞) a = 0 :=
    nonpos_iff_eq_zero.1 (iInf₂_le (0 : Fin 3) (by simp))
  have h2 : ⨅ a ∈ ({0, 1} : Set (Fin 3))ᶜ, (![0, 1, 2] : Fin 3 → ℕ∞) a = 2 :=
    le_antisymm (iInf₂_le (2 : Fin 3) (by simp)) (le_iInf₂ fun a ha => by fin_cases a <;> simp at ha ⊢)
  have h := H.lt 1 (by simp) 2 (by simp) (by simp)
  rw [conditionalize, conditionalize, if_pos (by simp), if_neg (by simp), h0, h2] at h
  simp at h

theorem DarwichePearl.least_of_least {E : Type*} {κ κ' : E → ℕ∞} {A B : Set E} (H : DarwichePearl κ A κ') {x : E}
    (hA : x ∈ A) (h : ∀ y ∈ B, κ x ≤ κ y) : ∀ y ∈ B, κ' x ≤ κ' y := fun y hy => by
  by_cases hy' : y ∈ A
  exacts [(H.inside x hA y hy').2 (h y hy), H.le x hA y hy' (h y hy)]

theorem darwichePearl_open :
    let κ : Run Bool 1 → ℕ∞ := fun h => if h 0 = h 1 then 0 else 1
    ∃ κ₁ κ₂, DarwichePearl κ {h | h 0 = false} κ₁ ∧ DarwichePearl κ {h | h 0 = false} κ₂ ∧
      {h | h 1 = true ∧ ∀ h' : Run Bool 1, h' 1 = true → κ₁ h ≤ κ₁ h'} = {![false, true]} ∧
      {h | h 1 = true ∧ ∀ h' : Run Bool 1, h' 1 = true → κ₂ h ≤ κ₂ h'} = {![true, true]} := by
  refine ⟨fun h => (if h 0 = false then 0 else 2) + if h 0 = h 1 then 0 else 1,
    fun h => if h 0 = false ∧ h 1 = false then 0 else if h 0 = h 1 then 1 else 2, ?_, ?_, ?_, ?_⟩
  · constructor <;> simp only [Set.mem_ofPred_eq] <;> decide
  · constructor <;> simp only [Set.mem_ofPred_eq] <;> decide
  · ext h; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; revert h; decide
  · ext h; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; revert h; decide

theorem disjoint_latestChange_best [Fintype J] {c : Law W n} {r : J → Report W n}
    (H : ¬ ∃ h, MostPlausible c r h ∅) : Disjoint (latestChange c r) (best c r) :=
  Set.disjoint_left.2 fun h h1 h2 => H ⟨h, mostPlausible_iff.2 ⟨(violated_eq_empty_iff.2 h1.1).symm, h2⟩⟩

end Cascade.RankedRuns

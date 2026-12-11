import Research.Discrimination.Fields

/-!
# Forced versus selected within the class of positive additive rankings (B028 §A5 addendum)

`forall_best_iff` / `iUnion_field_eq_image` range over *arbitrary* rankings with a given
feasible set. Restricted to additive rankings with strictly positive (finite, natural) report
weights over a hard law (feasible set `F`, no graded law cost), the union of best sets is the
set of feasible explanations whose violated-report set is inclusion-minimal among feasible ones
(Reiter parsimony). Graded law costs are not covered here.
-/

set_option linter.unusedSectionVars false

namespace B028.Discrimination

namespace Parsimony

open Set

variable {H J α : Type*} [Fintype J] [DecidableEq J]

open Classical in
/-- Additive ranking over a hard law: on `F`, the sum of the weights of the violated reports
`V h`; off `F`, `⊤`. -/
noncomputable def addRank (F : Set H) (V : H → Finset J) (w : J → ℕ) (h : H) : ℕ∞ :=
  if h ∈ F then ((∑ j ∈ V h, w j : ℕ) : ℕ∞) else ⊤

/-- `h` is feasible and no feasible explanation violates a strictly smaller set of reports. -/
def Minimal (F : Set H) (V : H → Finset J) (h : H) : Prop :=
  h ∈ F ∧ ∀ h' ∈ F, V h' ⊆ V h → V h' = V h

lemma feasible_addRank (F : Set H) (V : H → Finset J) (w : J → ℕ) :
    Feasible (addRank F V w) = F := by
  ext h; by_cases hh : h ∈ F <;> simp [Feasible, addRank, hh]

/-- Positive weights select only parsimonious explanations. -/
theorem minimal_of_mem_best {F : Set H} {V : H → Finset J} {w : J → ℕ} (hw : ∀ j, 0 < w j)
    {h : H} (hb : h ∈ Best (addRank F V w)) : Minimal F V h := by
  have hF : h ∈ F := by
    have := hb.1; rwa [feasible_addRank] at this
  refine ⟨hF, fun h' hF' hsub => ?_⟩
  by_contra hne
  obtain ⟨j, hjh, hjh'⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
  have hlt : ∑ i ∈ V h', w i < ∑ i ∈ V h, w i :=
    Finset.sum_lt_sum_of_subset hsub hjh hjh' (hw j) (fun _ _ _ => Nat.zero_le _)
  have hle := hb.2 h'
  simp only [addRank, hF, hF', if_true, Nat.cast_le] at hle
  omega

/-- Weight 1 on `h`'s violated reports, `card J + 1` elsewhere. -/
def sepWeight (V : H → Finset J) (h : H) (j : J) : ℕ :=
  if j ∈ V h then 1 else Fintype.card J + 1

lemma sepWeight_pos (V : H → Finset J) (h : H) (j : J) : 0 < sepWeight V h j := by
  unfold sepWeight; split_ifs <;> omega

/-- Every parsimonious explanation is best under some positive additive ranking. -/
theorem mem_best_of_minimal {F : Set H} {V : H → Finset J} {h : H} (hm : Minimal F V h) :
    h ∈ Best (addRank F V (sepWeight V h)) := by
  refine ⟨by rw [feasible_addRank]; exact hm.1, fun h' => ?_⟩
  by_cases hF' : h' ∈ F
  · simp only [addRank, hm.1, hF', if_true, Nat.cast_le]
    have hself : ∑ j ∈ V h, sepWeight V h j = (V h).card := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun j hj => by simp [sepWeight, hj]
    by_cases hsub : V h' ⊆ V h
    · rw [hm.2 h' hF' hsub]
    · obtain ⟨j, hj', hj⟩ := Finset.not_subset.1 hsub
      have h1 : sepWeight V h j ≤ ∑ i ∈ V h', sepWeight V h i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj'
      have h2 : (V h).card ≤ Fintype.card J := Finset.card_le_univ _
      have hj1 : sepWeight V h j = Fintype.card J + 1 := by simp [sepWeight, hj]
      rw [hj1] at h1
      rw [hself]; omega
  · simp [addRank, hF']

/-- **Union over positive additive rankings.** The answers given by some positive additive
ranking are exactly the answers of parsimonious explanations. -/
theorem iUnion_field_additive (F : Set H) (V : H → Finset J) (q : H → α) :
    (⋃ w ∈ {w : J → ℕ | ∀ j, 0 < w j}, field (addRank F V w) q) = q '' {h | Minimal F V h} := by
  ext a
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨w, hw, h, hb, rfl⟩; exact ⟨h, minimal_of_mem_best hw hb, rfl⟩
  · rintro ⟨h, hm, rfl⟩
    exact ⟨sepWeight V h, sepWeight_pos V h, h, mem_best_of_minimal hm, rfl⟩

/-- **Forced within the positive additive class.** A property holds of every best explanation
under every positive additive ranking iff it holds of every parsimonious explanation. -/
theorem forall_best_additive_iff (F : Set H) (V : H → Finset J) (P : H → Prop) :
    (∀ w : J → ℕ, (∀ j, 0 < w j) → ∀ h ∈ Best (addRank F V w), P h) ↔
      ∀ h, Minimal F V h → P h := by
  constructor
  · intro hP h hm; exact hP _ (sepWeight_pos V h) h (mem_best_of_minimal hm)
  · intro hP w hw h hb; exact hP h (minimal_of_mem_best hw hb)

/-! ### The librarian's witness -/

/-- `W = {0,1,2}`, one time; report 0 says 'state 0', report 1 says 'state 1'. -/
def Vw (h : Fin 3) : Finset (Fin 2) := Finset.univ.filter fun j => (h : ℕ) ≠ j

/-- **Witness.** State 2 is feasible and violates both reports. It is never best under any
positive additive ranking, but it is best under some arbitrary ranking with the same feasible
set; so A5's equivalence fails for the positive additive class. -/
theorem librarian_witness :
    (2 : Fin 3) ∈ Feasible (addRank univ Vw (fun _ => 1)) ∧
    (∀ w : Fin 2 → ℕ, (∀ j, 0 < w j) → (2 : Fin 3) ∉ Best (addRank univ Vw w)) ∧
    (∃ θ : Fin 3 → ℕ∞, Feasible θ = univ ∧ (2 : Fin 3) ∈ Best θ) := by
  refine ⟨by rw [feasible_addRank]; trivial, fun w hw hb => ?_,
    ⟨pick univ 2, feasible_pick (mem_univ _), mem_best_pick _ _⟩⟩
  have hm := minimal_of_mem_best hw hb
  have := hm.2 0 (mem_univ _) (by decide)
  exact absurd this (by decide)

end Parsimony

end B028.Discrimination

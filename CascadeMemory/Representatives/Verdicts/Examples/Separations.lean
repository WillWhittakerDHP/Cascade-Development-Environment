import CascadeMemory.Representatives.Verdicts.Basic

/-!
# Representatives: two separating examples

* `Examples.NaturalThresholds`: members `ℕ`, questions `n` read as "`x ≥ n`".  The whole of `ℕ` is pairwise
  directed and closed under conjunction (`max`), no member decides, but the constructed verdict
  `fun _ => True` decides and is certified by one-requirement certificates.  So finiteness in
  `exists_member_decides_iff` (`Representatives/Verdicts/GenericPoints.lean`) is needed.
* `Examples.Subsets`: members are subsets of `{0, 1}` (`Finset (Fin 2)`), the class is the
  upward-closed predicates.  `Γ₁ = {∅, {0,1}}` and `Γ₂ = {{0}, {0,1}}` have the same member decider
  `{0,1}` and the same possibility on the class, but after the evidence "`1` absent" (not upward
  closed) they differ on "`0` present".
-/

namespace Cascade.Representatives

/-! ## The naturals -/

namespace Examples.NaturalThresholds

/-- `natSat x n`: the member `x` answers the question "`x ≥ n`" positively. -/
def natSat (x n : ℕ) : Prop := n ≤ x

theorem natSat_max (x q r : ℕ) : natSat x (max q r) ↔ natSat x q ∧ natSat x r := max_le_iff

theorem pairDirected : PairDirected natSat Set.univ Set.univ :=
  fun q _ r _ _ _ => ⟨max q r, trivial, le_max_left q r, le_max_right q r⟩

theorem no_member_decides (t : ℕ) : ¬ Decides natSat Set.univ Set.univ (natSat t) := by
  intro h
  have : natSat t (t + 1) := (h (t + 1) trivial).1 ⟨t + 1, trivial, le_rfl⟩
  exact absurd this (by simp [natSat])

theorem true_certifiedLe_one :
    CertifiedLe natSat Set.univ natSat 1 Set.univ (fun _ => True) := by
  intro q _ _
  refine ⟨[q], le_rfl, fun r hr => ?_, fun x _ hx => hx q (List.mem_singleton.2 rfl)⟩
  rw [List.mem_singleton.1 hr]
  exact ⟨q, trivial, le_rfl⟩

theorem true_decides : Decides natSat Set.univ Set.univ (fun _ => True) := by
  refine decides_of_certified_joint (satR := natSat) (fun _ _ _ => trivial)
    (fun q hq hv => ?_) (joint_of_pairDirected max natSat_max ⟨0, trivial⟩ pairDirected)
  obtain ⟨L, -, h⟩ := true_certifiedLe_one q hq hv
  exact ⟨L, h⟩

theorem member_vs_constructed :
    PairDirected natSat Set.univ Set.univ ∧
      Decides natSat Set.univ Set.univ (fun _ => True) ∧
      (¬ ∃ t ∈ (Set.univ : Set ℕ), Decides natSat Set.univ Set.univ (natSat t)) ∧
      ¬ (Set.univ : Set ℕ).Finite :=
  ⟨pairDirected, true_decides, fun ⟨t, _, h⟩ => no_member_decides t h, Set.infinite_univ⟩

end Examples.NaturalThresholds

/-! ## Evidence outside the class -/

namespace Examples.Subsets

/-- Members are subsets of `{0, 1}`; a question is a predicate on them. -/
def subSat (x : Finset (Fin 2)) (q : Finset (Fin 2) → Prop) : Prop := q x

/-- The class: upward-closed predicates. -/
def upClosed : Set (Finset (Fin 2) → Prop) := {q | ∀ x y, x ⊆ y → q x → q y}

/-- `Γ₁ = {∅, {0,1}}`. -/
def Γ₁ : Set (Finset (Fin 2)) := {∅, Finset.univ}
/-- `Γ₂ = {{0}, {0,1}}`. -/
def Γ₂ : Set (Finset (Fin 2)) := {{0}, Finset.univ}

/-- The evidence "`1` is absent" (not upward closed). -/
def bAbsent : Finset (Fin 2) → Prop := fun x => (1 : Fin 2) ∉ x
/-- The question "`0` is present" (upward closed). -/
def aPresent : Finset (Fin 2) → Prop := fun x => (0 : Fin 2) ∈ x

theorem aPresent_mem : aPresent ∈ upClosed := fun _ _ hxy h => hxy h

theorem bAbsent_not_mem : bAbsent ∉ upClosed := by
  intro h
  have := h ∅ Finset.univ (Finset.empty_subset _) (by simp [bAbsent])
  simp [bAbsent] at this

theorem univ_decides_of_mem {Γ : Set (Finset (Fin 2))} (hu : Finset.univ ∈ Γ) :
    Decides subSat Γ upClosed (subSat Finset.univ) :=
  (member_decides_iff hu).2 fun x _ q hq hs => hq x _ (Finset.subset_univ x) hs

theorem univ_decides₁ : Decides subSat Γ₁ upClosed (subSat Finset.univ) :=
  univ_decides_of_mem (Or.inr rfl)
theorem univ_decides₂ : Decides subSat Γ₂ upClosed (subSat Finset.univ) :=
  univ_decides_of_mem (Or.inr rfl)

theorem same_profile : ∀ q ∈ upClosed, Representatives.Poss subSat Γ₁ q ↔ Representatives.Poss subSat Γ₂ q :=
    fun q hq =>
  ((univ_decides₁ q hq).trans (univ_decides₂ q hq).symm)

theorem survivors_differ :
    ¬ Representatives.Poss subSat (Γ₁ ∩ {x | subSat x bAbsent}) aPresent ∧
      Representatives.Poss subSat (Γ₂ ∩ {x | subSat x bAbsent}) aPresent := by
  refine ⟨?_, ⟨{0}, ⟨Or.inl rfl, by simp [subSat, bAbsent]⟩, by simp [subSat, aPresent]⟩⟩
  rintro ⟨x, ⟨hx, hb⟩, ha⟩
  rcases hx with rfl | hx
  · simp [subSat, aPresent] at ha
  · rw [Set.mem_singleton_iff] at hx; subst hx
    simp [subSat, bAbsent] at hb

theorem continuation_not_determined :
    Decides subSat Γ₁ upClosed (subSat Finset.univ) ∧
      Decides subSat Γ₂ upClosed (subSat Finset.univ) ∧
      (∀ q ∈ upClosed, Representatives.Poss subSat Γ₁ q ↔ Representatives.Poss subSat Γ₂ q) ∧
      bAbsent ∉ upClosed ∧ aPresent ∈ upClosed ∧
      ¬ Representatives.Poss subSat (Γ₁ ∩ {x | subSat x bAbsent}) aPresent ∧
      Representatives.Poss subSat (Γ₂ ∩ {x | subSat x bAbsent}) aPresent :=
  ⟨univ_decides₁, univ_decides₂, same_profile, bAbsent_not_mem, aPresent_mem,
    survivors_differ.1, survivors_differ.2⟩

end Examples.Subsets

end Cascade.Representatives

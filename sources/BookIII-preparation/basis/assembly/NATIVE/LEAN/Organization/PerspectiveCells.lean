import Organization.Indispensable
import Organization.Perspectives

/-!
# Organization.PerspectiveCells — the two-perspective family as one cell organization

In `Organization.Indispensable` the two perspectives — supply incidence `inS` (perspective `A`) and
body class `body` (perspective `B`) — are free Boolean coordinates of a situation.  Here they are
read as an actual **cell organization** (`Organization.Perspectives.CellOrg`) of the same portions:
perspective `false` has the single class "in `S`", perspective `true` the single class "body", and
the cells are the realized combinations.

* `cells_present`: the joint cell organization is cycle-free and satisfies both of Harel's
  disjointness clauses, and the constituency of each perspective's class blob is exactly that
  perspective's classification (`constA_iff`, `constB_iff`).
* **Indispensability survives the presentation** (`two_perspectives_needed_cells`): replacing one
  perspective's information by any entailed fact about the *other perspective's constituency in the
  cell organization* and its record leaves the landing open.
* **What is indispensable is the combination.**  One fact about the cell organization's realized
  combinations — the bearers of the cells lying below *both* classes are among `p₂` and `q`
  (`CombinationFact`) — is entailed by the family (`combination_entailed`), does not mention the
  landing, and together with the two outside records and their assembly **determines the landing**
  without any of the supplied facts of either perspective (`combination_replaces`).  It is a fact
  about neither perspective alone (`combination_not_A`, `combination_not_B`).

So "two perspectives are needed" is exact under the substitution grammar of
`Organization.Indispensable` (facts about one perspective): neither perspective's information
suffices, and what does suffice is information about their joint combinations — exactly what a cell
organization records and what neither perspective records.
-/

namespace Organization.PerspectiveCells
open Organization.Indispensable Organization.Perspectives Cascade.PriorArt.Harel Cascade.Answer

/-- The relational classification of a situation: perspective `false` is supply incidence,
perspective `true` is body class; each perspective has one class. -/
def clsOf (s : Sit) : (p : Bool) → ℕ → Unit → Prop := fun p n _ =>
  if p then s.body n = true else s.inS n = true

/-- Constituency of perspective `A`'s class in the joint cell organization is supply incidence. -/
theorem constA_iff (s : Sit) (n : ℕ) :
    SetMeans (CellOrg (clsOf s)) (cellModel (clsOf s)) (.cls false ()) (.atom n) ↔ s.inS n = true := by
  rw [cell_const_iff]; simp [clsOf]

/-- Constituency of perspective `B`'s class in the joint cell organization is body class. -/
theorem constB_iff (s : Sit) (n : ℕ) :
    SetMeans (CellOrg (clsOf s)) (cellModel (clsOf s)) (.cls true ()) (.atom n) ↔ s.body n = true := by
  rw [cell_const_iff]; simp [clsOf]

/-- **Both perspectives in one well-formed Harel organization**, each read off its class blob. -/
theorem cells_present (s : Sit) :
    CycleFree (CellOrg (clsOf s)) ∧ ReflexiveOrthogonalDisjoint (CellOrg (clsOf s)) ∧
      OrthogonalDisjoint (CellOrg (clsOf s)) ∧
      (∀ n, SetMeans (CellOrg (clsOf s)) (cellModel (clsOf s)) (.cls false ()) (.atom n) ↔ s.inS n = true) ∧
      (∀ n, SetMeans (CellOrg (clsOf s)) (cellModel (clsOf s)) (.cls true ()) (.atom n) ↔ s.body n = true) :=
  ⟨cell_cycleFree _, cell_reflexiveOD _, cell_orthogonalDisjoint _, constA_iff s, constB_iff s⟩

/-- The constituency predicate of perspective `A`'s class. -/
def constA (s : Sit) (n : ℕ) : Prop :=
  SetMeans (CellOrg (clsOf s)) (cellModel (clsOf s)) (.cls false ()) (.atom n)

/-- The constituency predicate of perspective `B`'s class. -/
def constB (s : Sit) (n : ℕ) : Prop :=
  SetMeans (CellOrg (clsOf s)) (cellModel (clsOf s)) (.cls true ()) (.atom n)

theorem constA_eq (s : Sit) : constA s = fun n => s.inS n = true := funext fun n => propext (constA_iff s n)
theorem constB_eq (s : Sit) : constB s = fun n => s.body n = true := funext fun n => propext (constB_iff s n)

/-- **Indispensability, with facts about one perspective's constituency in the cell organization**:
no entailed fact about `A`'s class constituency and record replaces `B`, and no entailed fact about
`B`'s replaces `A`. -/
theorem two_perspectives_needed_cells :
    Field.Determined Γ Sit.land 1 ∧
      (∀ Φ : (ℕ → Prop) → Bool → Prop, (∀ s ∈ Γ, Φ (constA s) s.sbit) →
        Field.Underdetermined {s | Lic s ∧ InfoA s ∧ Φ (constA s) s.sbit} Sit.land) ∧
      (∀ Ψ : (ℕ → Prop) → Bool → Prop, (∀ s ∈ Γ, Ψ (constB s) s.bbit) →
        Field.Underdetermined {s | Lic s ∧ InfoB s ∧ Ψ (constB s) s.bbit} Sit.land) := by
  refine ⟨landing_determined, fun Φ hΦ => ?_, fun Ψ hΨ => ?_⟩
  · have := eliminate_B (fun inS b => Φ (fun n => inS n = true) b)
      (fun s hs => by have := hΦ s hs; rwa [constA_eq] at this)
    simpa only [ΓA, constA_eq] using this
  · have := eliminate_A (fun body b => Ψ (fun n => body n = true) b)
      (fun s hs => by have := hΨ s hs; rwa [constB_eq] at this)
    simpa only [ΓB, constB_eq] using this

/-! ## What is indispensable is the combination -/

/-- **A fact about realized combinations**: every bearer in both classes (in the cells below both
class blobs) is `p₂` or `q`. -/
def CombinationFact (s : Sit) : Prop := ∀ n, constA s n → constB s n → n = 1 ∨ n = 3

/-- The family entails the combination fact. -/
theorem combination_entailed : ∀ s ∈ Γ, CombinationFact s := by
  rintro s ⟨-, ⟨-, -, hpa, hla⟩, ⟨-, -, hpb⟩⟩ n hA hB
  replace hA := (constA_iff s n).1 hA
  replace hB := (constB_iff s n).1 hB
  by_cases hn : Named n
  · rcases hn with h | h | h | h
    · subst h; rw [hpb] at hB; cases hB
    · exact Or.inl h
    · subst h; rw [hpa] at hA; cases hA
    · exact Or.inr h
  · rw [hla n hn] at hA; cases hA

/-- **One combination fact replaces the supplied information of both perspectives**: with the two
outside records and their assembly, it determines the landing. -/
theorem combination_replaces :
    Field.Determined {s | Lic s ∧ CompatA s ∧ EvA s ∧ CompatB s ∧ EvB s ∧ CombinationFact s}
      Sit.land 1 := by
  refine ⟨⟨base, base_mem.1, base_mem.2.1.1, base_mem.2.1.2.1, base_mem.2.2.1, base_mem.2.2.2.1,
    combination_entailed base base_mem⟩, fun s hs => ?_⟩
  obtain ⟨hl, hca, hea, hcb, heb, hc⟩ := hs
  have hS : s.inS s.land = true := hca ▸ hea
  have hB : s.body s.land = true := hcb ▸ heb
  rcases hc s.land ((constA_iff s _).2 hS) ((constB_iff s _).2 hB) with h | h
  · exact h
  · exact absurd h hl

/-- The combination fact is not a fact about perspective `A` alone: two situations with the same
supply classification differ on it. -/
theorem combination_not_A :
    ∃ s t : Sit, s.inS = t.inS ∧ CombinationFact s ∧ ¬ CombinationFact t := by
  refine ⟨⟨0, fun n => decide (n = 2), fun _ => false, false, false⟩,
    ⟨0, fun n => decide (n = 2), fun n => decide (n = 2), false, false⟩, rfl, ?_, ?_⟩
  · intro n _ hB; have := (constB_iff _ n).1 hB; simp at this
  · intro h
    rcases h 2 ((constA_iff _ _).2 (by simp)) ((constB_iff _ _).2 (by simp)) with h | h <;> simp at h

/-- …nor about perspective `B` alone. -/
theorem combination_not_B :
    ∃ s t : Sit, s.body = t.body ∧ CombinationFact s ∧ ¬ CombinationFact t := by
  refine ⟨⟨0, fun _ => false, fun n => decide (n = 2), false, false⟩,
    ⟨0, fun n => decide (n = 2), fun n => decide (n = 2), false, false⟩, rfl, ?_, ?_⟩
  · intro n hA _; have := (constA_iff _ n).1 hA; simp at this
  · intro h
    rcases h 2 ((constA_iff _ _).2 (by simp)) ((constB_iff _ _).2 (by simp)) with h | h <;> simp at h

end Organization.PerspectiveCells

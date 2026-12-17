import Cascade.Observation
import Cascade.Org
import Cascade.Reference.Consequences
import Organization.Atoms

namespace CascadeResearch.SuppliedMeaning

open Cascade Cascade.Answer Cascade.Observation

/-- On a common carrier with an agreed answer vocabulary, keeping the same labelled field
under every restriction is equivalent to pointwise agreement on the original family. -/
theorem same_fields_on_all_restrictions_iff {M A : Type} (Γ : Set M) (p q : M → A) :
    (∀ Δ ⊆ Γ, Field Δ p = Field Δ q) ↔ (∀ w ∈ Γ, p w = q w) := by
  constructor
  · intro all_fields w hw
    have single := all_fields {w} (Set.singleton_subset_iff.mpr hw)
    simpa [Cascade.Answer.Field] using single
  · intro agree Δ sub
    exact Field.congr (fun w hw => agree w (sub hw))

/-- If updates can only select sensor outcomes, agreement of the labelled fields within each
outcome is necessary and sufficient for agreement after every such update. -/
theorem same_fields_on_observable_restrictions_iff {M O A : Type}
    (Γ : Set M) (h : M → O) (p q : M → A) :
    (∀ U : Set O, Field {w | w ∈ Γ ∧ h w ∈ U} p = Field {w | w ∈ Γ ∧ h w ∈ U} q) ↔
    (∀ y, Field {w | w ∈ Γ ∧ h w = y} p = Field {w | w ∈ Γ ∧ h w = y} q) := by
  constructor
  · intro updates y
    simpa using updates {y}
  · intro cells U
    have transfer (u v : M → A)
        (local_fields : ∀ y, Field {w | w ∈ Γ ∧ h w = y} u ⊆ Field {w | w ∈ Γ ∧ h w = y} v) :
        Field {w | w ∈ Γ ∧ h w ∈ U} u ⊆ Field {w | w ∈ Γ ∧ h w ∈ U} v := by
      rintro a ⟨w, ⟨hΓ, hU⟩, rfl⟩
      obtain ⟨w', ⟨hΓ', same⟩, value⟩ := local_fields (h w) ⟨w, ⟨hΓ, rfl⟩, rfl⟩
      exact ⟨w', ⟨hΓ', same ▸ hU⟩, value⟩
    exact Set.Subset.antisymm (transfer p q fun y => (cells y).le)
      (transfer q p fun y => (cells y).ge)

/-- Four atomic port blobs: inlet, junction, left and right. Placements and all hierarchical
data are the same. The last supplied edge selects an outlet. -/
def layout (left : Bool) : Org where
  n := 4
  H := { sub := fun _ => [], comp := fun _ _ => 0,
         edge := [(0, 1), (1, if left then 2 else 3)] }
  μ := fun blob => [blob.val]

theorem layouts_acyclic (left : Bool) : (layout left).H.acyclicCheck = true := by
  cases left <;> decide

/-- Native Book II supplier query: can bearer 0 at the inlet reach blob 2 within two edges? -/
def reachesLeft (left : Bool) : Bool := decide (0 ∈ (layout left).reachSet (2 : Fin 4) 2)

theorem reachesLeft_value (left : Bool) : reachesLeft left = left := by
  cases left <;> decide

/-- Keep precisely the worlds in which the two attributed layouts have opposite outlet edges: the
drawn layout of a world answers `reachesLeft world`, the built one answers for the opposite layout. -/
def built (world : Bool) := reachesLeft (!world)

theorem same_partition : Restates Set.univ reachesLeft built := by
  apply restates_iff.mpr
  intro x _ y _
  cases x <;> cases y <;> decide

theorem same_field : Field Set.univ reachesLeft = Field Set.univ built := by
  ext a
  constructor
  · intro _
    exact ⟨!a, Set.mem_univ _, by simp [built, reachesLeft_value]⟩
  · intro _
    exact ⟨a, Set.mem_univ _, reachesLeft_value a⟩

theorem opposite_answers (world : Bool) : reachesLeft world ≠ built world := by
  cases world <;> decide

/-- Without a coupling premise, a plan that specifies the left outlet leaves both installed
answers inhabited. This compares plans and installations on one family of pairs. -/
theorem drawing_alone_leaves_installation_open :
    Field.Underdetermined {w : Bool × Bool | reachesLeft w.1 = true}
      (fun w => reachesLeft w.2) := by
  exact ⟨(true, false), by decide, (true, true), by decide, by decide⟩

end CascadeResearch.SuppliedMeaning

namespace CascadeResearch.Candidacy

open Cascade Cascade.Reference

/-- The first description is anchored to A. The second may denote A, B, or nothing. -/
def input : InputA := ⟨2, [[some 0], [some 0, some 1, none]], [], [], [], []⟩

def situation (second : Option Nat) (bExists : Bool) : World where
  ref d := if d = 0 then some 0 else if d = 1 then second else none
  ex b := if b = 1 then bExists else decide (b < 4)
  val _ _ := false

theorem admitted (A : Atoms) (s : Option Nat) (e : Bool)
    (listed : s ∈ [some 0, some 1, none]) (linked : s = some 1 → e = true) :
    AdmissibleA A input (situation s e) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d
    by_cases h : d < 2
    · rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
      · simp [situation, input, InputA.candOf]
      · simpa [situation, input, InputA.candOf] using listed
    · have h0 : d ≠ 0 := by omega
      have h1 : d ≠ 1 := by omega
      simp [situation, input, InputA.candOf, h, h0, h1]
  · intro d b hd href
    change d < 2 at hd
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · simp [situation] at href
      subst b
      rfl
    · have hs : s = some b := by simpa [situation] using href
      have hb : b = 0 ∨ b = 1 := by
        subst s
        simpa using listed
      rcases hb with rfl | rfl
      · rfl
      · simpa [situation] using linked hs
  · simp [input]
  · simp [input]

/-- Fix all reference and attribute values and the entire supplier. B is listed in both
cases; an unselected candidate may exist or fail to exist. -/
theorem existence_varies (A : Atoms) :
    AdmissibleA A input (situation none false) ∧ AdmissibleA A input (situation none true) ∧
    (situation none false).ref = (situation none true).ref ∧
    (situation none false).ex 1 ≠ (situation none true).ex 1 :=
  ⟨admitted A _ _ (by decide) (by simp), admitted A _ _ (by decide) (by simp), rfl, by decide⟩

/-- The reference layer's report language cannot detect this difference for any report or
source policy. Its explicit existence formula can. -/
theorem reports_agree_existence_formula_differs (A : Atoms) :
    (∀ (r : Report) (p : Policy),
      reportHolds (situation none false) r p ↔ reportHolds (situation none true) r p) ∧
    ¬ fsemA A input.nDesc (situation none false) [] [] (.exists_ 1) ∧
    fsemA A input.nDesc (situation none true) [] [] (.exists_ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r p
    cases p <;> exact Iff.rfl
  · simp [fsemA, situation]
  · simp [fsemA, situation]

/-- Fix the complete existence assignment and structural supplier. Vary which existing
bearer the second description denotes. The co-reference answer changes. -/
theorem coreference_varies (A : Atoms) :
    AdmissibleA A input (situation (some 0) true) ∧ AdmissibleA A input (situation (some 1) true) ∧
    (situation (some 0) true).ex = (situation (some 1) true).ex ∧
    corefA (situation (some 0) true) 0 1 ∧ ¬ corefA (situation (some 1) true) 0 1 :=
  ⟨admitted A _ _ (by decide) (by simp), admitted A _ _ (by decide) (by simp), rfl,
   ⟨0, rfl, rfl⟩, by simp [corefA, situation]⟩

/-- A proposed crossed case is inadmissible: the description selects an absent B. -/
theorem cannot_denote_absent (A : Atoms) : ¬ AdmissibleA A input (situation (some 1) false) := by
  intro h
  have impossible := h.exist 1 1 (by decide) rfl
  exact Bool.noConfusion impossible

open CascadeResearch.SuppliedMeaning in
/-- Both organizational suppliers admit the very same world. Their bounded route answers
for its anchored inlet bearer differ while all port placements stay fixed. -/
theorem organization_varies :
    AdmissibleA (layout true).atoms input (situation (some 0) true) ∧
    AdmissibleA (layout false).atoms input (situation (some 0) true) ∧
    reachesLeft true ≠ reachesLeft false :=
  ⟨admitted _ _ _ (by decide) (by simp), admitted _ _ _ (by decide) (by simp), by decide⟩

end CascadeResearch.Candidacy

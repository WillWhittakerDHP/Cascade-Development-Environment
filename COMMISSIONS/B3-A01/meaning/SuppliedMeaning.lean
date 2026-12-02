import Cascade.Observation
import Cascade.Org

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

/-- Keep precisely the worlds in which the two attributed layouts have opposite outlet edges. -/
def drawn (world : Bool) := reachesLeft world
def built (world : Bool) := reachesLeft (!world)

theorem same_partition : Restates Set.univ drawn built := by
  apply restates_iff.mpr
  intro x _ y _
  cases x <;> cases y <;> decide

theorem same_field : Field Set.univ drawn = Field Set.univ built := by
  ext a
  constructor
  · intro _
    exact ⟨!a, Set.mem_univ _, by simp [built, reachesLeft_value]⟩
  · intro _
    exact ⟨a, Set.mem_univ _, reachesLeft_value a⟩

theorem opposite_answers (world : Bool) : drawn world ≠ built world := by
  cases world <;> decide

/-- Without a coupling premise, a plan that specifies the left outlet leaves both installed
answers inhabited. This compares plans and installations on one family of pairs. -/
theorem drawing_alone_leaves_installation_open :
    Field.Underdetermined {w : Bool × Bool | reachesLeft w.1 = true}
      (fun w => reachesLeft w.2) := by
  exact ⟨(true, false), by decide, (true, true), by decide, by decide⟩

end CascadeResearch.SuppliedMeaning

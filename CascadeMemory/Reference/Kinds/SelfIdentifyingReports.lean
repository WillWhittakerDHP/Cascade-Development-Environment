import CascadeMemory.Reference.Kinds.ReadingFrames

/-!
# Reports that identify their own subject

A report that the candidate it concerns has value `v`, read in each case under the designation in force there,
excludes a candidate from being its subject exactly when no admitted case in which it concerns that candidate gives
the candidate the value `v` (`about_acceptAbout`).  Where records fix every candidate's value, the possible subjects
left are those with the recorded value `v`; if all have it, nothing is selected.  The same report frozen as a claim
about one such candidate selects nothing (`about_acceptAbout_of_records`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Kinds.ReadingFrames

open Cascade.Answer Cascade.Family

variable {M C : Type} {Γ : Set M} {about : M → C} {val : M → C → Bool} {v : Bool}

theorem about_acceptAbout :
    Field (acceptAbout Γ about val v) about =
      {c | v ∈ Field (restrict Γ fun m => about m = c) fun m => val m c} := by
  ext c
  constructor
  · rintro ⟨m, ⟨hm, hv⟩, rfl⟩; exact ⟨m, ⟨hm, rfl⟩, hv⟩
  · rintro ⟨m, ⟨hm, rfl⟩, hv⟩; exact ⟨m, ⟨hm, hv⟩, rfl⟩

theorem about_acceptAbout_of_records {r : C → Bool} (hr : ∀ m ∈ Γ, val m = r) :
    Field (acceptAbout Γ about val v) about = Field Γ about ∩ {c | r c = v} ∧
      ∀ c, r c = v → (restrict Γ fun m => val m c = v) = Γ := by
  refine ⟨?_, fun c hc => Set.ext fun m => ⟨And.left, fun hm => ⟨hm, (congrFun (hr m hm) c).trans hc⟩⟩⟩
  ext c
  constructor
  · rintro ⟨m, ⟨hm, hv⟩, rfl⟩; exact ⟨⟨m, hm, rfl⟩, hr m hm ▸ hv⟩
  · rintro ⟨⟨m, hm, rfl⟩, hv⟩; exact ⟨m, ⟨hm, (congrFun (hr m hm) _).trans hv⟩, rfl⟩

end Cascade.Reference.Kinds.ReadingFrames

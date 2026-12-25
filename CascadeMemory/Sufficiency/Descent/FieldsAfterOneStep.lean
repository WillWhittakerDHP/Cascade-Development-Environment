import Cascade.Family.Fitting
import Cascade.Observation

/-!
# The values of a record after one step

`next m` holds the possible successors of the case `m`, and each successor of a case with record `c` has the record
`V c`.  The possible records after the step are the images under `V` of the records of the cases that have a successor
(`field_after`); if every case has one, they are the images of all the records before the step
(`field_after_eq_image`).  Without that premise an image can be missing (`Cascade.Family.expand_needs_premise`).  If
successors of one case may differ in their records, the records after the step need not be the images of those before
it under any map (`field_after_not_image`).

That the record before the step determines the record after it, and determines the answer to a question before it, does
not make it determine the answer after the step (`tracked_resolved_not_after`): in `resolves_along` the record has to
determine the answer among the successors.
-/

set_option autoImplicit false

namespace Cascade.Sufficiency.Descent

open Answer Family Observation

theorem field_after {M O A : Type} {Γ : Set M} {next : M → Set M} {ρ : M → O} {V : O → O} (r : O → A)
    (hV : ∀ m ∈ Γ, ∀ m' ∈ next m, ρ m' = V (ρ m)) :
    Field (expand Γ next) (fun p => r (ρ p.2)) = (fun c => r (V c)) '' Field {m ∈ Γ | (next m).Nonempty} ρ := by
  ext a
  constructor
  · rintro ⟨⟨m, m'⟩, ⟨hm, hm'⟩, rfl⟩
    exact ⟨ρ m, ⟨m, ⟨hm, m', hm'⟩, rfl⟩, congrArg r (hV m hm m' hm').symm⟩
  · rintro ⟨_, ⟨m, ⟨hm, m', hm'⟩, rfl⟩, rfl⟩
    exact ⟨(m, m'), ⟨hm, hm'⟩, congrArg r (hV m hm m' hm')⟩

theorem field_after_eq_image {M O A : Type} {Γ : Set M} {next : M → Set M} {ρ : M → O} {V : O → O} (r : O → A)
    (hV : ∀ m ∈ Γ, ∀ m' ∈ next m, ρ m' = V (ρ m)) (h : ∀ m ∈ Γ, (next m).Nonempty) :
    Field (expand Γ next) (fun p => r (ρ p.2)) = (fun c => r (V c)) '' Field Γ ρ := by
  rw [field_after r hV, Set.sep_eq_self_iff_mem_true.2 h]

theorem field_after_not_image :
    ∃ (Γ : Set Bool) (next : Bool → Set Bool) (ρ : Bool → Bool), (∀ m, (next m).Nonempty) ∧
      ∀ V : Bool → Bool, Field (expand Γ next) (fun p => ρ p.2) ≠ V '' Field Γ ρ := by
  refine ⟨{true}, fun _ => Set.univ, id, fun _ => ⟨true, trivial⟩, fun V h => ?_⟩
  have key : ∀ b : Bool, b = V true := fun b => by
    have hb : b ∈ Field (expand ({true} : Set Bool) fun _ => Set.univ) (fun p => id p.2) :=
      ⟨(true, b), ⟨rfl, trivial⟩, rfl⟩
    rw [h] at hb
    obtain ⟨_, ⟨m, hm, rfl⟩, e⟩ := hb
    exact e.symm.trans (congrArg V hm)
  exact Bool.noConfusion ((key true).trans (key false).symm)

theorem tracked_resolved_not_after :
    let Γ : Set (Bool × Bool) := {m | m.1 = false}
    let E := expand Γ fun m => {(m.2, m.2)}
    let ρ : Bool × Bool → Unit := fun _ => ()
    Resolves E (ρ ∘ Prod.fst) (ρ ∘ Prod.snd) ∧ Resolves Γ ρ Prod.fst ∧
      ¬ Resolves E (ρ ∘ Prod.fst) (Prod.fst ∘ Prod.snd) := by
  refine ⟨fun _ _ _ _ _ => rfl, fun m hm m' hm' _ => Eq.trans hm (Eq.symm hm'), fun h => ?_⟩
  exact Bool.noConfusion (h ((false, true), (true, true)) ⟨rfl, rfl⟩ ((false, false), (false, false)) ⟨rfl, rfl⟩ rfl)

end Cascade.Sufficiency.Descent

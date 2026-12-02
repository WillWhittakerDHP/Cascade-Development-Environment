import BookIII.State.Stages
import BookIII.Records.OrderRecord

/-!
# Cascade.Port.E1E2 — the 2March09 adverse cases, tested against Book III's own declarations

Checked against the Book III project.  No `sorry`, no new axiom.

* **E1 case 1.5 (ADVERSE in the evaluation).**  Link warrants are indexed by an opening state:
  links warranted after fire-fighters opened doors say nothing about the route before they
  arrived.  Tested against `Cascade.State.oneStage_of_persist` / `reach_persists` (book §8.6).
  - `fire`: links are only added (forward persistence holds).  The book's repair applies and
    gives a route at one stage; it is the later stage; there is no route at the earlier stage.
    So the repaired statement survives the case, with the hypothesis *forward persistence of
    every link*, and its conclusion cannot be read backwards (`no_backward_transfer`).
  - `fire3`: the stairwell door is opened and closed again (a link that does not persist).
    The hypothesis fails, the spliced route exists, and no stage has it.
* **E2 case 2.4 (presence at a time).**  Debris found at a later look; the storm was earlier.
  Tested against `Cascade.Record.onset_underdetermined` (book §7.4): presence at the storm is
  open; from the look on it is determined.
-/

namespace Cascade.Port.E1E2
open Cascade.State

/-! ## E1 1.5 — links only added -/

/-- Places: `0` basement, `1` head of the stairwell, `2` first floor, `3` outside the front
door.  Stages: `0` before arrival (stairwell door closed), `1` after intervention (stairwell
door and front door opened).  The basement–stairwell link holds at both stages. -/
def fire : Fin 2 → Fin 4 → Fin 4 → Prop :=
  fun c a b => (a = 0 ∧ b = 1) ∨ (c = 1 ∧ ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3)))

/-- Every link persists to the later stage. -/
theorem fire_persists : ∀ s s' a b, s ≤ s' → fire s a b → fire s' a b := by
  rintro s s' a b hss (h | ⟨rfl, h⟩)
  · exact Or.inl h
  · have : s' = 1 := le_antisymm (Fin.le_last _) hss
    exact Or.inr ⟨this, h⟩

/-- With the stage forgotten the basement reaches the front door. -/
theorem fire_spliced : SplicedReach fire 0 3 :=
  ((Relation.ReflTransGen.single ⟨0, Or.inl ⟨rfl, rfl⟩⟩).tail
    ⟨1, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩).tail ⟨1, Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- **Book III §8.6 applies**: there is one stage with the whole route
(`Cascade.State.oneStage_of_persist`). -/
theorem fire_route_at_one_stage : StageReach fire 0 3 :=
  oneStage_of_persist fire_persists fire_spliced

/-- **…and it is not the stage the case asks about.**  Before arrival there is no route from
the basement to the front door. -/
theorem fire_no_route_before_arrival : ¬ Relation.ReflTransGen (fire 0) 0 3 := by
  intro h
  have key : ∀ y, Relation.ReflTransGen (fire 0) 0 y → y = 0 ∨ y = 1 := by
    intro y hy
    induction hy with
    | refl => exact Or.inl rfl
    | tail _ hs ih =>
      rcases hs with ⟨-, rfl⟩ | ⟨h0, -⟩
      · exact Or.inr rfl
      · exact absurd h0 (by decide)
  rcases key 3 h with h' | h' <;> exact absurd h' (by decide)

/-- The route does hold at the later stage (so `fire_route_at_one_stage` is witnessed there). -/
theorem fire_route_after_intervention : Relation.ReflTransGen (fire 1) 0 3 := by
  have h01 : fire 1 0 1 := Or.inl ⟨rfl, rfl⟩
  have h12 : fire 1 1 2 := Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  have h23 : fire 1 2 3 := Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
  exact ((Relation.ReflTransGen.single h01).tail h12).tail h23

/-- **No backward transfer.**  Forward persistence of every link does not carry a route at a
later stage to an earlier stage.  This is the evaluation's adverse reading, stated as a
refutation: the misapplication is not a consequence of anything in §8.6. -/
theorem no_backward_transfer :
    ¬ ∀ (R : Fin 2 → Fin 4 → Fin 4 → Prop), (∀ s s' a b, s ≤ s' → R s a b → R s' a b) →
        ∀ a b, Relation.ReflTransGen (R 1) a b → Relation.ReflTransGen (R 0) a b :=
  fun h => fire_no_route_before_arrival (h fire fire_persists 0 3 fire_route_after_intervention)

/-! ## E1 1.5 — a link that does not persist -/

/-- Three stages: `0` before the resident opens the stairwell door, `1` while it is open,
`2` after it is closed again and the front door has been opened.  The stairwell door link
`1 → 2` holds only at stage `1`; the front door link `2 → 3` only at stage `2`. -/
def fire3 : Fin 3 → Fin 4 → Fin 4 → Prop :=
  fun c a b => (a = 0 ∧ b = 1) ∨ (c = 1 ∧ a = 1 ∧ b = 2) ∨ (c = 2 ∧ a = 2 ∧ b = 3)

/-- The door link does not persist: the hypothesis of `oneStage_of_persist` fails. -/
theorem fire3_not_persistent : ¬ ∀ s s' a b, s ≤ s' → fire3 s a b → fire3 s' a b := by
  intro h
  rcases h 1 2 1 2 (by decide) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1, -⟩
  all_goals exact absurd h1 (by decide)

/-- With the stage forgotten there is a route. -/
theorem fire3_spliced : SplicedReach fire3 0 3 :=
  ((Relation.ReflTransGen.single ⟨0, Or.inl ⟨rfl, rfl⟩⟩).tail
    ⟨1, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩).tail ⟨2, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩

/-- **No stage has the route**: the case's "a link warranted in one opening state contributes
nothing to a route verdict in another". -/
theorem fire3_no_stage : ¬ StageReach fire3 0 3 := by
  rintro ⟨c, h⟩
  have key : ∀ y, Relation.ReflTransGen (fire3 c) 0 y → y = 0 ∨ y = 1 ∨ (c = 1 ∧ y = 2) := by
    intro y hy
    induction hy with
    | refl => exact Or.inl rfl
    | tail _ hs ih =>
      rcases hs with ⟨-, rfl⟩ | ⟨rfl, -, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · rcases ih with h0 | h0 | ⟨h0, -⟩ <;> exact absurd h0 (by decide)
  rcases key 3 h with h' | h' | ⟨-, h'⟩ <;> exact absurd h' (by decide)

/-! ## E2 2.4 — presence at the time of the event -/

open Cascade.Answer Cascade.Record in
/-- Gutter clear at the last look before the storm (time `0`), debris found at the look after
it (time `2`), storm at time `1`: whether the debris was there during the storm is open. -/
theorem debris_at_storm_open :
    Field.Underdetermined (onsets 0 2) (fun o => o ≤ (1 : ℝ)) :=
  onset_underdetermined (by norm_num) (by norm_num)

open Cascade.Answer Cascade.Record in
/-- From the later look on, presence is determined; at or before the last clear look, absence. -/
theorem debris_determined_outside :
    Field.Determined (onsets 0 2) (fun o => o ≤ (3 : ℝ)) True ∧
      Field.Determined (onsets 0 2) (fun o => o ≤ (0 : ℝ)) False :=
  ⟨(onset_determined_true_iff (by norm_num) 3).mpr (by norm_num),
   (onset_determined_false_iff (by norm_num) 0).mpr (le_refl _)⟩

end Cascade.Port.E1E2

section AxiomAudit
open Cascade.Port.E1E2
#print axioms fire_route_at_one_stage
#print axioms fire_no_route_before_arrival
#print axioms no_backward_transfer
#print axioms fire3_not_persistent
#print axioms fire3_no_stage
#print axioms debris_at_storm_open
#print axioms debris_determined_outside
end AxiomAudit

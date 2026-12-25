import CascadeMemory.Histories.Equivalence.SamePresent
import CascadeMemory.Inquiry.Menus.Examples.FaultLog

/-!
# Choosing before a step or at it

A part that makes an internal choice at a step has exactly the failures of the parts that made the choice before it, if
the options enable the same labels at that step (`failures_eq_iUnion`).

In `Examples.ArmedPair.early_late` the failures are equal, no option chosen early serves every request, and for every
request some option serves it.
-/

set_option autoImplicit false

namespace Cascade.Histories.Equivalence

open Dynamics.Runs
open Dynamics.Bisimulation (LTS)

theorem failures_eq_iUnion {X L ι : Type} [Nonempty ι] {S : LTS X L} {l : X} {e : ι → X}
    (hl : ∀ a y, S.step a l y ↔ ∃ i, S.step a (e i) y)
    (he : ∀ i j a y, S.step a (e i) y → ∃ y', S.step a (e j) y') : Failures S l = ⋃ i, Failures S (e i) := by
  ext ⟨w, R⟩
  simp only [Failures, Set.mem_ofPred_eq, Set.mem_iUnion]
  cases w with
  | nil =>
    simp only [Run.nil_iff, exists_eq_left', Refuses, hl]
    refine ⟨fun h => ⟨Classical.arbitrary ι, fun a ha y hs => h a ha y ⟨_, hs⟩⟩, ?_⟩
    rintro ⟨i, h⟩ a ha y ⟨j, hs⟩
    obtain ⟨y', hs'⟩ := he j i a y hs
    exact h a ha y' hs'
  | cons a w => simp only [Run.cons_iff, hl]; grind

namespace Examples.ArmedPair

open Inquiry.Menus.Examples.FaultLog (Fault replS)

/-- `committed r`: the pair of faults other than `r` is armed.  `late`: no pair is armed yet.  `asked q r`: `q` was
requested and the pair without `r` is armed.  `answered r`: the response was given. -/
inductive Cond
  | committed (r : Fault) | late | asked (q r : Fault) | answered (r : Fault) | done

/-- The response is `true` for a reading of the requested channel and `false` for "unavailable".  `pair r` is a port
that reads the armed pair after the response. -/
inductive Label
  | request (q : Fault) | response (available : Bool) | pair (r : Fault)

inductive Step : Label → Cond → Cond → Prop
  | early (q r) : Step (.request q) (.committed r) (.asked q r)
  | late (q r) : Step (.request q) .late (.asked q r)
  | respond (q r) (b : Bool) (h : b = true ↔ q ∈ replS r) : Step (.response b) (.asked q r) (.answered r)
  | read (r) : Step (.pair r) (.answered r) .done

theorem early_late :
    Failures ⟨Step⟩ .late = ⋃ r, Failures ⟨Step⟩ (.committed r) ∧
      (¬ ∃ r, ∀ q, q ∈ replS r) ∧ ∀ q, ∃ r, q ∈ replS r := by
  have : Nonempty Fault := ⟨.A⟩
  refine ⟨failures_eq_iUnion (fun a y => ⟨?_, ?_⟩) ?_, fun ⟨r, h⟩ => h r rfl, fun q => ?_⟩
  · rintro ⟨⟩; exact ⟨_, .early _ _⟩
  · rintro ⟨r, ⟨⟩⟩; exact .late _ _
  · rintro i j _ _ ⟨⟩; exact ⟨_, .early _ _⟩
  · cases q
    exacts [⟨.B, by simp [replS]⟩, ⟨.A, by simp [replS]⟩, ⟨.A, by simp [replS]⟩]

end Examples.ArmedPair

end Cascade.Histories.Equivalence

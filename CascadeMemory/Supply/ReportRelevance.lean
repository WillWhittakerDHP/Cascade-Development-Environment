import Cascade.Support
import Mathlib.Data.Fintype.Pi

/-!
# Reports that matter to a question

`Frame.Matters` compares accepting a report with rejecting it.

* A report that repeats an admitted premise can matter although neither copy is essential (`matters_not_essential`).
* Two reports, neither of which matters, can matter when read as one (`matters_jointly`): each says that one of two
  coordinates is true, and the question is whether the coordinates differ.
* A report whose acceptance empties a nonempty family matters to every question (`matters_of_accepted_eq_empty`).
* A report can matter while the recorded question and both readings stay underdetermined (`matters_same_verdict`).
* Renaming the answers one to one does not change which reports matter (`matters_comp_iff`).
* Two frames in which one report matters to the same ones of two questions can settle a question oppositely
  (`matters_not_answers`).
-/

set_option autoImplicit false

namespace Cascade.Supply
open Cascade.Answer Cascade.Support

theorem matters_not_essential :
    let prem : Bool → Bool → Prop := fun _ m => m = true
    let F : Frame Bool Bool := ⟨fam Set.univ prem {true}, []⟩
    F.Matters prem false id ∧ Excludes Set.univ prem id {false} Set.univ ∧
      ∀ p, ¬ Essential Set.univ prem id {false} Set.univ p := by
  refine ⟨(report_matters_iff _ _ _ _).2 fun h => ?_, fun m hm => ?_, fun p hp => hp.2.2 fun m hm => ?_⟩
  · have ht : true ∈ Field (Frame.accepted ⟨fam Set.univ (fun _ m : Bool => m = true) {true}, []⟩
        (fun _ m : Bool => m = true) false) id := ⟨true, ⟨⟨trivial, fun _ _ => rfl⟩, rfl⟩, rfl⟩
    rw [h] at ht
    obtain ⟨m, hm, -⟩ := ht
    exact hm.2 (hm.1.2 true rfl)
  · simp [show m = true from hm.2 true trivial]
  · simp [show m = true from hm.2 (!p) ⟨trivial, by simp⟩]

theorem matters_jointly :
    let F : Frame (Bool → Bool) Bool := ⟨Set.univ, []⟩
    let q : (Bool → Bool) → Bool := fun m => xor (m false) (m true)
    (∀ r, ¬ F.Matters (fun r m => m r = true) r q) ∧ F.Matters (fun _ m => ∀ r, m r = true) true q := by
  simp only [report_matters_iff, ne_eq, not_not, Field, Frame.accepted, Frame.rejected, Family.restrict, Set.ext_iff,
    Set.mem_image, Set.mem_ofPred_eq, Set.mem_univ, true_and]
  decide

theorem matters_of_accepted_eq_empty {M A R : Type} {F : Frame M R} {c : R → M → Prop} {r : R} (hne : F.fam.Nonempty)
    (h : F.accepted c r = ∅) (q : M → A) : F.Matters c r q :=
  .inl fun e => hne.ne_empty (Field.eq_empty_iff.1 (e.symm.trans (Field.eq_empty_iff.2 h)))

theorem matters_same_verdict :
    let F : Frame (Fin 4) Unit := ⟨Set.univ, []⟩
    let c : Unit → Fin 4 → Prop := fun _ m => m < 2
    F.Matters c () id ∧ Field.Underdetermined (F.record ()).fam id ∧ Field.Underdetermined (F.accepted c ()) id ∧
      Field.Underdetermined (F.rejected c ()) id := by
  refine ⟨(report_matters_iff _ _ _ _).2 fun h => ?_, ⟨0, trivial, 1, trivial, by decide⟩,
    ⟨0, ⟨trivial, by decide⟩, 1, ⟨trivial, by decide⟩, by decide⟩,
    ⟨2, ⟨trivial, by decide⟩, 3, ⟨trivial, by decide⟩, by decide⟩⟩
  rw [Field.id_eq, Field.id_eq] at h
  exact (h.subset (show (0 : Fin 4) ∈ _ from ⟨trivial, by decide⟩)).2 (by decide)

theorem matters_comp_iff {M A B R : Type} (F : Frame M R) (c : R → M → Prop) (r : R) (q : M → A) {e : A → B}
    (he : Function.Injective e) : F.Matters c r (e ∘ q) ↔ F.Matters c r q := by
  simp only [report_matters_iff, Field, Set.image_comp, ne_eq, he.image_injective.eq_iff]

theorem matters_not_answers (b : Bool) :
    let F : Frame (Bool × Bool) Unit := ⟨{m | m.1 = b}, []⟩
    let c : Unit → Bool × Bool → Prop := fun _ m => m.2 = true
    ¬ F.Matters c () Prod.fst ∧ F.Matters c () Prod.snd ∧ Field.Determined F.fam Prod.fst b := by
  refine ⟨report_immaterial _ _ _ (a := b) ⟨⟨(b, true), rfl, rfl⟩, fun _ h => h.1⟩
    ⟨⟨(b, false), rfl, by simp⟩, fun _ h => h.1⟩, (report_matters_iff _ _ _ _).2 fun h => ?_,
    ⟨(b, true), rfl⟩, fun _ h => h⟩
  obtain ⟨m, hm, e⟩ := h.subset ⟨(b, true), ⟨rfl, rfl⟩, rfl⟩
  exact hm.2 e

end Cascade.Supply

import CascadeMemory.Inquiry.Revision.CorrectionOnFamilies
import CascadeMemory.Inquiry.Revision.Redesignation

/-!
# Revising what a report constrains

Re-attributing a report to another bearer is a correction of its content (`fam_redesignate`).  A conclusion that some
of the other active entries determine stays determined under any correction of the report, provided that the corrected
family is nonempty (`determined_correct`).

Suppose that the law and every other report constrain each bearer separately, `claims r b` being what report `r` says
of bearer `b`, and that the corrected report constrains one bearer only.  Then a question that does not depend on this
bearer has the answer it has with the report deleted, if some trajectory of this bearer satisfies its law, its other
reports and the corrected one; otherwise it has none (`field_correct_of_separate`).

`revised_reach_limits` has two valves, each open or not.  Entry `0` says that the first is open, and an entry `J` does
not determine whether it is.  Moved to the second valve, entry `0` leaves no case if `J` says that the second is
closed, and still determines that the first is open if `J` says that it is when the second is.  Corrected to say that
the first is closed, with `J` saying nothing, it determines that.

If a bearer's log is complete on the dates `Cov`, whether the bearer was closed at a date without a report is settled
exactly when that date is in `Cov` (`field_logged`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision

open Cascade.Answer

theorem determined_correct {M R A : Type} [DecidableEq R] (I : Inquiry M R) {r : R} {S : Set R} (hS : S ⊆ I.active)
    (hr : r ∉ S) {q : M → A} {a : A} (h : Field.Determined (Support.fam I.base I.content S) q a) {c : M → Prop}
    (hne : (I.correct r c).fam.Nonempty) : Field.Determined (I.correct r c).fam q a :=
  ⟨hne, fun m hm => h.2 m ⟨hm.1, fun p hp => by
    simpa [Inquiry.correct, Function.update_of_ne (ne_of_mem_of_not_mem hp hr)] using hm.2 p (hS hp)⟩⟩

open Redesignation in
theorem fam_redesignate {α R : Type} [DecidableEq R] (Adm : (Bearer → α) → Prop) (content : R → α → Prop)
    (att : R → Bearer) (r : R) (b : Bearer) (rests : R → R → Prop) :
    {h | Fam Adm content (Function.update att r b) everyReport h} =
      ((⟨{h | Adm h}, fun r h => content r (h (att r)), rests, .univ⟩ : Inquiry _ R).correct r
        fun h => content r (h b)).fam := by
  ext h
  refine and_congr_right fun _ => forall_congr' fun p => imp_congr_right fun _ => ?_
  by_cases e : p = r
  · subst e; simp [Inquiry.correct]
  · simp [Inquiry.correct, e]

theorem field_correct_of_separate {B R A : Type} [DecidableEq B] [DecidableEq R] {X : B → Type} (L : ∀ b, Set (X b))
    (claims : R → ∀ b, Set (X b)) (rests : R → R → Prop) {E : Set R} {r : R} (hr : r ∈ E) (b : B) (C : Set (X b))
    {q : (∀ b, X b) → A} (hq : ∀ h x, q (Function.update h b x) = q h) :
    let I : Inquiry (∀ b, X b) R := ⟨Set.univ.pi L, fun r h => h ∈ Set.univ.pi (claims r), rests, E⟩
    Field (I.correct r fun h => h b ∈ C).fam q =
      {a ∈ Field { I with active := E \ {r} }.fam q | ∃ x ∈ L b, x ∈ C ∧ ∀ p ∈ E \ {r}, x ∈ claims p b} := by
  intro I
  rw [fam_correct I hr]
  ext a
  constructor
  · rintro ⟨h, ⟨hd, hc⟩, rfl⟩
    exact ⟨⟨h, hd, rfl⟩, h b, hd.1 b trivial, hc, fun p hp => hd.2 p hp b trivial⟩
  · rintro ⟨⟨h, hd, rfl⟩, x, hL, hC, hx⟩
    refine ⟨Function.update h b x, ⟨⟨fun b' _ => ?_, fun p hp b' _ => ?_⟩, by simpa using hC⟩, hq h x⟩ <;>
      obtain rfl | e := eq_or_ne b' b
    · simpa using hL
    · simpa [e] using hd.1 b' trivial
    · simpa using hx p hp
    · simpa [e] using hd.2 p hp b' trivial

theorem revised_reach_limits :
    let I (J : Bool × Bool → Prop) : Inquiry (Bool × Bool) (Fin 2) :=
      ⟨.univ, ![fun m => m.1 = true, J], fun _ _ => False, .univ⟩
    let without (J : Bool × Bool → Prop) := Field { I J with active := .univ \ {0} }.fam Prod.fst
    let moved (J : Bool × Bool → Prop) := ((I J).correct 0 fun m => m.2 = true).fam
    (without (fun m => m.2 = false) = .univ ∧ moved (fun m => m.2 = false) = ∅) ∧
      (without (fun m => m.2 = true → m.1 = true) = .univ ∧
        Field (moved fun m => m.2 = true → m.1 = true) Prod.fst = {true}) ∧
      without (fun _ => True) = .univ ∧
        Field ((I fun _ => True).correct 0 fun m => m.1 = false).fam Prod.fst = {false} := by
  intro I without moved
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> ext a <;>
    simp [without, moved, I, Answer.Field, Inquiry.fam, Support.fam, Inquiry.correct, Fin.forall_fin_two]

section Logs
variable {T : Type}

/-- The sets of dates at which a bearer may have been closed, when its log reports it closed at the dates `A` and is
complete on `Cov`: what it holds of `Cov` is reported. -/
def logged (A Cov : Set T) : Set (Set T) := {h | A ⊆ h ∧ h ∩ Cov ⊆ A}

theorem field_logged {A : Set T} (Cov : Set T) {t : T} (ht : t ∉ A) :
    Field (logged A Cov) (t ∈ ·) = {p | p → t ∉ Cov} := by
  ext p
  constructor
  · rintro ⟨h, hh, rfl⟩ hp hc; exact ht (hh.2 ⟨hp, hc⟩)
  · intro hp
    refine ⟨A ∪ {u | u = t ∧ p}, ⟨Set.subset_union_left, ?_⟩, by simp [ht]⟩
    rintro u ⟨hu | ⟨rfl, h⟩, hc⟩
    exacts [hu, absurd hc (hp h)]

end Logs

end Cascade.Inquiry.Revision

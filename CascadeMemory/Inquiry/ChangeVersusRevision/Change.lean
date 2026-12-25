import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Prod
import Mathlib.Tactic
import CascadeMemory.Observation.Filtering.SetMembership

/-!
# Change of the subject and revision of the grounds

A present attribution is a set `A` of possible conditions of the subject.

* `revise A φ = A ∩ φ`: the accepted grounds also include `φ`, and the subject is as it was.  This is AGM expansion,
  which is also revision when `φ` is consistent with `A`.
* `update τ A φ = exImg τ A ∩ φ`: the subject has undergone a change admitted by the law `τ`, and its new condition
  satisfies `φ`.  It acts on each condition of `A` separately (`update_iUnion` in `LawExplanations.lean`), which for two
  attributions is postulate U8 of Katsuno and Mendelzon (1991), as reported by SRC-0158 (Friedman and Halpern, JAIR 10,
  1999, p. 129).

The two agree for every attribution and description exactly when the law is the identity (`update_eq_revise_iff`).  An
attribution `B` comes from `A` by revision iff `B ⊆ A` (`revision_explains_iff`), and by a change under `τ` iff every
condition in `B` is reachable from `A` (`change_explains_iff`).

On two-time histories, update is conditioning on dated grounds followed by projection to the later time
(`update_eq_present`).  Theorem 6.2 of SRC-0158 (p. 142) also obtains update by conditioning over runs, from a prior
plausibility tied to a distance; `Cascade.Inquiry.ChangeVersusRevision.update_eq_present` has an arbitrary law and no
plausibility order, and does not state that theorem.  Grounds about the earlier and the later time commute
(`dated_past_then_present`).

`Examples.BookTable`, the book and the magazine of Winslett and of Katsuno and Mendelzon, starts from "exactly one of
book, magazine is on the table" and takes in "the book is on the table". As a revision this makes the magazine absent
(`revise_eq`); as a change in which only the book may have moved it leaves the magazine open (`update_eq`). The
narrowing to "book on, magazine off" can come about in both ways (`both_explain`), "both on the table" only by change
(`only_change_explains`). The description read as about the earlier or the later condition gives different results
(`undated_order`). Two history attributions with the same present differ in the present effect of a ground about the
earlier time (`present_forgets_past`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.ChangeVersusRevision

variable {W : Type}

/- `exImg τ A` is the set of conditions reachable from a possible condition in `A` under the supplied change
law `τ`. -/
open _root_.Organization.Incidence (exImg)

/-- The accepted grounds also include `φ`; the subject is unchanged. -/
def revise (A φ : Set W) : Set W := A ∩ φ

/-- Update: the subject changed under `τ`, and its new condition satisfies `φ`. -/
def update (τ : W → W → Prop) (A φ : Set W) : Set W := exImg τ A ∩ φ

theorem update_eq_revise_iff (τ : W → W → Prop) :
    (∀ A φ : Set W, update τ A φ = revise A φ) ↔ ∀ w w', τ w w' ↔ w = w' := by
  constructor
  · intro h w w'
    have := congrArg (fun S => w' ∈ S) (h {w} Set.univ)
    simp only [update, revise, exImg, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Set.mem_univ, and_true, exists_eq_left] at this
    rw [this]
    exact eq_comm
  · intro h A φ
    ext w'
    simp only [update, revise, exImg, Set.mem_inter_iff, Set.mem_ofPred_eq, h]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hφ⟩; exact ⟨hw, hφ⟩
    · rintro ⟨hw, hφ⟩; exact ⟨⟨w', hw, rfl⟩, hφ⟩

theorem revision_explains_iff (A B : Set W) : (∃ φ, revise A φ = B) ↔ B ⊆ A := by
  constructor
  · rintro ⟨φ, rfl⟩; exact Set.inter_subset_left
  · intro h; exact ⟨B, Set.inter_eq_right.mpr h⟩

theorem change_explains_iff (τ : W → W → Prop) (A B : Set W) :
    (∃ φ, update τ A φ = B) ↔ B ⊆ exImg τ A := by
  constructor
  · rintro ⟨φ, rfl⟩; exact Set.inter_subset_left
  · intro h; exact ⟨B, Set.inter_eq_right.mpr h⟩

/-! ## Change as conditioning on a dated history

A two-time history is a pair `(before, after)`.  The law becomes a set of histories; a ground about
one time is a set of histories constraining that coordinate; the present attribution is the
projection to `after`, which hides the past. -/

/-- Histories admitted by the law. -/
def lawful (τ : W → W → Prop) : Set (W × W) := {h | τ h.1 h.2}

/-- A ground dated at the earlier time. -/
def before (A : Set W) : Set (W × W) := {h | h.1 ∈ A}

/-- A ground dated at the later time. -/
def after (φ : Set W) : Set (W × W) := {h | h.2 ∈ φ}

/-- The present attribution of a history attribution: the past is hidden. -/
def present (H : Set (W × W)) : Set W := Prod.snd '' H

/-- The possible predecessors of `w'` under the law `τ`. -/
def pred (τ : W → W → Prop) (w' : W) : Set W := {w | τ w w'}

theorem constant_on_iff (S ψ : Set W) :
    (S ⊆ ψ ∨ S ∩ ψ = ∅) ↔ ∀ w ∈ S, ∀ v ∈ S, (w ∈ ψ ↔ v ∈ ψ) := by
  constructor
  · rintro (h | h) w hw v hv
    · exact ⟨fun _ => h hv, fun _ => h hw⟩
    · have hn := Set.eq_empty_iff_forall_notMem.mp h
      exact ⟨fun hwψ => absurd ⟨hw, hwψ⟩ (hn w), fun hvψ => absurd ⟨hv, hvψ⟩ (hn v)⟩
  · intro h
    by_cases hex : ∃ w ∈ S, w ∈ ψ
    · obtain ⟨w, hw, hwψ⟩ := hex
      exact Or.inl fun v hv => (h w hw v hv).mp hwψ
    · simp only [not_exists, not_and] at hex
      exact Or.inr (Set.eq_empty_iff_forall_notMem.mpr fun v hv => hex v hv.1 hv.2)

theorem update_eq_present (τ : W → W → Prop) (A φ : Set W) :
    update τ A φ = present (lawful τ ∩ before A ∩ after φ) := by
  ext w'
  simp only [update, exImg, present, lawful, before, after, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_image, Prod.exists]
  constructor
  · rintro ⟨⟨w, hw, ht⟩, hφ⟩; exact ⟨w, w', ⟨⟨ht, hw⟩, hφ⟩, rfl⟩
  · rintro ⟨w, w'', ⟨⟨ht, hw⟩, hφ⟩, rfl⟩; exact ⟨⟨w, hw, ht⟩, hφ⟩

theorem dated_past_then_present (τ : W → W → Prop) (A ψ φ : Set W) :
    present (lawful τ ∩ before A ∩ after φ ∩ before ψ) = update τ (revise A ψ) φ ∧
      present (lawful τ ∩ before A ∩ before ψ ∩ after φ) = update τ (revise A ψ) φ := by
  have e : ∀ X : Set (W × W), lawful τ ∩ before (A ∩ ψ) ∩ after φ = X →
      present X = update τ (revise A ψ) φ := by
    rintro X rfl; rw [update_eq_present]; rfl
  constructor <;> apply e <;> ext h <;>
    simp only [lawful, before, after, Set.mem_inter_iff, Set.mem_ofPred_eq] <;> tauto

/-! ## The book and the magazine -/

namespace Examples.BookTable

/-- `(book on table, magazine on table)`. -/
abbrev C := Bool × Bool

/-- Exactly one of them is on the table. -/
def A : Set C := {w | w.1 ≠ w.2}

/-- The book is on the table.  (Reducible, so that membership in it is decided by instance.) -/
abbrev bookOn : Set C := {w | w.1 = true}

/-- Only the book may have moved. -/
def onlyBook (w w' : C) : Prop := w'.2 = w.2

theorem revise_eq : revise A bookOn = {(true, false)} := by
  ext ⟨b, m⟩; cases b <;> cases m <;> simp [revise, A, bookOn]

theorem update_eq : update onlyBook A bookOn = {(true, false), (true, true)} := by
  ext ⟨b, m⟩
  cases b <;> cases m <;>
    simp [update, exImg, A, bookOn, onlyBook, Prod.exists, Bool.exists_bool]

theorem both_explain :
    (∃ φ, revise A φ = {(true, false)}) ∧ (∃ φ, update onlyBook A φ = {(true, false)}) := by
  refine ⟨(revision_explains_iff _ _).mpr ?_, (change_explains_iff _ _ _).mpr ?_⟩
  · intro w hw; rw [Set.mem_singleton_iff] at hw; subst hw; simp [A]
  · intro w hw; rw [Set.mem_singleton_iff] at hw; subst hw
    exact ⟨(true, false), by simp [A], rfl⟩

theorem only_change_explains :
    ¬ (∃ φ, revise A φ = {(true, true)}) ∧ (∃ φ, update onlyBook A φ = {(true, true)}) := by
  refine ⟨fun h => ?_, (change_explains_iff _ _ _).mpr ?_⟩
  · have := (revision_explains_iff _ _).mp h (Set.mem_singleton _)
    simp [A] at this
  · intro w hw; rw [Set.mem_singleton_iff] at hw; subst hw
    exact ⟨(false, true), by simp [A], rfl⟩

theorem undated_order : update onlyBook (revise A bookOn) Set.univ ≠ update onlyBook A bookOn := by
  intro h
  have h1 : ((true, true) : C) ∈ update onlyBook A bookOn := by rw [update_eq]; simp
  rw [← h] at h1
  simp [update, exImg, revise, A, bookOn, onlyBook, Prod.exists] at h1

/-- The history attribution after the change, with everything dated. -/
def H₁ : Set (C × C) := lawful onlyBook ∩ before A ∩ after bookOn

/-- A history attribution with the same present, in which nothing changed. -/
def H₂ : Set (C × C) := lawful (fun w w' => w = w') ∩ before (update onlyBook A bookOn)

theorem same_present : present H₁ = present H₂ := by
  rw [H₁, ← update_eq_present, H₂, present]
  ext w; simp [lawful, before]

theorem present_forgets_past :
    present (H₁ ∩ before bookOn) = {(true, false)} ∧
      present (H₂ ∩ before bookOn) = {(true, false), (true, true)} := by
  rw [H₂, update_eq]
  constructor <;> ext ⟨b, m⟩ <;> cases b <;> cases m <;>
    simp [H₁, present, lawful, before, after, A, bookOn, onlyBook, Prod.exists]

end Examples.BookTable

end Cascade.Inquiry.ChangeVersusRevision

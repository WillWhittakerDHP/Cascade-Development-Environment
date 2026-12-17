import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Prod
import Mathlib.Tactic
import COMMISSIONS.«B3-A06».observability.Filter

/-!
# B3-A13 · Change of the subject versus revision of the grounds

Nothing here is adopted.  Provisional Phase A research; imports Mathlib only.

The commission asks how a revision of accepted descriptions differs from a change in the subject
itself.  A10 (`Bitemporal.lean`) separated "it changed" from "we were wrong" by a second time index
over two Boolean valid times.  This module isolates the same distinction at the level of a *present
attribution* — a set `A` of possible conditions of the subject — and connects it to the
Katsuno–Mendelzon (1991) distinction between belief **revision** (new information about an unchanged
world) and belief **update** (information that the world has changed).

* `revise A φ = A ∩ φ` — the accepted grounds now also include `φ`; the subject is as it was.
* `update τ A φ = post τ A ∩ φ` — the subject has undergone a change admitted by the supplied law
  `τ`, and its new condition satisfies `φ`.

## What is proved

* **Update is pointwise** (`update_union`, Katsuno–Mendelzon's U8).  So is `revise` as defined
  here: intersection is AGM *expansion*, the consistent case of revision.  Revision proper differs
  from update only when the new ground is inconsistent with `A`; that case is not modelled (see the
  critique's `reviseFB_not_pointwise`).  Within this module, revision and update differ only through
  the law.
* **The two coincide exactly for the identity law** (`update_eq_revise_iff`).
* **The book and the magazine** (Winslett; Katsuno–Mendelzon): "exactly one of book, magazine is on
  the table"; then "the book is on the table".  Read as revision, the magazine is inferred absent
  (`Table.revise_eq`).  Read as a change in which only the book may have moved, the magazine is
  undetermined (`Table.update_eq`).  The *same* present attribution and the *same* new description
  give different attributions according to whether the subject or the grounds changed.  The
  inference comes from the correlation *inside* each possible condition (book ≠ magazine) together
  with the law, which moves conditions under update and leaves them in place under revision.
* **Present attributions underdetermine which happened** (`revision_explains_iff`,
  `change_explains_iff`, `Table.both_explain`, `Table.only_change_explains`).
* **Change is conditioning on a dated history, followed by hiding the past**
  (`update_eq_present`).  On two-time histories, a ground about the earlier time and a ground about
  the later time are both intersections, so they commute (`dated_past_then_present`), while the
  same undated description read as about the earlier or the later condition gives different results
  (`Table.undated_order`).  An undated ground is ambiguous about its valid time.  Consistent dated
  admissions commute; conflicting dated grounds under a recency policy do not (A10's "we were wrong",
  critique `dated_conflict_order_dependent`), so this module covers admission, not correction.
* **The present attribution forgets what a later revision of the past needs**
  (`Table.present_forgets_past`): two history attributions with the same present projection respond
  differently when a ground about the earlier time is accepted.  The rival uses a different law; the
  exact statement with the law fixed is the critique's `present_sufficient_iff`: the present
  determines every later revision of the past iff the law is backward-deterministic.

Precedent.  `update_eq_present` is the two-time, possibilistic case of Friedman and Halpern's
treatment of revision and update as conditioning over runs (JAIR 1999).

Scope.  Possibility sets only, one supplied law, two times.  Plausibility orderings (AGM/KM
faithful assignments), longer histories and laws that themselves come under revision are not
modelled.
-/

set_option autoImplicit false

namespace B3A13.Change

variable {W : Type}

/- `post τ A` — the conditions reachable from a possible condition in `A` under the supplied change
law `τ` — is B3-A06's successor family `B3A06.Filter.post`. -/
open B3A06.Filter (post)

/-- Revision: the grounds now also include `φ`; the subject is unchanged. -/
def revise (A φ : Set W) : Set W := A ∩ φ

/-- Update: the subject changed under `τ`, and its new condition satisfies `φ`. -/
def update (τ : W → W → Prop) (A φ : Set W) : Set W := post τ A ∩ φ

theorem revise_sub (A φ : Set W) : revise A φ ⊆ A := Set.inter_subset_left

/-- **Update is pointwise** (Katsuno–Mendelzon U8). -/
theorem update_union (τ : W → W → Prop) (A B φ : Set W) :
    update τ (A ∪ B) φ = update τ A φ ∪ update τ B φ := by
  ext w'
  simp only [update, post, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨w, hw | hw, ht⟩, hφ⟩
    · exact Or.inl ⟨⟨w, hw, ht⟩, hφ⟩
    · exact Or.inr ⟨⟨w, hw, ht⟩, hφ⟩
  · rintro (⟨⟨w, hw, ht⟩, hφ⟩ | ⟨⟨w, hw, ht⟩, hφ⟩)
    · exact ⟨⟨w, Or.inl hw, ht⟩, hφ⟩
    · exact ⟨⟨w, Or.inr hw, ht⟩, hφ⟩

/-- Update by the identity law is revision. -/
theorem revise_eq_update_id (A φ : Set W) : revise A φ = update (fun w w' => w = w') A φ := by
  ext w'
  simp [revise, update, post]

/-- **Update and revision agree for every attribution and every description exactly when the law
admits no change.** -/
theorem update_eq_revise_iff (τ : W → W → Prop) :
    (∀ A φ : Set W, update τ A φ = revise A φ) ↔ ∀ w w', τ w w' ↔ w = w' := by
  constructor
  · intro h w w'
    have := congrArg (fun S => w' ∈ S) (h {w} Set.univ)
    simp only [update, revise, post, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Set.mem_univ, and_true, exists_eq_left] at this
    rw [this]
    exact eq_comm
  · intro h A φ
    ext w'
    simp only [update, revise, post, Set.mem_inter_iff, Set.mem_ofPred_eq, h]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hφ⟩; exact ⟨hw, hφ⟩
    · rintro ⟨hw, hφ⟩; exact ⟨⟨w', hw, rfl⟩, hφ⟩

/-- **When can a new attribution `B` be explained as a revision of `A`?**  Exactly when it narrows
`A`. -/
theorem revision_explains_iff (A B : Set W) : (∃ φ, revise A φ = B) ↔ B ⊆ A := by
  constructor
  · rintro ⟨φ, rfl⟩; exact Set.inter_subset_left
  · intro h; exact ⟨B, Set.inter_eq_right.mpr h⟩

/-- **When can `B` be explained as a change under `τ`?**  Exactly when every condition in `B` is
reachable from `A`. -/
theorem change_explains_iff (τ : W → W → Prop) (A B : Set W) :
    (∃ φ, update τ A φ = B) ↔ B ⊆ post τ A := by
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

/-- The possible predecessors of `w'` under the law `τ`.  (Introduced by RR-15's `Openings.lean`;
kept here beside `lawful`, `before` and `present` so that B027's `HistoryRecords.lean`, which
specializes its reading theorems to this vocabulary, needs only this module.) -/
def pred (τ : W → W → Prop) (w' : W) : Set W := {w | τ w w'}

/-- A ground is constant on a set (wholly contains it or misses it) iff membership agrees
across the set. -/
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

/-- **Update is conditioning on dated grounds, then hiding the past.** -/
theorem update_eq_present (τ : W → W → Prop) (A φ : Set W) :
    update τ A φ = present (lawful τ ∩ before A ∩ after φ) := by
  ext w'
  simp only [update, post, present, lawful, before, after, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_image, Prod.exists]
  constructor
  · rintro ⟨⟨w, hw, ht⟩, hφ⟩; exact ⟨w, w', ⟨⟨ht, hw⟩, hφ⟩, rfl⟩
  · rintro ⟨w, w'', ⟨⟨ht, hw⟩, hφ⟩, rfl⟩; exact ⟨⟨w, hw, ht⟩, hφ⟩

/-- **Dated grounds commute.**  Accepting a ground `ψ` about the earlier time, in either order with
`φ` about the later time, has the present effect of revising the past and then updating. -/
theorem dated_past_then_present (τ : W → W → Prop) (A ψ φ : Set W) :
    present (lawful τ ∩ before A ∩ after φ ∩ before ψ) = update τ (revise A ψ) φ ∧
      present (lawful τ ∩ before A ∩ before ψ ∩ after φ) = update τ (revise A ψ) φ := by
  have e : ∀ X : Set (W × W), lawful τ ∩ before (A ∩ ψ) ∩ after φ = X →
      present X = update τ (revise A ψ) φ := by
    rintro X rfl; rw [update_eq_present]; rfl
  constructor <;> apply e <;> ext h <;>
    simp only [lawful, before, after, Set.mem_inter_iff, Set.mem_ofPred_eq] <;> tauto

/-! ## The book and the magazine -/

namespace Table

/-- `(book on table, magazine on table)`. -/
abbrev C := Bool × Bool

/-- Exactly one of them is on the table. -/
def A : Set C := {w | w.1 ≠ w.2}

/-- The book is on the table.  (Reducible: A011's ranked-run reading of this example decides
membership in it by instance.) -/
abbrev bookOn : Set C := {w | w.1 = true}

/-- Only the book may have moved. -/
def onlyBook (w w' : C) : Prop := w'.2 = w.2

theorem revise_eq : revise A bookOn = {(true, false)} := by
  ext ⟨b, m⟩; cases b <;> cases m <;> simp [revise, A, bookOn]

theorem update_eq : update onlyBook A bookOn = {(true, false), (true, true)} := by
  ext ⟨b, m⟩
  cases b <;> cases m <;>
    simp [update, post, A, bookOn, onlyBook, Prod.exists, Bool.exists_bool]

/-- **Same attribution, same new description, different conclusions about the unmentioned
magazine.** -/
theorem revise_ne_update : revise A bookOn ≠ update onlyBook A bookOn := by
  rw [revise_eq, update_eq]
  intro h
  have : ((true, true) : C) ∈ ({(true, false)} : Set C) := by rw [h]; simp
  simp at this

/-- Revision succeeds inside the old attribution; the update leaves it. -/
theorem update_leaves_A : ¬ update onlyBook A bookOn ⊆ A := by
  rw [update_eq]; intro h
  have := h (Set.mem_insert_of_mem _ rfl)
  simp [A] at this

/-- **Both explanations are available** for the narrowing to "book on, magazine off". -/
theorem both_explain :
    (∃ φ, revise A φ = {(true, false)}) ∧ (∃ φ, update onlyBook A φ = {(true, false)}) := by
  refine ⟨(revision_explains_iff _ _).mpr ?_, (change_explains_iff _ _ _).mpr ?_⟩
  · intro w hw; rw [Set.mem_singleton_iff] at hw; subst hw; simp [A]
  · intro w hw; rw [Set.mem_singleton_iff] at hw; subst hw
    exact ⟨(true, false), by simp [A], rfl⟩

/-- **Only change explains** "both on the table". -/
theorem only_change_explains :
    ¬ (∃ φ, revise A φ = {(true, true)}) ∧ (∃ φ, update onlyBook A φ = {(true, true)}) := by
  refine ⟨fun h => ?_, (change_explains_iff _ _ _).mpr ?_⟩
  · have := (revision_explains_iff _ _).mp h (Set.mem_singleton _)
    simp [A] at this
  · intro w hw; rw [Set.mem_singleton_iff] at hw; subst hw
    exact ⟨(false, true), by simp [A], rfl⟩

/-- **An undated ground is ambiguous about its valid time**: "the book is on the table" read as about
the earlier condition, versus the same description read as about the later condition. -/
theorem undated_order : update onlyBook (revise A bookOn) Set.univ ≠ update onlyBook A bookOn := by
  intro h
  have h1 : ((true, true) : C) ∈ update onlyBook A bookOn := by rw [update_eq]; simp
  rw [← h] at h1
  simp [update, post, revise, A, bookOn, onlyBook, Prod.exists] at h1

/-- The history attribution after the change, with everything dated. -/
def H₁ : Set (C × C) := lawful onlyBook ∩ before A ∩ after bookOn

/-- A rival history attribution with the same present: the present was so all along. -/
def H₂ : Set (C × C) := lawful (fun w w' => w = w') ∩ before (update onlyBook A bookOn)

theorem same_present : present H₁ = present H₂ := by
  rw [H₁, ← update_eq_present, H₂, present]
  ext w; simp [lawful, before]

/-- **The present projection forgets what a later revision of the past needs.**  Accepting "the
book was already on the table before" settles the magazine in one history attribution and not in the
other, although both have the same present. -/
theorem present_forgets_past :
    present (H₁ ∩ before bookOn) = {(true, false)} ∧
      present (H₂ ∩ before bookOn) = {(true, false), (true, true)} := by
  rw [H₂, update_eq]
  constructor <;> ext ⟨b, m⟩ <;> cases b <;> cases m <;>
    simp [H₁, present, lawful, before, after, A, bookOn, onlyBook, Prod.exists]

end Table

end B3A13.Change

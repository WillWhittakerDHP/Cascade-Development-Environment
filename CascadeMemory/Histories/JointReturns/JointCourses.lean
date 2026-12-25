import CascadeMemory.Histories.JointReturns.OrderedCuts

/-!
# The courses of a joint run are pairs of courses of the parts

Along any word the courses of the composition are exactly the pairs of a course of each part, each read at the number
of its own events so far (`follows_sync_iff`).  So two courses, one of each part, along words that agree on the
shared events, lie on one joint course, along any word that joins them (`exists_merge_iff`).

A letter in neither alphabet moves nothing.  If it is allowed in joint words, every two words that agree on the
shared events have a joint word that returns (`exists_return_of_outside`); `joint_return_iff` concerns words over
the two alphabets.
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.OrderedCuts

open Dynamics.Bisimulation (LTS)

variable {X Y L : Type}

/-- `s 0, s 1, …` is a course of presents along `w`: each letter is a step from one to the next. -/
def Follows (S : LTS X L) (w : List L) (s : ℕ → X) : Prop :=
  ∀ i (h : i < w.length), S.step w[i] (s i) (s (i + 1))

theorem follows_cons {S : LTS X L} {a : L} {w : List L} {s : ℕ → X} :
    Follows S (a :: w) s ↔ S.step a (s 0) (s 1) ∧ Follows S w fun i => s (i + 1) :=
  ⟨fun h => ⟨h 0 (by simp), fun i hi => h (i + 1) (by simpa using hi)⟩, fun h i hi => by
    cases i with
    | zero => exact h.1
    | succ i => exact h.2 i (by simpa using hi)⟩

variable (A B : L → Prop) [DecidablePred A] [DecidablePred B]

theorem follows_part_iff {S : LTS X L} {w : List L} {q : ℕ → X} :
    Follows ⟨fun a x y => (A a → S.step a x y) ∧ (¬ A a → y = x)⟩ w q ↔
      ∃ s, Follows S (proj A w) s ∧ ∀ k ≤ w.length, q k = s (proj A (w.take k)).length := by
  induction w generalizing q with
  | nil => exact ⟨fun _ => ⟨q, by simp [Follows], by simp⟩, fun _ => by simp [Follows]⟩
  | cons a w ih =>
    rw [follows_cons, ih]
    by_cases hA : A a
    · simp only [hA, proj_cons_pos A hA, follows_cons, true_implies, not_true_eq_false, false_implies, and_true]
      constructor
      · rintro ⟨h, s, hs, hq⟩
        have h1 : q 1 = s 0 := by simpa using hq 0 (Nat.zero_le _)
        refine ⟨fun i => Nat.casesOn i (q 0) s, ⟨by simpa [← h1] using h, hs⟩, fun k hk => ?_⟩
        cases k with
        | zero => simp
        | succ k => simpa [proj_cons_pos A hA] using hq k (by simpa using hk)
      · rintro ⟨s, ⟨h, hs⟩, hq⟩
        have h0 := hq 0 (Nat.zero_le _)
        have h1 := hq 1 (by simp)
        refine ⟨by simpa [h0, h1, proj_cons_pos A hA] using h, _, hs, fun k hk => ?_⟩
        simpa [proj_cons_pos A hA] using hq (k + 1) (by simpa using hk)
    · simp only [hA, proj_cons_neg A hA, false_implies, not_false_eq_true, true_implies, true_and]
      constructor
      · rintro ⟨h, s, hs, hq⟩
        refine ⟨s, hs, fun k hk => ?_⟩
        cases k with
        | zero => simpa [h] using hq 0 (Nat.zero_le _)
        | succ k => simpa [proj_cons_neg A hA] using hq k (by simpa using hk)
      · rintro ⟨s, hs, hq⟩
        refine ⟨by rw [hq 0 (Nat.zero_le _), hq 1 (by simp)]; simp [proj_cons_neg A hA], s, hs, fun k hk => ?_⟩
        simpa [proj_cons_neg A hA] using hq (k + 1) (by simpa using hk)

theorem follows_sync_iff {S : LTS X L} {T : LTS Y L} {w : List L} {p : ℕ → X × Y} :
    Follows (sync S T A B) w p ↔ ∃ sA sB, Follows S (proj A w) sA ∧ Follows T (proj B w) sB ∧
      ∀ k ≤ w.length, p k = jointState A B sA sB w k := by
  have h : Follows (sync S T A B) w p ↔
      Follows ⟨fun a x y => (A a → S.step a x y) ∧ (¬ A a → y = x)⟩ w (fun k => (p k).1) ∧
      Follows ⟨fun a x y => (B a → T.step a x y) ∧ (¬ B a → y = x)⟩ w fun k => (p k).2 := by
    simp only [Follows, sync, ← forall_and, and_assoc]
  rw [h, follows_part_iff, follows_part_iff]
  constructor
  · rintro ⟨⟨sA, hA, eA⟩, sB, hB, eB⟩
    exact ⟨sA, sB, hA, hB, fun k hk => Prod.ext (eA k hk) (eB k hk)⟩
  · rintro ⟨sA, sB, hA, hB, e⟩
    exact ⟨⟨sA, hA, fun k hk => congrArg Prod.fst (e k hk)⟩, sB, hB, fun k hk => congrArg Prod.snd (e k hk)⟩

theorem exists_return_of_outside {l : L} (hA : ¬ A l) (hB : ¬ B l) {u v : List L} (hu : ∀ a ∈ u, A a)
    (hv : ∀ b ∈ v, B b) (hj : proj B u = proj A v) (sA : ℕ → X) (sB : ℕ → Y) :
    ∃ w, proj A w = u ∧ proj B w = v ∧ ∃ k₁ k₂, k₁ < k₂ ∧ k₂ ≤ w.length ∧
      jointState A B sA sB w k₁ = jointState A B sA sB w k₂ := by
  obtain ⟨w, rfl, rfl⟩ := (exists_merge_iff A B u v hu hv).2 hj
  exact ⟨l :: w, proj_cons_neg A hA w, proj_cons_neg B hB w, 0, 1, one_pos, by simp,
    by simp [jointState, proj_cons_neg, hA, hB]⟩

end Cascade.Histories.JointReturns.OrderedCuts

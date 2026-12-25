import CascadeMemory.Histories.JointReturns.AllSharedLetters
import CascadeMemory.Histories.JointReturns.SimultaneousLetters

/-!
# Making a shared letter private

The shared letter `t` is split in two: in `u` it becomes `some t`, a letter of `A` alone, and in `v` it becomes
`none`, a letter of `B` alone; every other letter `a` becomes `some a`, in the alphabets it was in (`splitA`,
`splitB`, `rename`).  Positions, and so the state sequences, are unchanged.  A cut is consistent afterwards exactly
when its two prefixes agree on the shared letters other than `t` (`consistentCut_split_iff`), so every consistent cut
stays consistent, and a course of cuts before is one afterwards (`JointCourse.split`).  Hence, for words that agree on
their shared letters, a possible return stays possible (`possibleReturn_split`); and a state certain to recur
afterwards, or a return at fixed cuts, was one before (`certainState_of_split`, `identifiedReturn_of_split`).  Certain
return is monotone in neither direction, possible return can be created, and certain state and return at fixed cuts can
be lost (`Examples.SplitLetter.return_created`, `Examples.SplitLetter.returns_lost`).
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.UnavoidableCuts

open OrderedCuts

variable {L X Y : Type} [DecidableEq L] (A B : L → Prop) [DecidablePred A] [DecidablePred B] (t : L)

/-- The first alphabet after the split: `some a` for `a` in `A`. -/
def splitA : Option L → Prop
  | none => False
  | some a => A a

/-- The second alphabet after the split: `none`, the second part's copy of `t`, and `some a` for `a ≠ t` in `B`. -/
def splitB : Option L → Prop
  | none => True
  | some a => B a ∧ a ≠ t

/-- The letters of the second word after the split. -/
def rename (a : L) : Option L := if a = t then none else some a

instance : DecidablePred (splitA A)
  | none => inferInstanceAs (Decidable False)
  | some a => inferInstanceAs (Decidable (A a))

instance : DecidablePred (splitB B t)
  | none => inferInstanceAs (Decidable True)
  | some a => inferInstanceAs (Decidable (B a ∧ a ≠ t))

theorem consistentCut_split_iff {u v : List L} {c : ℕ × ℕ} :
    ConsistentCut (splitA A) (splitB B t) (u.map some) (v.map (rename t)) c ↔
      IsCut u v c ∧ proj (fun a => (A a ∧ B a) ∧ a ≠ t) (u.take c.1) =
        proj (fun a => (A a ∧ B a) ∧ a ≠ t) (v.take c.2) := by
  have hu : ∀ x : List L, proj (fun a => splitA A a ∧ splitB B t a) (x.map some) =
      (proj (fun a => (A a ∧ B a) ∧ a ≠ t) x).map some := fun x => by
    simp only [proj, List.filter_map]
    exact congrArg _ (List.filter_congr fun a _ => by
      simp only [Function.comp, splitA, splitB]
      by_cases ha : A a <;> by_cases hb : B a <;> by_cases e : a = t <;> simp [ha, hb, e])
  have hv : ∀ x : List L, proj (fun a => splitA A a ∧ splitB B t a) (x.map (rename t)) =
      (proj (fun a => (A a ∧ B a) ∧ a ≠ t) x).map some := fun x => by
    induction x with
    | nil => rfl
    | cons a x ih =>
      by_cases h : a = t
      · subst h; simpa [proj, rename, splitA] using ih
      · by_cases h' : A a ∧ B a <;> simp_all [proj, rename, splitA, splitB]
  simp only [ConsistentCut, IsCut, List.length_map, ← List.map_take, hu, hv,
    (List.map_injective_iff.2 (Option.some_injective L)).eq_iff]

variable {A B t} {u v : List L} {c : ℕ × ℕ}

theorem consistentCut_split_of (h : ConsistentCut A B u v c) :
    ConsistentCut (splitA A) (splitB B t) (u.map some) (v.map (rename t)) c := by
  refine (consistentCut_split_iff A B t).2 ⟨h.1, ?_⟩
  have e := congrArg (proj fun a => (A a ∧ B a) ∧ a ≠ t) h.2
  rwa [proj_proj_of_imp _ _ fun _ _ h => h.1, proj_proj_of_imp _ _ fun _ _ h => h.1] at e

theorem JointCourse.split {l : List (ℕ × ℕ)} (h : JointCourse A B u v l) :
    JointCourse (splitA A) (splitB B t) (u.map some) (v.map (rename t)) l :=
  ⟨h.head, by simpa using h.last, h.chain, fun c hc => consistentCut_split_of (h.consistent c hc)⟩

omit [DecidablePred A] [DecidablePred B] in
theorem split_letters (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b) :
    (∀ a ∈ u.map some, splitA A a) ∧ ∀ b ∈ v.map (rename t), splitB B t b := by
  refine ⟨by simpa [splitA] using hu, ?_⟩
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, rename]
  intro a ha; split_ifs with h <;> simp [splitB, h, hv a ha]

variable (sA : ℕ → X) (sB : ℕ → Y) (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
include hu hv

theorem possibleReturn_split (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v)
    (h : PossibleReturn A B u v sA sB) :
    PossibleReturn (splitA A) (splitB B t) (u.map some) (v.map (rename t)) sA sB := by
  obtain ⟨hu', hv'⟩ := split_letters (t := t) hu hv
  have hj' := (consistentCut_split_of (t := t) (c := (u.length, v.length)) ⟨⟨le_rfl, le_rfl⟩, by simpa using hj⟩).2
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at hj'
  obtain ⟨l, hl, hn⟩ := (possibleReturn_iff_courses hu hv sA sB hj).1 h
  exact (possibleReturn_iff_courses hu' hv' sA sB hj').2 ⟨l, hl.split, hn⟩

theorem certainState_of_split
    (h : CertainState (splitA A) (splitB B t) (u.map some) (v.map (rename t)) sA sB) : CertainState A B u v sA sB := by
  obtain ⟨hu', hv'⟩ := split_letters (t := t) hu hv
  obtain ⟨p, hp⟩ := (certainState_iff_courses hu' hv' sA sB).1 h
  exact (certainState_iff_courses hu hv sA sB).2 ⟨p, fun l hl => hp l hl.split⟩

theorem identifiedReturn_of_split
    (h : IdentifiedReturn (splitA A) (splitB B t) (u.map some) (v.map (rename t)) sA sB) :
    IdentifiedReturn A B u v sA sB := by
  obtain ⟨hu', hv'⟩ := split_letters (t := t) hu hv
  obtain ⟨c₁, c₂, hlt, h₁, h₂, eA, eB, hall⟩ := (identifiedReturn_iff_courses hu' hv' sA sB).1 h
  exact (identifiedReturn_iff_courses hu hv sA sB).2 ⟨c₁, c₂, hlt, by simpa [IsCut] using h₁,
    by simpa [IsCut] using h₂, eA, eB, fun l hl => hall l hl.split⟩

end Cascade.Histories.JointReturns.UnavoidableCuts

namespace Cascade.Histories.JointReturns.UnavoidableCuts.Examples.SplitLetter

open OrderedCuts UnavoidableCuts

/-! The letter `true` is shared and the one split; `false` is a letter of `B` alone. -/

def A : Bool → Prop := (· = true)
def B : Bool → Prop := fun _ => True
instance : DecidablePred A := fun x => inferInstanceAs (Decidable (x = true))
instance : DecidablePred B := fun _ => inferInstanceAs (Decidable True)

theorem merges_split_one : merges (splitA A) (splitB B true) 2 [some true] [none] =
    [[some true, none], [none, some true]] := by decide

theorem return_created :
    ¬ PossibleReturn A B [true] [true] (fun _ => 0) id ∧
      CertainReturn (splitA A) (splitB B true) ([true].map some) ([true].map (rename true)) (fun _ => 0) id := by
  refine ⟨fun h => ?_, fun w hw => ?_⟩
  · obtain ⟨k₁, k₂, h12, -, -, e⟩ := ((grades_tfae_of_all_shared A B (u := [true]) (v := [true])
      (by decide) (by decide) rfl
      (fun _ => 0) id).out 1 5).1 h
    exact h12.ne e
  · have hw : w ∈ [[some true, none], [none, some true]] := by
      rw [← merges_split_one]; exact (realizes_iff_mem_merges _ _).1 hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨0, 1, by decide, by decide, by decide⟩
    · exact ⟨1, 2, by decide, by decide, by decide⟩

theorem merges_lost : ∀ w ∈ merges A B 4 [true] [false, false, true], w = [false, false, true] := by decide

theorem returns_lost :
    IdentifiedReturn A B [true] [false, false, true] id (fun j => [0, 1, 0, 2].getD j 0) ∧
      ¬ CertainReturn (splitA A) (splitB B true) ([true].map some) ([false, false, true].map (rename true)) id
        (fun j => [0, 1, 0, 2].getD j 0) := by
  refine ⟨⟨(0, 0), (0, 2), Prod.lt_iff.2 (.inr ⟨le_rfl, by decide⟩), ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    rfl, rfl, fun w hw => ?_⟩, fun h => ?_⟩
  · obtain rfl := merges_lost w ((realizes_iff_mem_merges _ _).1 hw)
    exact ⟨⟨0, by decide, by decide, by decide⟩, ⟨2, by decide, by decide, by decide⟩⟩
  · obtain ⟨k₁, k₂, h12, hk, e⟩ := h [some false, some true, some false, none] ⟨by decide, by decide, by decide⟩
    have r : ∀ k₂ < 5, ∀ k₁ < k₂, jointState (splitA A) (splitB B true) id (fun j => [0, 1, 0, 2].getD j 0)
        [some false, some true, some false, none] k₁ ≠ jointState (splitA A) (splitB B true) id
        (fun j => [0, 1, 0, 2].getD j 0) [some false, some true, some false, none] k₂ := by decide
    exact r k₂ (by simp at hk; omega) k₁ h12 e

end Cascade.Histories.JointReturns.UnavoidableCuts.Examples.SplitLetter

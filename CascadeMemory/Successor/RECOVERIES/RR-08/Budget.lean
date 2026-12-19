import Cascade.Excursion
import Mathlib.Tactic

/-! A retrospective graph comparison prompted by First Draft D3 and D5.
    The projection has two disjoint sheets. Short walks each have a single lift,
    but lifts for overlapping windows can live on different sheets. -/
namespace FirstDraftRecovery.Budget
open Cascade.Excursion

def line {m : Nat} (x y : Fin m) : Prop := y.val = x.val + 1

theorem line_steps {m k : Nat} {x y : Fin m} :
    Steps line k x y ↔ y.val = x.val + k := by
  induction k generalizing x with
  | zero =>
    constructor
    · intro w; cases w; rfl
    · intro h
      have e : x = y := Fin.ext (by omega)
      subst y; exact .nil _
  | succ k ih =>
    constructor
    · intro w
      cases w with
      | cons h t =>
        obtain d := ih.mp t
        unfold line at h
        omega
    · intro h
      let z : Fin m := ⟨x.val + 1, by have := y.isLt; omega⟩
      exact .cons (show line x z from rfl) (ih.mpr (by change y.val = x.val + 1 + k; omega))

abbrev Fine (n : Nat) := Bool × Fin (n+1)

def fineEdge {n : Nat} (a b : Fine n) : Prop := a.1 = b.1 ∧ line a.2 b.2

def project {n : Nat} (a : Fine n) : Fin (n+2) :=
  ⟨a.2.val + (if a.1 then 1 else 0), by have := a.2.isLt; split <;> omega⟩

theorem fine_steps {n k : Nat} {a b : Fine n} :
    Steps fineEdge k a b ↔ a.1 = b.1 ∧ b.2.val = a.2.val + k := by
  constructor
  · intro w
    induction w with
    | nil => exact ⟨rfl, rfl⟩
    | cons h _ ih =>
      obtain ⟨he,hd⟩ := h
      unfold line at hd
      exact ⟨he.trans ih.1, by have := ih.2; omega⟩
  · obtain ⟨u,x⟩ := a
    obtain ⟨v,y⟩ := b
    rintro ⟨h,hd⟩
    change u = v at h
    subst v
    have w : Steps line k x y := line_steps.mpr hd
    clear hd
    induction w with
    | nil => exact .nil _
    | @cons k a m b he _ ih => exact Steps.cons (m := (u,m)) ⟨rfl,he⟩ ih

def liftable {n : Nat} (k : Nat) (x y : Fin (n+2)) : Prop :=
  ∃ a b : Fine n, project a = x ∧ project b = y ∧ Steps fineEdge k a b

theorem liftable_iff {n k : Nat} {x y : Fin (n+2)} :
    liftable k x y ↔ (y.val = x.val + k ∧ (y.val ≤ n ∨ 0 < x.val)) := by
  constructor
  · rintro ⟨⟨u,a⟩,⟨v,b⟩,rfl,rfl,w⟩
    obtain ⟨h,e⟩ := fine_steps.mp w
    change u = v at h
    change b.val = a.val + k at e
    subst v
    cases u <;> simp [project] <;> omega
  · rintro ⟨e, left | right⟩
    · let a : Fine n := (false, ⟨x.val, by omega⟩)
      let b : Fine n := (false, ⟨y.val, by omega⟩)
      exact ⟨a,b, Fin.ext (by simp [a,project]), Fin.ext (by simp [b,project]),
        fine_steps.mpr ⟨rfl,e⟩⟩
    · let a : Fine n := (true, ⟨x.val - 1, by have := x.isLt; omega⟩)
      let b : Fine n := (true, ⟨y.val - 1, by have := y.isLt; omega⟩)
      refine ⟨a,b, Fin.ext ?_, Fin.ext ?_, fine_steps.mpr ⟨rfl,?_⟩⟩
      · simp [a,project]; omega
      · simp [b,project]; omega
      · change y.val - 1 = x.val - 1 + k
        omega

/-- All pairs lift at every tested exact length through n. -/
theorem every_short_walk_lifts {n k : Nat} (short : k ≤ n) (x y : Fin (n+2)) :
    Steps line k x y ↔ liftable k x y := by
  rw [line_steps, liftable_iff]
  constructor
  · intro e; exact ⟨e, by omega⟩
  · exact And.left

/-- For n ≥ 1 the directed coarse edges really are exactly the images of fine edges. -/
theorem edges_are_image {n : Nat} (hn : 1 ≤ n) (x y : Fin (n+2)) :
    line x y ↔ ∃ a b : Fine n, project a = x ∧ project b = y ∧ fineEdge a b := by
  have h := every_short_walk_lifts hn x y
  rw [line_steps] at h
  change (y.val = x.val + 1) ↔ _
  refine h.trans ?_
  constructor
  · rintro ⟨a,b,hx,hy,w⟩
    exact ⟨a,b,hx,hy,fine_steps.mp w⟩
  · rintro ⟨a,b,hx,hy,e⟩
    exact ⟨a,b,hx,hy,fine_steps.mpr e⟩

/-- The next coarse positive-length route exists, while no length whatsoever
has a fine witness for these endpoints, even allowing a longer budget. -/
theorem next_budget_separates (n : Nat) :
    ∃ x y : Fin (n+2), Steps line (n+1) x y ∧ ∀ k, ¬ liftable k x y := by
  refine ⟨⟨0,by omega⟩,⟨n+1,by omega⟩, line_steps.mpr (by simp),?_⟩
  intro k h
  have p := (liftable_iff.mp h).2
  simp at p

end FirstDraftRecovery.Budget

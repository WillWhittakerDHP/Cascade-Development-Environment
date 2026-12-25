import Mathlib.Data.List.Basic
import Mathlib.Logic.Function.Basic

/-!
# Pruned enumeration of legal assignments

Features are assigned one at a time in a given order, and a branch is abandoned once a constraint whose features are
all assigned is false.  If the constraints read only the listed features and those already assigned, the assignments
returned are the legal ones among those of the unpruned enumeration (`search_eq_filter`), each once (`search_nodup`),
so as a set they do not depend on the order (`mem_search`).  The number of nodes visited does depend on it
(`visits_order`), and is not bounded by the number of assignments returned (`visits_unbounded`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Incidence.PrunedEnumeration

variable {ι : Type} [DecidableEq ι]

/-- A constraint: the features it reads, and its test. -/
abbrev Constraint (ι : Type) := List ι × ((ι → Bool) → Bool)

/-- No constraint with all its features in `done` is false at `x`. -/
def open? (cs : List (Constraint ι)) (done : List ι) (x : ι → Bool) : Bool :=
  cs.all fun c => !(c.1.all (· ∈ done)) || c.2 x

/-- Assign the features of the list in order, starting from `x` with `done` assigned, abandoning violated branches. -/
def search (cs : List (Constraint ι)) : List ι → List ι → (ι → Bool) → List (ι → Bool)
  | done, [], x => if open? cs done x then [x] else []
  | done, i :: l, x => if open? cs done x then
      search cs (i :: done) l (Function.update x i true) ++ search cs (i :: done) l (Function.update x i false)
    else []

/-- The number of partial assignments `search` visits, the abandoned ones included. -/
def visits (cs : List (Constraint ι)) : List ι → List ι → (ι → Bool) → ℕ
  | _, [], _ => 1
  | done, i :: l, x => if open? cs done x then
      1 + visits cs (i :: done) l (Function.update x i true) + visits cs (i :: done) l (Function.update x i false)
    else 1

theorem mem_search_nil {l done : List ι} {x y : ι → Bool} :
    y ∈ search [] done l x ↔ ∀ i ∉ l, y i = x i := by
  induction l generalizing done x with
  | nil => simp [search, open?, funext_iff]
  | cons i l ih =>
    simp only [search, open?, List.all_nil, if_true, List.mem_append, ih, List.mem_cons, not_or]
    constructor
    · rintro (h | h) j ⟨hj, hl⟩ <;> simpa [hj] using h j hl
    · intro h
      cases hy : y i <;> [right; left] <;> intro j hl <;> by_cases hj : j = i
      all_goals first | (subst hj; simpa using hy) | simpa [hj] using h j ⟨hj, hl⟩

theorem search_nodup (cs : List (Constraint ι)) {l done : List ι} (hn : l.Nodup) (x : ι → Bool) :
    (search cs done l x).Nodup := by
  have sub {l done : List ι} {x : ι → Bool} : (search cs done l x).Sublist (search [] done l x) := by
    induction l generalizing done x <;> simp only [search] <;> split <;> simp_all [open?, List.Sublist.append]
  refine sub.nodup ?_
  induction l generalizing done x with
  | nil => simp [search, open?]
  | cons i l ih =>
    have hi := List.nodup_cons.1 hn
    simp only [search, open?, List.all_nil, if_true]
    refine List.nodup_append.2 ⟨ih hi.2 _, ih hi.2 _, ?_⟩
    rintro a ha b hb rfl
    simpa using (mem_search_nil.1 ha i hi.1).symm.trans (mem_search_nil.1 hb i hi.1)
theorem search_eq_filter {cs : List (Constraint ι)}
    (hr : ∀ c ∈ cs, ∀ x y : ι → Bool, (∀ i ∈ c.1, x i = y i) → c.2 x = c.2 y) {l done : List ι}
    (hl : ∀ c ∈ cs, ∀ i ∈ c.1, i ∈ done ∨ i ∈ l) (hd : ∀ i ∈ l, i ∉ done) (hn : l.Nodup) (x : ι → Bool) :
    search cs done l x = (search [] done l x).filter fun y => cs.all fun c => c.2 y := by
  have cut {l done : List ι} {x : ι → Bool} (hd : ∀ i ∈ l, i ∉ done) (h : ¬ open? cs done x) :
      (search [] done l x).filter (fun y => cs.all fun c => c.2 y) = [] := by
    simp only [open?, List.all_eq_true, not_forall, Bool.or_eq_true, not_or, Bool.not_eq_true',
      Bool.not_eq_false, decide_eq_true_eq] at h
    obtain ⟨c, hc, hin, hx⟩ := h
    refine List.filter_eq_nil_iff.2 fun y hy hall => hx ?_
    rw [hr c hc x y fun i hi => (mem_search_nil.1 hy i fun h => hd i h (hin i hi)).symm]
    exact List.all_eq_true.1 hall c hc
  induction l generalizing done x with
  | nil =>
    by_cases h : open? cs done x
    · have : ∀ c ∈ cs, c.2 x = true := by
        intro c hc
        have := List.all_eq_true.1 h c hc
        have hin : c.1.all (· ∈ done) = true := by simpa using hl c hc
        simpa [hin] using this
      rw [search, if_pos h, search, if_pos (by simp [open?])]
      exact (List.filter_eq_self.2 (by simpa using this)).symm
    · rw [cut hd h]; simp [search, h]
  | cons i l ih =>
    by_cases h : open? cs done x
    · have step (v) := ih (done := i :: done) (fun c hc j hj => by have := hl c hc j hj; simp at this ⊢; tauto)
        (fun j hj => by
          have := hd j (List.mem_cons_of_mem _ hj)
          simp only [List.mem_cons, not_or]; exact ⟨fun e => (List.nodup_cons.1 hn).1 (e ▸ hj), this⟩)
        (List.nodup_cons.1 hn).2 (Function.update x i v)
      rw [search, if_pos h, step, step, search, if_pos (by simp [open?]), List.filter_append]
    · rw [cut hd h]; simp [search, h]

theorem mem_search {cs : List (Constraint ι)}
    (hr : ∀ c ∈ cs, ∀ x y : ι → Bool, (∀ i ∈ c.1, x i = y i) → c.2 x = c.2 y) {l : List ι}
    (hl : ∀ c ∈ cs, ∀ i ∈ c.1, i ∈ l) (hn : l.Nodup) {x y : ι → Bool} :
    y ∈ search cs [] l x ↔ (∀ i ∉ l, y i = x i) ∧ ∀ c ∈ cs, c.2 y = true := by
  rw [search_eq_filter hr (fun c hc i hi => .inr (hl c hc i hi)) (by simp) hn, List.mem_filter, mem_search_nil,
    List.all_eq_true]

theorem visits_order :
    let cs : List (Constraint (Fin 2)) := [([0], fun x => !x 0)]
    visits cs [] [0, 1] (fun _ => false) = 5 ∧ visits cs [] [1, 0] (fun _ => false) = 7 ∧
      (search cs [] [0, 1] fun _ => false).length = 2 ∧ (search cs [] [1, 0] fun _ => false).length = 2 := by
  decide

theorem visits_unbounded (n : ℕ) : ∃ (cs : List (Constraint ℕ)) (l : List ℕ) (x : ℕ → Bool),
    search cs [] l x = [] ∧ n ≤ visits cs [] l x := by
  have key (l done : List ℕ) (x : ℕ → Bool) (hd : n ∉ done) (hl : n ∉ l) :
      l.length ≤ visits [([n], fun _ => false)] done (l ++ [n]) x := by
    induction l generalizing done x with
    | nil => simp
    | cons i l ih =>
      have := ih (i :: done) (Function.update x i true) (by simp_all) (by simp_all)
      simp only [List.cons_append, visits, open?, List.length_cons]
      simp [hd]; omega
  refine ⟨[([n], fun _ => false)], List.range n ++ [n], fun _ => false, ?_, by simpa using key (List.range n) [] _⟩
  refine List.eq_nil_iff_forall_not_mem.2 fun y hy => ?_
  simpa using ((mem_search (by simp) (by simp) (by simp [← List.range_succ, List.nodup_range])).1 hy).2

end Cascade.Organization.Incidence.PrunedEnumeration

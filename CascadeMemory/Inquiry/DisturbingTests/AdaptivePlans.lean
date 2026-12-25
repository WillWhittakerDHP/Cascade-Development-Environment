import CascadeMemory.Inquiry.DisturbingTests.BoundedDisturbance

/-!
# Adaptive tests on a single subject

Each test reads the current state and then changes it; tests are total and readings exact. A position `D` is a relation
of current-state pairs still to be separated, at the start `disagreements F q`. After a reading, the pairs consistent
with it remain, with the effect applied on both sides (`Model.branch`). A diagonal pair is a lost distinction. Fixed
lists may have any finite length, and strategies are inductive trees, so every branch is finite; states, tests and
readings may be infinite in number.

A position settled by a strategy and by no fixed list reaches a fork (`Model.last_choice`), and fixed lists replace
strategies at all positions reached from `D` iff none of these is a fork (`Model.hereditary_iff`). A position is
unsettled by fixed lists, or by strategies, iff it lies in a trap: a family of nonempty positions that every test can
keep in the family, by pooling the branches for fixed lists and by one reading for strategies (`Model.no_fixed_iff`,
`Model.no_adaptive_iff`).
-/

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans

variable {X E Y Z : Type*}

structure Model (X E Y : Type*) where
  read : E → X → Y
  effect : E → X → X

abbrev Pairs (X : Type*) := X → X → Prop

def disagreements (F : X → Prop) (q : X → Z) : Pairs X :=
  fun x x' => F x ∧ F x' ∧ q x ≠ q x'

def separates (D : Pairs X) (record : X → Z) : Prop :=
  ∀ x x', D x x' → record x ≠ record x'

theorem separates_iff_resolves (F : X → Prop) (q : X → Z) {V : Type*} (r : X → V) :
    separates (disagreements F q) r ↔
    ∀ x x', F x → F x' → r x = r x' → q x = q x' := by
  constructor
  · intro h x x' hx hx' hr
    exact Classical.byContradiction fun hn => h x x' ⟨hx, hx', hn⟩ hr
  · rintro h x x' ⟨hx, hx', hn⟩ hr
    exact hn (h x x' hx hx' hr)

/-- An adaptive plan without answers: its run (`Model.run`) returns the readings. -/
abbrev Tree (E Y : Type*) := BoundedDisturbance.Tree E Y Unit

/-- The state after the tests `p`, if test `e` has the effect `eff e`. -/
abbrev after (eff : E → X → X) (p : List E) (x : X) : X := p.foldl (fun z e => eff e z) x

def preset : List E → Tree E Y
  | [] => .done ()
  | e :: tail => .ask e (fun _ => preset tail)

theorem preset_eq_ofList : ∀ w : List E, (preset w : Tree E Y) = BoundedDisturbance.Tree.ofList w fun _ => ()
  | [] => rfl
  | e :: w => congrArg (BoundedDisturbance.Tree.ask e) (funext fun _ => preset_eq_ofList w)

namespace Model
variable (M : Model X E Y)

def run : Tree E Y → X → List Y
  | .done _, _ => []
  | .ask e k, x => M.read e x :: run (k (M.read e x)) (M.effect e x)

/-- State after running the list `w`. -/
def final (w : List E) (x : X) : X := after M.effect w x

theorem final_nil (x : X) : M.final [] x = x := rfl

theorem final_cons (e : E) (w : List E) (x : X) : M.final (e :: w) x = M.final w (M.effect e x) := rfl

theorem final_append (p w : List E) (x : X) : M.final (p ++ w) x = M.final w (M.final p x) := List.foldl_append

/-- On the family `F`, `t` tells apart whatever `t'` does. -/
def Refines (F : X → Prop) (t t' : Tree E Y) : Prop :=
  ∀ x x', F x → F x' → M.run t x = M.run t x' → M.run t' x = M.run t' x'

def branch (D : Pairs X) (e : E) (y : Y) : Pairs X :=
  fun u v => ∃ x x', D x x' ∧ M.read e x = y ∧ M.read e x' = y ∧
                          M.effect e x = u ∧ M.effect e x' = v

def pooled (D : Pairs X) (e : E) : Pairs X :=
  fun u v => ∃ y, M.branch D e y u v

def fixed (D : Pairs X) : Prop := ∃ w : List E, separates D (M.run (preset w))
def adaptive (D : Pairs X) : Prop := ∃ t, separates D (M.run t)

theorem ask_iff (D : Pairs X) (e : E) (k : Y → Tree E Y) :
    separates D (M.run (.ask e k)) ↔
    ∀ y, separates (M.branch D e y) (M.run (k y)) := by
  constructor
  · rintro h y u v ⟨x, x', hd, hx, hx', rfl, rfl⟩ heq
    apply h x x' hd
    simp only [run, hx, hx', heq]
  · intro h x x' hd heq
    simp only [run, List.cons.injEq] at heq
    obtain ⟨hr, ht⟩ := heq
    rw [hr] at ht
    exact h (M.read e x') _ _ ⟨x, x', hd, hr, rfl, rfl, rfl⟩ ht

theorem preset_cons_iff (D : Pairs X) (e : E) (w : List E) :
    separates D (M.run (preset (e :: w))) ↔
    separates (M.pooled D e) (M.run (preset w)) := by
  rw [preset, M.ask_iff]
  constructor
  · rintro h u v ⟨y, hy⟩
    exact h y u v hy
  · intro h y u v hy
    exact h u v ⟨y, hy⟩

/-- The positions reached from `D` along transcripts, the empty one included. An impossible reading gives the empty
relation. -/
inductive Reached (D : Pairs X) : Pairs X → Prop where
  | start : Reached D D
  | step {C} : Reached D C → (e : E) → (y : Y) → Reached D (M.branch C e y)

/-- No fixed list settles `D`, and after some first test a fixed list settles each branch. -/
def fork (D : Pairs X) : Prop :=
  ¬ M.fixed D ∧ ∃ e, ∀ y, M.fixed (M.branch D e y)

theorem fork_adaptive {D : Pairs X} (h : M.fork D) : M.adaptive D := by
  obtain ⟨_, e, hs⟩ := h
  exact ⟨.ask e (fun y => preset (Classical.choose (hs y))),
    (M.ask_iff _ _ _).mpr (fun y => Classical.choose_spec (hs y))⟩

theorem last_choice {D : Pairs X} (ha : M.adaptive D) (hf : ¬ M.fixed D) :
    ∃ C, M.Reached D C ∧ M.fork C := by
  obtain ⟨t, ht⟩ := ha
  suffices ∀ C, M.Reached D C → separates C (M.run t) → ¬ M.fixed C →
      ∃ B, M.Reached D B ∧ M.fork B from this D .start ht hf
  clear ht
  induction t with
  | done =>
    intro C _ hs hn
    exact False.elim (hn ⟨[], hs⟩)
  | ask e k ih =>
    intro C hc hs hn
    by_cases h : ∀ y, M.fixed (M.branch C e y)
    · exact ⟨C, hc, hn, e, h⟩
    · obtain ⟨y, hy⟩ := Classical.not_forall.mp h
      exact ih y _ (.step hc e y) ((M.ask_iff _ _ _).mp hs y) hy

theorem hereditary_iff (D : Pairs X) :
    (∀ C, M.Reached D C → M.adaptive C → M.fixed C) ↔
    (∀ C, M.Reached D C → ¬ M.fork C) := by
  constructor
  · intro h C hc hf
    exact hf.1 (h C hc (M.fork_adaptive hf))
  · intro h C hc ha
    apply Classical.byContradiction
    intro hn
    obtain ⟨B, hb, hf⟩ := M.last_choice ha hn
    apply h B _ hf
    clear hf
    induction hb with
    | start => exact hc
    | step _ e y ih => exact .step ih e y

def occupied (D : Pairs X) : Prop := ∃ x x', D x x'

/-- Every position in `L` is nonempty, and after any test the pooled branches are again in `L`. -/
def fixedTrap (L : Pairs X → Prop) : Prop :=
  ∀ D, L D → occupied D ∧ ∀ e, L (M.pooled D e)

/-- Every position in `L` is nonempty, and after any test some branch is again in `L`. -/
def adaptiveTrap (L : Pairs X → Prop) : Prop :=
  ∀ D, L D → occupied D ∧ ∀ e, ∃ y, L (M.branch D e y)

theorem no_fixed_iff (D : Pairs X) :
    ¬ M.fixed D ↔ ∃ L, M.fixedTrap L ∧ L D := by
  constructor
  · intro hn
    refine ⟨fun C => ¬ M.fixed C, ?_, hn⟩
    intro C hc
    constructor
    · exact Classical.byContradiction fun hempty =>
        hc ⟨[], fun x x' hd _ => hempty ⟨x, x', hd⟩⟩
    · rintro e ⟨w, hw⟩
      exact hc ⟨e :: w, (M.preset_cons_iff _ _ _).mpr hw⟩
  · rintro ⟨L, hL, hD⟩ ⟨w, hw⟩
    induction w generalizing D with
    | nil =>
      obtain ⟨x, x', hd⟩ := (hL D hD).1
      exact hw x x' hd rfl
    | cons e w ih =>
      exact ih _ ((hL D hD).2 e) ((M.preset_cons_iff _ _ _).mp hw)

theorem no_adaptive_iff (D : Pairs X) :
    ¬ M.adaptive D ↔ ∃ L, M.adaptiveTrap L ∧ L D := by
  constructor
  · intro hn
    refine ⟨fun C => ¬ M.adaptive C, ?_, hn⟩
    intro C hc
    constructor
    · exact Classical.byContradiction fun hempty =>
        hc ⟨.done (), fun x x' hd _ => hempty ⟨x, x', hd⟩⟩
    · intro e
      apply Classical.byContradiction
      intro h
      have wins : ∀ y, M.adaptive (M.branch C e y) :=
        fun y => Classical.byContradiction fun hy => h ⟨y, hy⟩
      exact hc ⟨.ask e (fun y => Classical.choose (wins y)),
        (M.ask_iff _ _ _).mpr (fun y => Classical.choose_spec (wins y))⟩
  · rintro ⟨L, hL, hD⟩ ⟨t, ht⟩
    induction t generalizing D with
    | done =>
      obtain ⟨x, x', hd⟩ := (hL D hD).1
      exact ht x x' hd rfl
    | ask e k ih =>
      obtain ⟨y, hy⟩ := (hL D hD).2 e
      exact ih y _ hy ((M.ask_iff _ _ _).mp ht y)

theorem indispensable_iff (D : Pairs X) :
    M.adaptive D ∧ ¬ M.fixed D ↔
    (∃ L, M.fixedTrap L ∧ L D) ∧ ¬ (∃ L, M.adaptiveTrap L ∧ L D) := by
  rw [← M.no_fixed_iff, ← M.no_adaptive_iff, Classical.not_not, and_comm]

end Model
end Cascade.Inquiry.DisturbingTests.AdaptivePlans

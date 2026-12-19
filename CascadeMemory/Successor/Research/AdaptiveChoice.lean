import Std

/-!
Adaptive tests on a single subject. Each test reads the current state and
then changes it. All tests are total and the readings are exact.

A position D is a relation of current-state pairs still requiring separation.
At the start use 'disagreements F q'. After a reading we keep only pairs
consistent with that reading and apply the effect on both sides. A diagonal
pair must be retained because it represents a lost distinction.

No finiteness is used below. Trees are inductive, so there is no infinite
branch. Infinitely many readings may give unbounded finite branch lengths.
The comparison allows fixed lists of any finite length.
-/

namespace AdaptiveChoice

variable {X E Y Z : Type}

structure Model (X E Y : Type) where
  read : E → X → Y
  effect : E → X → X

abbrev Pairs (X : Type) := X → X → Prop

def disagreements (F : X → Prop) (q : X → Z) : Pairs X :=
  fun x x' => F x ∧ F x' ∧ q x ≠ q x'

def separates (D : Pairs X) (record : X → Z) : Prop :=
  ∀ x x', D x x' → record x ≠ record x'

theorem separates_iff_resolves (F : X → Prop) (q : X → Z) {V : Type} (r : X → V) :
    separates (disagreements F q) r ↔
    ∀ x x', F x → F x' → r x = r x' → q x = q x' := by
  constructor
  · intro h x x' hx hx' hr
    exact Classical.byContradiction fun hn => h x x' ⟨hx, hx', hn⟩ hr
  · rintro h x x' ⟨hx, hx', hn⟩ hr
    exact hn (h x x' hx hx' hr)

inductive Tree (E Y : Type) where
  | stop
  | ask (e : E) (k : Y → Tree E Y)

def preset : List E → Tree E Y
  | [] => .stop
  | e :: tail => .ask e (fun _ => preset tail)

namespace Model
variable (M : Model X E Y)

def run : Tree E Y → X → List Y
  | .stop, _ => []
  | .ask e k, x => M.read e x :: run (k (M.read e x)) (M.effect e x)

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

/-- Reachability along one transcript, including the empty transcript.
An impossible reading produces the empty relation, which is already settled. -/
inductive Reached (D : Pairs X) : Pairs X → Prop where
  | start : Reached D D
  | step {C} : Reached D C → (e : E) → (y : Y) → Reached D (M.branch C e y)

/-- One use of feedback suffices here, and no fixed list starting here works.
The failure quantifies over *all* possible first tests. -/
def fork (D : Pairs X) : Prop :=
  ¬ M.fixed D ∧ ∃ e, ∀ y, M.fixed (M.branch D e y)

theorem fork_adaptive {D : Pairs X} (h : M.fork D) : M.adaptive D := by
  obtain ⟨_, e, hs⟩ := h
  exact ⟨.ask e (fun y => preset (Classical.choose (hs y))),
    (M.ask_iff _ _ _).mpr (fun y => Classical.choose_spec (hs y))⟩

/-- The last indispensable choice. Descend inside a successful strategy
whenever some child still has no fixed solution. -/
theorem last_choice {D : Pairs X} (ha : M.adaptive D) (hf : ¬ M.fixed D) :
    ∃ C, M.Reached D C ∧ M.fork C := by
  obtain ⟨t, ht⟩ := ha
  suffices ∀ C, M.Reached D C → separates C (M.run t) → ¬ M.fixed C →
      ∃ B, M.Reached D B ∧ M.fork B from this D .start ht hf
  clear ht
  induction t with
  | stop =>
    intro C _ hs hn
    exact False.elim (hn ⟨[], hs⟩)
  | ask e k ih =>
    intro C hc hs hn
    by_cases h : ∀ y, M.fixed (M.branch C e y)
    · exact ⟨C, hc, hn, e, h⟩
    · obtain ⟨y, hy⟩ := Classical.not_forall.mp h
      exact ih y _ (.step hc e y) ((M.ask_iff _ _ _).mp hs y) hy

/-- Replacement throughout a problem and all its residual problems.
This is stronger than replacement at the initial position alone. -/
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

/-- Certificates of impossibility. A family of nonempty pair relations
can be kept nonempty against every next test. For a fixed list we pool
the branches. To defeat an adaptive tree one reading must itself suffice. -/
def occupied (D : Pairs X) : Prop := ∃ x x', D x x'

def fixedTrap (L : Pairs X → Prop) : Prop :=
  ∀ D, L D → occupied D ∧ ∀ e, L (M.pooled D e)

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
        hc ⟨.stop, fun x x' hd _ => hempty ⟨x, x', hd⟩⟩
    · intro e
      apply Classical.byContradiction
      intro h
      have wins : ∀ y, M.adaptive (M.branch C e y) :=
        fun y => Classical.byContradiction fun hy => h ⟨y, hy⟩
      exact hc ⟨.ask e (fun y => Classical.choose (wins y)),
        (M.ask_iff _ _ _).mpr (fun y => Classical.choose_spec (wins y))⟩
  · rintro ⟨L, hL, hD⟩ ⟨t, ht⟩
    induction t generalizing D with
    | stop =>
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
end AdaptiveChoice

import COMMISSIONS.«B3-A11».synthesis.Interfaces
import Cascade.Answer.Field

/-!
# B3-A11 · Whole — the composed condition of a drain, computed from an organization graph

Nothing here is adopted.  Imports locked N-r2 and B3-A11's `Passage`/`Interfaces`.

A05 obtained its criterion `(trapSealed ∨ valveCloses) ∧ plugSeated` as a cut-set over a *supplied
list of routes* with local passage meanings.  Here the routes are not listed: the whole condition is
stated as reachability — **no gas route from the sewer to the room** — in a directed organization
graph, and the organization supplies local passage meanings: each part passes gas between its two ports
through its own hidden interior or does not.  The criterion is then a theorem (`isolates_iff`), and the
independent critic proves it coincides with A05's route-list form (`Critic.Drain.isolates_iff_cutset`).
What is gained is that no route can be silently omitted; what is still supplied is the graph, edge
directions, passage meanings, the choice of reachability (not flow) as the target, and coverage, which
this module does not touch (A05 review's required correction).

```
          trap(4)        valve(5)
 sewer 0 ────────▶ 1 ────────────▶ 2 room
    │                                ▲
    ├──── cleanout(6) ───────────────┤
    │                                │ (indoor vent)
    └──── vent(7) ───▶ 3 outdoors ───┘
```

`isolates_iff` : isolation ⇔ (trap wet ∨ valve closes) ∧ plug seated ∧ vent outdoors.

The series pair contributes a disjunction and the parallel routes a conjunction: the whole condition
is not a conjunction of unary conditions on the four parts (`not_partwise`), yet it is entirely
computed from the organization and the parts' passage behaviour — no irreducibility verdict follows.
A05's inquiry table follows from the derived criterion: knowing isolation leaves the trap open
(`isolation_leaves_trap_open`); seeing a stuck valve then settles it (`stuck_valve_settles_trap`).

Finally the **interface theorems apply to the drain** (`trap_substitution`): replacing the trap's
two-step interior by a direct passage of the same Boolean port behaviour changes no reachability
answer between endpoints outside the trap, in particular not isolation.  Those endpoints include the
pipe junction `1`; with only sewer, room and outdoors accessible, even the trap's dry/wet condition is
concealed behind a closing valve (`Critic.Drain.drain_accessible_conceals_trap`).
-/

set_option autoImplicit false

namespace B3A11.Whole

open Cascade.Excursion Cascade.Answer B3A11.Passage B3A11.Interfaces

/-- A configuration: trap wet, valve closes, plug seated, vent outdoors. -/
abbrev Cfg := Bool × Bool × Bool × Bool

def wet (c : Cfg) : Bool := c.1
def closes (c : Cfg) : Bool := c.2.1
def seated (c : Cfg) : Bool := c.2.2.1
def outdoor (c : Cfg) : Bool := c.2.2.2

/-- Local passage meanings, organized: `0` sewer, `1` junction, `2` room, `3` outdoors; interiors
`4` trap, `5` valve, `6` cleanout, `7` vent. -/
def E (c : Cfg) (x y : Fin 8) : Prop :=
  (wet c = false ∧ ((x = 0 ∧ y = 4) ∨ (x = 4 ∧ y = 1))) ∨
  (closes c = false ∧ ((x = 1 ∧ y = 5) ∨ (x = 5 ∧ y = 2))) ∨
  (seated c = false ∧ ((x = 0 ∧ y = 6) ∨ (x = 6 ∧ y = 2))) ∨
  (x = 0 ∧ y = 7) ∨
  (outdoor c = true ∧ x = 7 ∧ y = 3) ∨ (outdoor c = false ∧ x = 7 ∧ y = 2)

instance (c : Cfg) (x y : Fin 8) : Decidable (E c x y) := by unfold E; infer_instance

/-- **The whole condition, stated independently of the parts**: no gas route from sewer to room. -/
def Isolates (c : Cfg) : Prop := ¬ ∃ k, Steps (E c) k 0 2

/-- Vertices reachable from the sewer when the criterion holds. -/
def Q (c : Cfg) (x : Fin 8) : Prop := x = 0 ∨ x = 3 ∨ x = 7 ∨ (wet c = false ∧ (x = 4 ∨ x = 1))

instance (c : Cfg) (x : Fin 8) : Decidable (Q c x) := by unfold Q; infer_instance

theorem Q_closed : ∀ c : Cfg, ((wet c = true ∨ closes c = true) ∧ seated c = true ∧ outdoor c = true) →
    ∀ x y : Fin 8, E c x y → Q c x → Q c y := by decide

theorem Q_room : ∀ c : Cfg, ¬ Q c 2 := by decide

theorem steps_Q {c : Cfg} (hc : (wet c = true ∨ closes c = true) ∧ seated c = true ∧ outdoor c = true)
    {k : Nat} {a b : Fin 8} (w : Steps (E c) k a b) :
    Q c a → Q c b := by
  induction w with
  | nil a => exact id
  | cons he _ ih => exact fun ha => ih (Q_closed c hc _ _ he ha)

theorem route_plug {c : Cfg} (h : seated c = false) : Steps (E c) 2 0 2 :=
  .cons (m := 6) (by simp [E, h]) (.cons (by simp [E, h]) (.nil 2))

theorem route_vent {c : Cfg} (h : outdoor c = false) : Steps (E c) 2 0 2 :=
  .cons (m := 7) (by simp [E]) (.cons (by simp [E, h]) (.nil 2))

theorem route_series {c : Cfg} (hw : wet c = false) (hv : closes c = false) :
    Steps (E c) 4 0 2 :=
  .cons (m := 4) (by simp [E, hw]) (.cons (m := 1) (by simp [E, hw])
    (.cons (m := 5) (by simp [E, hv]) (.cons (by simp [E, hv]) (.nil 2))))

/-- **The whole criterion is a theorem about routes**: the derived criterion of isolation. -/
theorem isolates_iff (c : Cfg) :
    Isolates c ↔ (wet c = true ∨ closes c = true) ∧ seated c = true ∧ outdoor c = true := by
  constructor
  · intro h
    by_contra hc
    simp only [not_and_or, Bool.not_eq_true, not_or] at hc
    rcases hc with ⟨hw, hv⟩ | hp | ho
    · exact h ⟨4, route_series hw hv⟩
    · exact h ⟨2, route_plug hp⟩
    · exact h ⟨2, route_vent ho⟩
  · rintro hc ⟨k, w⟩
    exact Q_room c (steps_Q hc w (Or.inl rfl))

/-- Isolation is decidable through the derived criterion. -/
instance (c : Cfg) : Decidable (Isolates c) := decidable_of_iff _ (isolates_iff c).symm

/-- **Not partwise**: no conjunction of separately chosen conditions on the four parts expresses
isolation. -/
theorem not_partwise :
    ¬ ∃ f₁ f₂ f₃ f₄ : Bool → Prop, ∀ c : Cfg,
      Isolates c ↔ f₁ (wet c) ∧ f₂ (closes c) ∧ f₃ (seated c) ∧ f₄ (outdoor c) := by
  rintro ⟨f₁, f₂, f₃, f₄, h⟩
  have h₁ := (h (true, false, true, true)).1 ((isolates_iff _).2 (by decide))
  have h₂ := (h (false, true, true, true)).1 ((isolates_iff _).2 (by decide))
  have h₃ : Isolates (false, false, true, true) :=
    (h _).2 ⟨h₂.1, h₁.2.1, h₁.2.2.1, h₁.2.2.2⟩
  exact absurd ((isolates_iff _).1 h₃) (by decide)

/-- **Knowing isolation leaves the trap open.** -/
theorem isolation_leaves_trap_open : Field {c | Isolates c} wet = {true, false} := by
  ext b
  simp only [Cascade.Answer.Field, Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, -, rfl⟩; cases wet c <;> simp
  · rintro (rfl | rfl)
    · exact ⟨(true, false, true, true), (isolates_iff _).2 (by decide), rfl⟩
    · exact ⟨(false, true, true, true), (isolates_iff _).2 (by decide), rfl⟩

/-- **Seeing a stuck valve then settles the trap.** -/
theorem stuck_valve_settles_trap :
    Field.Determined {c | Isolates c ∧ closes c = false} wet true := by
  refine ⟨⟨(true, false, true, true), (isolates_iff _).2 (by decide), rfl⟩, ?_⟩
  rintro c ⟨hi, hv⟩
  obtain ⟨hw | hw, -⟩ := (isolates_iff c).1 hi
  · exact hw
  · rw [hv] at hw; exact absurd hw (by decide)

/-! ## Separate local possibilities do not supply a joint realization -/

/-- A correlated family: exactly one of trap and valve is a working barrier (say both were installed
by the same faulty procedure); plug seated, vent outdoors. -/
def Correlated : Set Cfg := {(true, false, true, true), (false, true, true, true)}

/-- The product of its marginals on trap and valve: every cross-combination. -/
def Marginals : Set Cfg :=
  {c | (wet c = true ∨ wet c = false) ∧ (closes c = true ∨ closes c = false) ∧
    seated c = true ∧ outdoor c = true}

/-- **Correlated alternatives are not their marginals** (N-r2's `pair_field_strict` lesson, now with a
derived whole condition): the correlated family settles isolation; the product of its local
possibilities leaves it open. -/
theorem correlated_vs_marginals :
    Cascade.Answer.Field Correlated (fun c => decide (Isolates c)) = {true} ∧
      Cascade.Answer.Field Marginals (fun c => decide (Isolates c)) = {true, false} := by
  have hd : ∀ c, decide (Isolates c) =
      decide ((wet c = true ∨ closes c = true) ∧ seated c = true ∧ outdoor c = true) := fun c => by
    simp only [decide_eq_decide]; exact isolates_iff c
  constructor
  · ext b
    simp only [Cascade.Answer.Field, Set.mem_image, Correlated, Set.mem_insert_iff,
      Set.mem_singleton_iff, hd]
    constructor
    · rintro ⟨c, rfl | rfl, rfl⟩ <;> decide
    · rintro rfl; exact ⟨_, Or.inl rfl, by decide⟩
  · ext b
    simp only [Cascade.Answer.Field, Set.mem_image, Marginals, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, hd]
    constructor
    · rintro ⟨c, -, rfl⟩; exact Bool.eq_false_or_eq_true _
    · rintro (rfl | rfl)
      · exact ⟨(true, false, true, true), by decide, by decide⟩
      · exact ⟨(false, false, true, true), by decide, by decide⟩

/-! ## The interface theorems at work: substituting the trap -/

/-- The trap as a part: interior `{4}`, ports `{0, 1}`. -/
def trapIn : Fin 8 → Prop := fun x => x = 4
def trapFace : Fin 8 → Prop := fun x => x = 0 ∨ x = 1

/-- The trap's own passages. -/
def trap (c : Cfg) : WRel (Fin 8) := fun j x y => j = 1 ∧ wet c = false ∧ ((x = 0 ∧ y = 4) ∨ (x = 4 ∧ y = 1))
/-- A replacement with the same Boolean port behaviour and no interior route. -/
def direct (c : Cfg) : WRel (Fin 8) := fun j x y => j = 1 ∧ wet c = false ∧ x = 0 ∧ y = 1
/-- Everything else. -/
def rest (c : Cfg) : WRel (Fin 8) := fun j x y => j = 1 ∧ ¬ (wet c = false ∧ ((x = 0 ∧ y = 4) ∨ (x = 4 ∧ y = 1))) ∧ E c x y

theorem whole_eq (c : Cfg) {k : Nat} {a b : Fin 8} :
    Steps (E c) k a b ↔ WSteps (union (rest c) (trap c)) k a b := by
  rw [steps_iff_unit]
  constructor <;> intro w <;> refine w.mono fun j x y h => ?_
  · obtain ⟨rfl, he⟩ := h
    by_cases ht : wet c = false ∧ ((x = 0 ∧ y = 4) ∨ (x = 4 ∧ y = 1))
    · exact Or.inr ⟨rfl, ht⟩
    · exact Or.inl ⟨rfl, ht, he⟩
  · rcases h with ⟨rfl, -, he⟩ | ⟨rfl, ht⟩
    · exact ⟨rfl, he⟩
    · exact ⟨rfl, Or.inl ht⟩

theorem trap_part (c : Cfg) : PartOf (trap c) trapIn trapFace := by
  rintro j x y ⟨-, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [trapIn, trapFace]

theorem direct_part (c : Cfg) : PartOf (direct c) trapIn trapFace := by
  rintro j x y ⟨-, -, rfl, rfl⟩; simp [trapFace]

theorem rest_ctx (c : Cfg) : CtxOf (rest c) trapIn := by
  rintro j x y ⟨-, hn, he⟩
  unfold trapIn
  revert hn he; revert x y; revert c; decide

theorem rest_pos (c : Cfg) : Pos (rest c) := fun _ _ _ h => h.1.ge
theorem trap_pos (c : Cfg) : Pos (trap c) := fun _ _ _ h => h.1.ge
theorem direct_pos (c : Cfg) : Pos (direct c) := fun _ _ _ h => h.1.ge

theorem trav_trap_iff (c : Cfg) {k : Nat} {x y : Fin 8} :
    Trav (trap c) trapFace k x y ↔ k = 2 ∧ wet c = false ∧ x = 0 ∧ y = 1 := by
  constructor
  · rintro ⟨hx, hy, j, m, r, rfl, ⟨rfl, hw, hxm⟩, w⟩
    rcases hxm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases w with
      | nil => exact absurd hy (by simp [trapFace])
      | cons h w' =>
        obtain ⟨rfl, -, ⟨h1, -⟩ | ⟨-, rfl⟩⟩ := h
        · exact absurd h1 (by decide)
        · cases w' with
          | nil => exact ⟨rfl, hw, rfl, rfl⟩
          | cons h _ => obtain ⟨-, -, ⟨h1, -⟩ | ⟨h1, -⟩⟩ := h <;> exact absurd h1 (by decide)
    · exact absurd hx (by simp [trapFace])
  · rintro ⟨rfl, hw, rfl, rfl⟩
    exact ⟨Or.inl rfl, Or.inr rfl, 1, 4, 1, rfl, ⟨rfl, hw, Or.inl ⟨rfl, rfl⟩⟩,
      single ⟨rfl, hw, Or.inr ⟨rfl, rfl⟩⟩⟩

theorem trav_direct_iff (c : Cfg) {k : Nat} {x y : Fin 8} :
    Trav (direct c) trapFace k x y ↔ k = 1 ∧ wet c = false ∧ x = 0 ∧ y = 1 := by
  constructor
  · rintro ⟨hx, hy, j, m, r, rfl, ⟨rfl, hw, rfl, rfl⟩, w⟩
    cases w with
    | nil => exact ⟨rfl, hw, rfl, rfl⟩
    | cons h _ => obtain ⟨-, -, h1, -⟩ := h; exact absurd h1 (by decide)
  · rintro ⟨rfl, hw, rfl, rfl⟩
    exact ⟨Or.inl rfl, Or.inr rfl, 1, 1, 0, rfl, ⟨rfl, hw, rfl, rfl⟩, .nil 1⟩

theorem trap_boolEq (c : Cfg) : BoolEq (Trav (trap c) trapFace) (Trav (direct c) trapFace) := by
  intro x y
  simp only [trav_trap_iff, trav_direct_iff]
  constructor
  · rintro ⟨-, -, h⟩; exact ⟨1, rfl, h⟩
  · rintro ⟨-, -, h⟩; exact ⟨2, rfl, h⟩

/-- **The interface theorem applied**: substituting the trap's interior by a direct passage with the
same Boolean port behaviour changes no exterior reachability answer; in particular isolation is
unchanged. -/
theorem trap_substitution (c : Cfg) :
    Isolates c ↔ ¬ Reach (union (rest c) (direct c)) (· = 0) (· = 2) := by
  have hreach := reach_sound (trap_part c) (direct_part c) (rest_ctx c) (rest_pos c) (trap_pos c)
    (direct_pos c) (trap_boolEq c) (S := (· = 0)) (T := (· = 2))
    (fun a ha => by subst ha; simp [trapIn]) (fun a ha => by subst ha; simp [trapIn])
  rw [← hreach]
  unfold Isolates Reach
  constructor
  · rintro h ⟨a, b, k, rfl, rfl, -, w⟩
    exact h ⟨k, (whole_eq c).2 w⟩
  · rintro h ⟨k, w⟩
    refine h ⟨0, 2, k, rfl, rfl, ?_, (whole_eq c).1 w⟩
    cases w with
    | cons _ _ => omega

end B3A11.Whole

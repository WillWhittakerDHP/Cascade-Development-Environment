import Mathlib.Logic.Relation
import Mathlib.Order.Directed
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Chain

/-!
# Reach through the pooled steps of a family, and through one member

`R c` is the step relation of member `c` of a family.  `PooledStep R` forgets which member a step came from;
`ReachInOne R` is reach within a single member.  `PoolExact R` says that the two agree.  For a nonempty family they do
iff reach within one member is transitive (`pooled_exact_iff`), in particular when the reach relations of the members
are directed (`pooled_exact_of_closure_directed`), though directedness is not necessary
(`Examples.reach_exact_not_directed`).  When the step relations are directed, every pooled route is a route of one
member (`chain_in_one_of_directed`).  Adding a member can destroy the agreement and adding another can restore it
(`Examples.Splice.exactness_not_monotone`).

In the disjoint sum of the members a step stays in its member (`Keep`), and so does a route
(`isChain_keep`, `rtc_keep_iff`).

For excursions with lengths, `Cascade.Excursion.union_exact_of_top` is the case of a greatest member and
`Cascade.Representatives.Instances.ExcursionPooling.pool_exact_of_directed` the directed case, at every budget.
-/

namespace Cascade.Excursion.Pooling

open Relation

section General
variable {X C : Type*} (R : C → X → X → Prop)

/-- Steps of any member. -/
def PooledStep (x y : X) : Prop := ∃ c, R c x y

/-- Reachable within some single member. -/
def ReachInOne (x y : X) : Prop := ∃ c, ReflTransGen (R c) x y

/-- Whatever the pooled steps reach, one member reaches. -/
def PoolExact : Prop := ∀ x y, ReflTransGen (PooledStep R) x y ↔ ReachInOne R x y

variable {R}

theorem ReachInOne.pooled {x y : X} (h : ReachInOne R x y) : ReflTransGen (PooledStep R) x y :=
  let ⟨c, h⟩ := h; ReflTransGen.mono (fun _ _ h => ⟨c, h⟩) _ _ h

theorem pooled_exact_iff' :
    PoolExact R ↔
      (∀ x, ReachInOne R x x) ∧ ∀ x y z, ReachInOne R x y → ReachInOne R y z → ReachInOne R x z := by
  constructor
  · intro h
    exact ⟨fun x => (h x x).1 .refl, fun x y z h1 h2 => (h x z).1 (h1.pooled.trans h2.pooled)⟩
  · rintro ⟨hr, ht⟩ x y
    refine ⟨fun h => ?_, ReachInOne.pooled⟩
    induction h with
    | refl => exact hr x
    | tail _ hs ih => exact let ⟨c, hs⟩ := hs; ht _ _ _ ih ⟨c, .single hs⟩

theorem pooled_exact_iff [Nonempty C] :
    PoolExact R ↔
      ∀ x y z, ReachInOne R x y → ReachInOne R y z → ReachInOne R x z :=
  pooled_exact_iff'.trans ⟨And.right, fun h => ⟨fun _ => ⟨Classical.arbitrary C, .refl⟩, h⟩⟩

theorem pooled_exact_of_closure_directed [Nonempty C]
    (h : Directed (· ≤ ·) fun c => ReflTransGen (R c)) : PoolExact R :=
  pooled_exact_iff.2 fun x y z ⟨c, h1⟩ ⟨d, h2⟩ =>
    let ⟨e, hc, hd⟩ := h c d; ⟨e, (hc x y h1).trans (hd y z h2)⟩

theorem chain_in_one_of_directed [Nonempty C] (h : Directed (· ≤ ·) R) :
    ∀ l : List X, l.IsChain (PooledStep R) → ∃ c, l.IsChain (R c)
  | [], _ => ⟨Classical.arbitrary C, .nil⟩
  | [_], _ => ⟨Classical.arbitrary C, .singleton _⟩
  | x :: y :: t, hl => by
    obtain ⟨⟨c, hc⟩, ht⟩ := List.isChain_cons_cons.1 hl
    obtain ⟨d, hd⟩ := chain_in_one_of_directed h (y :: t) ht
    obtain ⟨e, hce, hde⟩ := h c d
    exact ⟨e, List.isChain_cons_cons.2 ⟨hce _ _ hc, hd.imp fun _ _ => hde _ _⟩⟩

/-- The steps of the disjoint sum of a family: a step of one member. -/
inductive Keep {Y : C → Type*} (R : ∀ c, Y c → Y c → Prop) : (Σ c, Y c) → (Σ c, Y c) → Prop
  | mk {c : C} {x y : Y c} : R c x y → Keep R ⟨c, x⟩ ⟨c, y⟩

theorem isChain_keep {Y : C → Type*} {R : ∀ c, Y c → Y c → Prop} {c : C} {x : Y c} {m : List (Σ c, Y c)}
    (h : (⟨c, x⟩ :: m).IsChain (Keep R)) : ∃ l : List (Y c), m = l.map (Sigma.mk c) ∧ (x :: l).IsChain (R c) := by
  induction m generalizing x with
  | nil => exact ⟨[], rfl, .singleton x⟩
  | cons p m ih =>
    obtain ⟨⟨hs⟩, h⟩ := List.isChain_cons_cons.1 h
    obtain ⟨l, rfl, hl⟩ := ih h
    exact ⟨_ :: l, rfl, List.isChain_cons_cons.2 ⟨hs, hl⟩⟩

theorem rtc_keep_iff {Y : C → Type*} {R : ∀ c, Y c → Y c → Prop} {c : C} {x : Y c} {q : Σ c, Y c} :
    ReflTransGen (Keep R) ⟨c, x⟩ q ↔ ∃ y, q = ⟨c, y⟩ ∧ ReflTransGen (R c) x y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨x, rfl, .refl⟩
    | tail _ hs ih =>
      obtain ⟨y, rfl, hy⟩ := ih
      obtain ⟨hs⟩ := hs
      exact ⟨_, rfl, hy.tail hs⟩
  · rintro ⟨y, rfl, h⟩
    exact ReflTransGen.lift (Sigma.mk c) (fun _ _ h => ⟨h⟩) _ _ h

end General

namespace Examples

/-- A one-step relation. -/
def step (a b : Fin 3) (x y : Fin 3) : Prop := x = a ∧ y = b

theorem reach_step {a b x y : Fin 3} (hab : a ≠ b) :
    ReflTransGen (step a b) x y ↔ x = y ∨ (x = a ∧ y = b) := by
  constructor
  · intro h
    induction h with
    | refl => exact .inl rfl
    | tail _ h ih =>
      obtain ⟨rfl, rfl⟩ := h
      rcases ih with rfl | ⟨-, h⟩
      · exact .inr ⟨rfl, rfl⟩
      · exact absurd h hab
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact .refl
    · exact .single ⟨rfl, rfl⟩

namespace Splice

/-- One member has only the step `0 → 1`, the other only `1 → 2`. -/
def two : Bool → Fin 3 → Fin 3 → Prop
  | false => step 0 1
  | true => step 1 2

/-- The two members of `two`, and a third that has the steps of both. -/
def three : Option Bool → Fin 3 → Fin 3 → Prop
  | some b => two b
  | none => PooledStep two

theorem not_exact : ¬ PoolExact two := by
  intro h
  obtain ⟨c, hc⟩ := (h 0 2).1
    ((ReflTransGen.single ⟨false, rfl, rfl⟩).tail (⟨true, rfl, rfl⟩ : PooledStep two 1 2))
  cases c
  · exact absurd ((reach_step (by decide)).1 hc) (by decide)
  · exact absurd ((reach_step (by decide)).1 hc) (by decide)

theorem exactness_not_monotone :
    PoolExact (fun _ : Unit => two false) ∧ ¬ PoolExact two ∧ PoolExact three := by
  refine ⟨pooled_exact_of_closure_directed fun _ _ => ⟨(), le_rfl, le_rfl⟩, not_exact, ?_⟩
  have le (c : Option Bool) : ReflTransGen (three c) ≤ ReflTransGen (three none) := by
    intro x y h
    cases c with
    | none => exact h
    | some b => exact ReflTransGen.mono (fun _ _ h => ⟨b, h⟩) _ _ h
  exact pooled_exact_of_closure_directed fun c d => ⟨none, le c, le d⟩

end Splice

/-- One member has only the step `0 → 1`, the other only `0 → 2`: the two never follow one another. -/
def apart : Bool → Fin 3 → Fin 3 → Prop
  | false => step 0 1
  | true => step 0 2

theorem reach_exact_not_directed :
    PoolExact apart ∧ ¬ Directed (· ≤ ·) fun c => ReflTransGen (apart c) := by
  have key {x y : Fin 3} : ReachInOne apart x y ↔ x = y ∨ (x = 0 ∧ (y = 1 ∨ y = 2)) := by
    constructor
    · rintro ⟨c, h⟩
      cases c
      · rcases (reach_step (by decide)).1 h with h | h <;> tauto
      · rcases (reach_step (by decide)).1 h with h | h <;> tauto
    · rintro (rfl | ⟨rfl, rfl | rfl⟩)
      · exact ⟨false, .refl⟩
      · exact ⟨false, .single ⟨rfl, rfl⟩⟩
      · exact ⟨true, .single ⟨rfl, rfl⟩⟩
  constructor
  · refine pooled_exact_iff.2 fun x y z h1 h2 => ?_
    rw [key] at *
    revert x y z; decide
  · intro h
    obtain ⟨e, h1, h2⟩ := h false true
    have a := h1 0 1 (.single ⟨rfl, rfl⟩)
    have b := h2 0 2 (.single ⟨rfl, rfl⟩)
    cases e
    · exact absurd ((reach_step (by decide)).1 b) (by decide)
    · exact absurd ((reach_step (by decide)).1 a) (by decide)

end Examples

end Cascade.Excursion.Pooling

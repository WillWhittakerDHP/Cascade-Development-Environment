import CascadeMemory.Excursion.Pooling.StepCriteria
import CascadeMemory.Relational.PooledQuotients
import Mathlib.Order.Directed

/-!
# Lifting coarse walks when a family of step relations is pooled

For a map `r` and a family `R c`, walks of images may lift (`WalksLift`) for every member, or for the pooled steps, or
walks of the image of the pooled steps may lift within a single member (`WalksLiftInOne`).

If the index is nonempty and the family is directed, one member has all the steps of any given coarse walk
(`chain_push_in_one`), so lifting for every member gives lifting in one member (`walksLiftInOne_of_directed`), as
lifting for the pooled steps does (`walksLiftInOne_iff_of_directed`); lifting in one member always gives lifting for
the pooled steps.  These three conditions, directedness, and comparability of the members' reach have no other
dependence: every assignment of truth values respecting the three implications is that of a finite nonempty family
(`lifting_profiles`).  So comparable reach does not suffice for any of the implications from directedness, and
directedness is not necessary.  Along every surjection, members that have only loops lift in one member
(`walksLiftInOne_of_loops`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1000

namespace Cascade.Relational.Pooled

open Relation Excursion.Pooling Excursion.WalkLifting

section General

variable {X Y C : Type} {r : X → Y} {R : C → X → X → Prop}

theorem chain_push_in_one [Nonempty C] (hD : Directed (· ≤ ·) R) {ys : List Y}
    (h : ys.IsChain (push r (PooledStep R))) : ∃ c, ys.IsChain (push r (R c)) :=
  chain_in_one_of_directed (R := fun c => push r (R c))
    (fun i j => let ⟨l, hi, hj⟩ := hD i j
      ⟨l, fun _ _ ⟨a, b, ha, hb, s⟩ => ⟨a, b, ha, hb, hi a b s⟩, fun _ _ ⟨a, b, ha, hb, s⟩ => ⟨a, b, ha, hb, hj a b s⟩⟩)
    ys (push_pooledStep r R ▸ h)

theorem walksLiftInOne_of_directed [Nonempty C] (hD : Directed (· ≤ ·) R) (h : ∀ c, WalksLift r (R c)) :
    WalksLiftInOne r R := fun ys hy =>
  let ⟨c, hc⟩ := chain_push_in_one hD hy; ⟨c, h c ys hc⟩

theorem walksLiftInOne_of_loops [Nonempty C] (hr : Function.Surjective r) (hR : ∀ c x y, R c x y → x = y) :
    WalksLiftInOne r R := by
  have loop {y z : Y} (h : push r (PooledStep R) y z) : y = z ∧ ∃ x, r x = y ∧ ∃ c, R c x x := by
    obtain ⟨a, b, rfl, rfl, c, h⟩ := h
    obtain rfl := hR c a b h
    exact ⟨rfl, a, rfl, c, h⟩
  rintro (_ | ⟨y, _ | ⟨z, ys⟩⟩) h
  · exact ⟨Classical.arbitrary C, [], rfl, .nil⟩
  · obtain ⟨x, rfl⟩ := hr y
    exact ⟨Classical.arbitrary C, [x], rfl, .singleton x⟩
  · obtain ⟨-, x, hx, c, hc⟩ := loop (List.isChain_cons_cons.1 h).1
    have const (ys : List Y) : ∀ y, r x = y → (y :: ys).IsChain (push r (PooledStep R)) →
        ys.map (fun _ => r x) = ys := by
      induction ys with
      | nil => exact fun _ _ _ => rfl
      | cons z ys ih =>
        intro y hy h
        obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 h
        have hz := hy.trans (loop h1).1
        rw [List.map_cons, ih z hz h2, hz]
    refine ⟨c, (y :: z :: ys).map fun _ => x, ?_, ?_⟩
    · rw [List.map_map, List.map_cons]
      exact congrArg₂ _ hx (const _ y hx h)
    · exact List.isChain_map_of_isChain _ (R := fun _ _ => True) (fun _ _ _ => hc) (by simp [List.isChain_iff_getElem])

end General

/-! ## No further dependence -/

/-- Lifting for every member, for the pooled steps and in one member; directedness; and comparability of the members'
reach. -/
def LiftingProfile {X Y C : Type} (r : X → Y) (R : C → X → X → Prop) (a b c d e : Prop) : Prop :=
  ((∀ i, WalksLift r (R i)) ↔ a) ∧ (WalksLift r (PooledStep R) ↔ b) ∧ (WalksLiftInOne r R ↔ c) ∧
    (Directed (· ≤ ·) R ↔ d) ∧
    ((∀ i j, ReflTransGen (R i) ≤ ReflTransGen (R j) ∨ ReflTransGen (R j) ≤ ReflTransGen (R i)) ↔ e)

section Tables

variable {n m k : ℕ}

/-- The hypothesis of `WalkLifting.exists_lift_of_invariant` for some set of points. -/
def Matched (r : Fin n → Fin m) (P : Fin m → Fin m → Prop) (S : Fin n → Fin n → Prop) : Prop :=
  ∃ I : Fin n → Bool, (∀ y, ∃ x, I x ∧ r x = y) ∧ ∀ x', I x' → ∀ y, P y (r x') → ∃ x, r x = y ∧ S x x' ∧ I x

/-- Two steps of `P` that no two successive steps of one member lie over. -/
def Broken (r : Fin n → Fin m) (P : Fin m → Fin m → Prop) {J : Type} (R : J → Fin n → Fin n → Prop) : Prop :=
  ∃ x y z, P x y ∧ P y z ∧ ∀ i a b c, r a = x → r b = y → r c = z → R i a b → ¬ R i b c

instance (r : Fin n → Fin m) (P : Fin m → Fin m → Prop) (S : Fin n → Fin n → Prop) [DecidableRel P] [DecidableRel S] :
    Decidable (Matched r P S) := by unfold Matched; infer_instance

instance (r : Fin n → Fin m) (P : Fin m → Fin m → Prop) {J : Type} [Fintype J] (R : J → Fin n → Fin n → Prop)
    [DecidableRel P] [∀ i a b, Decidable (R i a b)] : Decidable (Broken r P R) := by unfold Broken; infer_instance

theorem Broken.not_lift {r : Fin n → Fin m} {P : Fin m → Fin m → Prop} {J : Type} {R : J → Fin n → Fin n → Prop}
    (h : Broken r P R) :
    ¬ ∀ ys : List (Fin m), ys.IsChain P → ∃ i, ∃ xs : List (Fin n), xs.map r = ys ∧ xs.IsChain (R i) := by
  obtain ⟨x, y, z, h1, h2, h⟩ := h
  intro hl
  obtain ⟨i, xs, hm, hc⟩ := hl [x, y, z] (by simp [h1, h2])
  match xs, hm with
  | [a, b, c], hm =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hc
    exact h i a b c hm.1 hm.2.1 hm.2.2 hc.1 hc.2

theorem Matched.lift {r : Fin n → Fin m} {P : Fin m → Fin m → Prop} {S : Fin n → Fin n → Prop} (h : Matched r P S) :
    ∀ ys : List (Fin m), ys.IsChain P → ∃ xs : List (Fin n), xs.map r = ys ∧ xs.IsChain S :=
  let ⟨I, h1, h2⟩ := h; exists_lift_of_invariant (P := fun x => I x) h1 h2

theorem liftingProfile_of_tables (r : Fin n → Fin m) (R : Fin k → Fin n → Fin n → Prop) {a b c d e : Prop}
    (closed : ∀ i, Closed4 (R i))
    (h : ((a → ∀ i, Matched r (push r (R i)) (R i)) ∧ (¬ a → ∃ i, Broken r (push r (R i)) fun _ : Unit => R i)) ∧
      ((b → Matched r (push r (PooledStep R)) (PooledStep R)) ∧
        (¬ b → Broken r (push r (PooledStep R)) fun _ : Unit => PooledStep R)) ∧
      ((c → ∃ i, Matched r (push r (PooledStep R)) (R i)) ∧ (¬ c → Broken r (push r (PooledStep R)) R)) ∧
      ((∀ i j, ∃ l, (∀ x y, R i x y → R l x y) ∧ ∀ x y, R j x y → R l x y) ↔ d) ∧
      ((∀ i j, (∀ x y, Within4 (R i) x y → Within4 (R j) x y) ∨ ∀ x y, Within4 (R j) x y → Within4 (R i) x y) ↔ e)) :
    LiftingProfile r R a b c d e := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, hd, he⟩ := h
  refine ⟨⟨fun h => ?_, fun h i => (a1 h i).lift⟩, ⟨fun h => ?_, fun h => (b1 h).lift⟩,
    ⟨fun h => ?_, fun h ys hy => ?_⟩,
    hd, by simp only [rtc_eq_within4 (closed _)]; exact he⟩
  · by_contra hn
    obtain ⟨i, hi⟩ := a2 hn
    exact hi.not_lift fun ys hy => ⟨(), h i ys hy⟩
  · by_contra hn
    exact (b2 hn).not_lift fun ys hy => ⟨(), h ys hy⟩
  · by_contra hn
    exact (c2 hn).not_lift h
  · obtain ⟨i, hi⟩ := c1 h
    exact ⟨i, hi.lift ys hy⟩

end Tables

theorem lifting_profiles (a b c d e : Prop) :
    (∃ (X Y C : Type) (_ : Finite C) (_ : Nonempty C) (r : X → Y) (R : C → X → X → Prop),
        LiftingProfile r R a b c d e) ↔ (c → b) ∧ (d ∧ a → c) ∧ (d ∧ b → c) := by
  constructor
  · rintro ⟨X, Y, C, _, _, r, R, ha, hb, hc, hd, -⟩
    rw [← ha, ← hb, ← hc, ← hd]
    exact ⟨WalksLiftInOne.walksLift, fun h => walksLiftInOne_of_directed h.1 h.2,
      fun h => (walksLiftInOne_iff_of_directed h.1).2 h.2⟩
  · have ex {n m k : ℕ} (r : Fin n → Fin m) (L : List (List (Fin n × Fin n)))
        (h : LiftingProfile r (listed (k := k + 1) L) a b c d e) :
        ∃ (X Y C : Type) (_ : Finite C) (_ : Nonempty C) (r : X → Y) (R : C → X → X → Prop),
          LiftingProfile r R a b c d e := ⟨_, _, _, inferInstance, ⟨0⟩, r, _, h⟩
    rintro ⟨h1, h2, h3⟩
    by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> by_cases he : e <;>
      simp only [ha, hb, hc, hd, he, and_true, and_false, true_implies, false_implies, and_self] at h1 h2 h3 ex ⊢
    · exact ex (n := 1) (m := 1) (k := 1) ![0] []
        (liftingProfile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 2) (m := 1) (k := 2) ![0, 0] [[(0, 0), (0, 1)], [(0, 0), (1, 0)], [(0, 0), (0, 1), (1, 0)]]
        (liftingProfile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 2) (m := 1) (k := 1) ![0, 0] [[(0, 0)], [(1, 1)]]
        (liftingProfile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 2) (m := 1) (k := 1) ![0, 0] [[(0, 0), (0, 1)], [(0, 0), (1, 0)]]
        (liftingProfile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 2) (m := 2) (k := 1) ![1, 0] [[(0, 0)], [(1, 0)]]
        (liftingProfile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 2) (m := 2) (k := 1) ![0, 1] [[(1, 0)], [(0, 1)]]
        (liftingProfile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 3) (m := 2) (k := 1) ![0, 1, 0] [[(0, 0)], [(1, 2)]]
        (liftingProfile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 3) (m := 2) (k := 1) ![1, 0, 0] [[(1, 0)], [(0, 2)]]
        (liftingProfile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 2) (m := 1) (k := 1) ![0, 0] [[(0, 1)], [(0, 1), (1, 0)]]
        (liftingProfile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 2) (m := 1) (k := 2) ![0, 0] [[(1, 0)], [(0, 1)], [(0, 1), (1, 0)]]
        (liftingProfile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 2) (m := 1) (k := 1) ![0, 0] [[(0, 1)], [(1, 1)]]
        (liftingProfile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 2) (m := 1) (k := 1) ![0, 0] [[(0, 1)], [(1, 0), (1, 1)]]
        (liftingProfile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 3) (m := 2) (k := 1) ![0, 1, 0] [[(0, 0)], [(0, 1), (2, 2)]]
        (liftingProfile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 2) (m := 1) (k := 1) ![0, 0] [[(1, 0)], [(0, 1)]]
        (liftingProfile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 2) (m := 1) (k := 1) ![0, 0] [[(0, 1)], []]
        (liftingProfile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 3) (m := 1) (k := 2) ![0, 0, 0] [[(1, 0)], [(2, 0)], [(1, 0), (2, 0)]]
        (liftingProfile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 3) (m := 2) (k := 1) ![1, 0, 0] [[(0, 0)], [(1, 2)]]
        (liftingProfile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 3) (m := 1) (k := 1) ![0, 0, 0] [[(2, 0)], [(2, 1)]]
        (liftingProfile_of_tables _ _ (by decide +kernel) (by decide +kernel))

end Cascade.Relational.Pooled

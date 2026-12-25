import CascadeMemory.Excursion.Pooling.PooledReach
import CascadeMemory.Relational.ExactQuotientReach
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

/-!
# Pooling a family of step relations and taking its image along a map

A family `R c` of step relations on `X` can be pooled, closed under reach and pushed along `r : X → Y`, in any order.
Pooling and pushing commute (`push_pooledStep`); closing commutes with neither.  Four conditions say that it does:
pushing is exact (`ReachExact`) for every member, pushing is exact for the pooled steps, pooling is exact (`PoolExact`)
on `X`, and pooling is exact for the pushed members on `Y`.  The second and third give the fourth (`poolExact_push`),
the first and fourth give the second (`reachExact_pooledStep`), and there is no further dependence: every assignment of
truth values that respects these two implications is that of a family with a nonempty index (`exactness_profiles`).
-/

set_option autoImplicit false

namespace Cascade.Relational.Pooled

open Relation Excursion.Pooling

section General

variable {X Y : Type} {C : Type*} {r : X → Y} {R : C → X → X → Prop}

theorem push_pooledStep (r : X → Y) (R : C → X → X → Prop) :
    push r (PooledStep R) = PooledStep fun c => push r (R c) := by
  ext y z
  exact ⟨fun ⟨a, b, ha, hb, c, h⟩ => ⟨c, a, b, ha, hb, h⟩, fun ⟨c, a, b, ha, hb, h⟩ => ⟨a, b, ha, hb, c, h⟩⟩

theorem poolExact_push (hU : ReachExact r (PooledStep R)) (hR : PoolExact R) :
    PoolExact fun c => push r (R c) := by
  refine fun y z => ⟨fun h => ?_, ReachInOne.pooled⟩
  rw [← push_pooledStep] at h
  obtain ⟨a, b, rfl, rfl, h'⟩ := hU y z h
  obtain ⟨c, h⟩ := (hR a b).1 h'
  exact ⟨c, push_rtc_le ⟨a, b, rfl, rfl, h⟩⟩

theorem reachExact_pooledStep (hS : ∀ c, ReachExact r (R c)) (hP : PoolExact fun c => push r (R c)) :
    ReachExact r (PooledStep R) := by
  intro y z h
  rw [push_pooledStep] at h
  obtain ⟨c, h⟩ := (hP y z).1 h
  obtain ⟨a, b, ha, hb, h⟩ := hS c y z h
  exact ⟨a, b, ha, hb, ReachInOne.pooled ⟨c, h⟩⟩

end General

/-! ## Reach read off a table -/

section Table

variable {n m k : ℕ}

/-- Joined by at most four steps. -/
def Within4 (S : Fin n → Fin n → Prop) (a b : Fin n) : Prop :=
  ∃ c, (∃ d, (a = d ∨ S a d) ∧ (d = c ∨ S d c)) ∧ ∃ d, (c = d ∨ S c d) ∧ (d = b ∨ S d b)

instance (S : Fin n → Fin n → Prop) [DecidableRel S] : DecidableRel (Within4 S) :=
  fun a b => by unfold Within4; infer_instance

/-- A further step after four joins no new pair. -/
def Closed4 (S : Fin n → Fin n → Prop) : Prop := ∀ a b c, Within4 S a b → S b c → Within4 S a c

instance (S : Fin n → Fin n → Prop) [DecidableRel S] : Decidable (Closed4 S) := by unfold Closed4; infer_instance

theorem rtc_eq_within4 {S : Fin n → Fin n → Prop} (h : Closed4 S) : ReflTransGen S = Within4 S := by
  have one {a b} (h : a = b ∨ S a b) : ReflTransGen S a b := h.elim (fun e => e ▸ .refl) .single
  ext a b
  constructor
  · intro w
    induction w with
    | refl => exact ⟨a, ⟨a, .inl rfl, .inl rfl⟩, a, .inl rfl, .inl rfl⟩
    | tail _ s ih => exact h _ _ _ ih s
  · rintro ⟨c, ⟨d, h1, h2⟩, e, h3, h4⟩
    exact (((one h1).trans (one h2)).trans (one h3)).trans (one h4)

/-- The relations that a list of lists of pairs names, with nothing for a missing list. -/
def listed (L : List (List (Fin n × Fin n))) (c : Fin k) (a b : Fin n) : Prop := (a, b) ∈ L.getD c []

instance (L : List (List (Fin n × Fin n))) (c : Fin k) : DecidableRel (listed L c) :=
  fun a b => by unfold listed; infer_instance

instance {X : Type*} (R : Fin k → X → X → Prop) [∀ c, DecidableRel (R c)] : DecidableRel (PooledStep R) :=
  fun x y => by unfold PooledStep; infer_instance

instance (r : Fin n → Fin m) (S : Fin n → Fin n → Prop) [DecidableRel S] : DecidableRel (push r S) :=
  fun x y => by unfold push; infer_instance

end Table

/-! ## No further dependence -/

/-- The four conditions, in the order of the header. -/
def Profile {X Y C : Type} (r : X → Y) (R : C → X → X → Prop) (a b c d : Prop) : Prop :=
  ((∀ c, ReachExact r (R c)) ↔ a) ∧ (ReachExact r (PooledStep R) ↔ b) ∧ (PoolExact R ↔ c) ∧
    (PoolExact (fun c => push r (R c)) ↔ d)

theorem profile_of_tables {n m k : ℕ} (r : Fin n → Fin m) (R : Fin k → Fin n → Fin n → Prop) {a b c d : Prop}
    (closed : ((∀ c, Closed4 (R c)) ∧ Closed4 (PooledStep R)) ∧
      (∀ c, Closed4 (push r (R c))) ∧ Closed4 (push r (PooledStep R)))
    (h : ((∀ c y z, Within4 (push r (R c)) y z → push r (Within4 (R c)) y z) ↔ a) ∧
      ((∀ y z, Within4 (push r (PooledStep R)) y z → push r (Within4 (PooledStep R)) y z) ↔ b) ∧
      ((∀ x y, Within4 (PooledStep R) x y ↔ ∃ c, Within4 (R c) x y) ↔ c) ∧
      ((∀ y z, Within4 (push r (PooledStep R)) y z ↔ ∃ c, Within4 (push r (R c)) y z) ↔ d)) :
    Profile r R a b c d := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := closed
  simpa only [Profile, ReachExact, PoolExact, ReachInOne, ← push_pooledStep, rtc_eq_within4 (h1 _), rtc_eq_within4 h2,
    rtc_eq_within4 (h3 _), rtc_eq_within4 h4] using h

theorem exactness_profiles (a b c d : Prop) :
    (∃ (X Y C : Type) (_ : Nonempty C) (r : X → Y) (R : C → X → X → Prop), Profile r R a b c d) ↔
      (b ∧ c → d) ∧ (a ∧ d → b) := by
  constructor
  · rintro ⟨X, Y, C, _, r, R, ha, hb, hc, hd⟩
    rw [← ha, ← hb, ← hc, ← hd]
    exact ⟨fun h => poolExact_push h.1 h.2, fun h => reachExact_pooledStep h.1 h.2⟩
  · have ex {n m k : ℕ} (r : Fin n → Fin m) (L : List (List (Fin n × Fin n)))
        (h : Profile r (listed (k := k + 1) L) a b c d) :
        ∃ (X Y C : Type) (_ : Nonempty C) (r : X → Y) (R : C → X → X → Prop), Profile r R a b c d :=
      ⟨_, _, _, ⟨0⟩, r, _, h⟩
    rintro ⟨h1, h2⟩
    by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
      simp only [ha, hb, hc, hd, and_true, and_false, true_implies, false_implies, and_self] at h1 h2 ex ⊢
    · exact ex (n := 1) (m := 1) (k := 1) ![0] [] (profile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 3) (m := 1) (k := 1) ![0, 0, 0] [[(0, 2)], [(1, 0)]]
        (profile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 3) (m := 3) (k := 1) ![1, 2, 0] [[(2, 1)], [(1, 0)]]
        (profile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 4) (m := 3) (k := 1) ![0, 1, 2, 2] [[(1, 3)], [(2, 0)]]
        (profile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 4) (m := 3) (k := 1) ![2, 1, 1, 0] [[(0, 2), (3, 2)], [(1, 0)]]
        (profile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 4) (m := 3) (k := 1) ![1, 0, 2, 2] [[(1, 2), (3, 0)], [(1, 0)]]
        (profile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 4) (m := 3) (k := 1) ![0, 2, 1, 1] [[(0, 2), (3, 1)], [(0, 2), (0, 3)]]
        (profile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 4) (m := 3) (k := 1) ![0, 0, 1, 2] [[(1, 2), (3, 0)], [(2, 3), (3, 2)]]
        (profile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 4) (m := 3) (k := 1) ![0, 2, 0, 1] [[], [(0, 3), (1, 2)]]
        (profile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 4) (m := 3) (k := 2) ![2, 0, 1, 2] [[(0, 1), (1, 3), (2, 3)], [(3, 3)], [(0, 2)]]
        (profile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 4) (m := 3) (k := 1) ![0, 0, 1, 2] [[(1, 2), (3, 0)], [(2, 0), (2, 2)]]
        (profile_of_tables _ _ (by decide +kernel) (by decide +kernel))
    · exact ex (n := 4) (m := 3) (k := 1) ![0, 2, 1, 0] [[(0, 2), (1, 3)], [(2, 1)]]
        (profile_of_tables _ _ (by decide +kernel) (by decide +kernel))

end Cascade.Relational.Pooled

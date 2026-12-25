import Mathlib.Logic.Relation
import Mathlib.Data.List.Chain
import Mathlib.Data.Set.Lattice.Disjoint

/-!
# Routes common to every member of a family, and routes under a change

A route, given by its list of stops, is common to all members of a family of step relations iff it is a route of their
intersection (`isChain_forall_iff`); so one exists iff the intersection reaches (`common_iff`).  Members that each
connect two ends need have no common route: `Cascade.Excursion.Disjunctive.inter_not_exact`.

When a step relation `r` is changed to `r'` keeping every step that does not touch the place `m` (`KeepsAway`), a
route between ends other than `m` whose intermediate stops avoid `m` survives (`survives_of_avoiding`), and of two
routes from one place through disjoint sets of stops, with no end at `m`, at least one survives (`one_survives`).  If
`r'` only removes steps and leaves none into `m`, and every route of at least one step from `a` to `b` had `m` among
its stops after `a`, no such route is left (`lost_of_all_through`).
-/

namespace Cascade.Excursion.Pooling.CommonRoutes

open Relation

section General
variable {X C : Type*}

theorem isChain_forall_iff {R : C → X → X → Prop} :
    ∀ l : List X, l.IsChain (fun x y => ∀ c, R c x y) ↔ ∀ c, l.IsChain (R c)
  | [] => by simp
  | [_] => by simp
  | _ :: y :: l => by simp only [List.isChain_cons_cons, isChain_forall_iff (y :: l), forall_and]

theorem common_iff (R : C → X → X → Prop) {a b : X} :
    (∃ l : List X, (a :: l).getLast (List.cons_ne_nil _ _) = b ∧ ∀ c, List.IsChain (R c) (a :: l)) ↔
      ReflTransGen (fun x y => ∀ c, R c x y) a b := by
  simp only [← isChain_forall_iff]
  exact ⟨fun ⟨l, hb, h⟩ => List.relationReflTransGen_of_exists_isChain_cons l h hb,
    fun h => let ⟨l, hl, hb⟩ := List.exists_isChain_cons_of_relationReflTransGen h; ⟨l, hb, hl⟩⟩

/-- Routes of at least one step from `a` to `b` whose every stop after `a` is in `I` or is `b`. -/
def Via (r : X → X → Prop) (I : Set X) (a b : X) : Prop :=
  TransGen (fun x y => r x y ∧ (y ∈ I ∨ y = b)) a b

/-- The change from `r` to `r'` keeps every step not touching `m`.  It may add steps. -/
def KeepsAway (r r' : X → X → Prop) (m : X) : Prop := ∀ x y, x ≠ m → y ≠ m → r x y → r' x y

theorem survives_of_avoiding {r r' : X → X → Prop} {I : Set X} {m a b : X} (hk : KeepsAway r r' m)
    (hI : m ∉ I) (ha : a ≠ m) (hb : b ≠ m) (h : Via r I a b) : Via r' I a b := by
  have ne : ∀ {y}, y ∈ I ∨ y = b → y ≠ m := by
    rintro y (hy | rfl) rfl
    exacts [hI hy, hb rfl]
  have key : ∀ z, TransGen (fun x y => r x y ∧ (y ∈ I ∨ y = b)) a z →
      TransGen (fun x y => r' x y ∧ (y ∈ I ∨ y = b)) a z ∧ z ≠ m := by
    intro z h
    induction h with
    | single h => exact ⟨.single ⟨hk _ _ ha (ne h.2) h.1, h.2⟩, ne h.2⟩
    | tail _ h ih => exact ⟨ih.1.tail ⟨hk _ _ ih.2 (ne h.2) h.1, h.2⟩, ne h.2⟩
  exact (key b h).1

theorem one_survives {r r' : X → X → Prop} {I J : Set X} {m a b c : X} (hk : KeepsAway r r' m)
    (hd : Disjoint I J) (ha : a ≠ m) (hb : b ≠ m) (hc : c ≠ m) (h1 : Via r I a b) (h2 : Via r J a c) :
    Via r' I a b ∨ Via r' J a c := by
  by_cases hm : m ∈ I
  · exact .inr (survives_of_avoiding hk (fun h => Set.disjoint_left.1 hd hm h) ha hc h2)
  · exact .inl (survives_of_avoiding hk hm ha hb h1)

theorem lost_of_all_through {r r' : X → X → Prop} {m a b : X} (hsub : ∀ x y, r' x y → r x y)
    (hin : ∀ x, ¬ r' x m) (hall : ¬ Via r {x | x ≠ m} a b) : ¬ TransGen r' a b := fun h =>
  hall (TransGen.mono (fun x y hxy => ⟨hsub x y hxy, .inl fun e : y = m => hin x (e ▸ hxy)⟩) _ _ h)

end General

end Cascade.Excursion.Pooling.CommonRoutes

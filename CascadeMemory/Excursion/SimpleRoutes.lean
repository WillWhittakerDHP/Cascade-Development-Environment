import Cascade.Excursion
import Mathlib.Data.Fintype.List
import Mathlib.Data.List.Chain

/-!
# The routes of a finite graph, listed

A walk exists exactly when a route without repeated vertices does (`exists_steps_iff_nodup`).  So for a relation `E`
inside a finite graph `G`, there is no walk of `E` from `a` to `b` iff every route of `G` without repeated vertices from
`a` to `b` has a step outside `E` (`no_steps_iff_routes_blocked`).
-/

set_option autoImplicit false

namespace Cascade.Excursion.SimpleRoutes

variable {V : Type} {E : V → V → Prop} {a b : V}

theorem exists_steps_iff_nodup :
    (∃ k, Steps E k a b) ↔ ∃ l : List V, l.Nodup ∧ l.IsChain E ∧ l.head? = some a ∧ l.getLast? = some b := by
  constructor
  · rintro ⟨k, w⟩
    induction w with
    | nil a => exact ⟨[a], by simp⟩
    | @cons k a m b h _ ih =>
      obtain ⟨l, hn, hl, hm, hb⟩ := ih
      by_cases ha : a ∈ l
      · obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
        exact ⟨a :: t, hn.of_append_right, hl.right_of_append, rfl, by simpa using hb⟩
      · exact ⟨a :: l, List.nodup_cons.2 ⟨ha, hn⟩, hl.cons (by simp [hm, h]), rfl, by
          cases l <;> simp_all⟩
  · rintro ⟨l, -, hl, ha, hb⟩
    induction l generalizing a with
    | nil => simp at ha
    | cons x l ih =>
      obtain rfl : x = a := by simpa using ha
      cases l with
      | nil => obtain rfl : x = b := by simpa using hb
               exact ⟨0, .nil _⟩
      | cons y l =>
        obtain ⟨h, hl⟩ := List.isChain_cons_cons.1 hl
        obtain ⟨k, w⟩ := ih hl rfl (by simpa using hb)
        exact ⟨k + 1, .cons h w⟩

/-- The routes of `G` from `a` to `b` that repeat no vertex. -/
def simpleRoutes [Fintype V] [DecidableEq V] (G : V → V → Prop) [DecidableRel G] (a b : V) :
    Finset {l : List V // l.Nodup} :=
  {l | l.1.IsChain G ∧ l.1.head? = some a ∧ l.1.getLast? = some b}

theorem no_steps_iff_routes_blocked [Fintype V] [DecidableEq V] {G : V → V → Prop} [DecidableRel G]
    (h : ∀ x y, E x y → G x y) :
    (¬ ∃ k, Steps E k a b) ↔ ∀ l ∈ simpleRoutes G a b, ¬ l.1.IsChain E := by
  rw [exists_steps_iff_nodup]
  simp only [simpleRoutes, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.forall, not_exists, not_and]
  exact ⟨fun H l hn ⟨_, ha, hb⟩ hl => H l hn hl ha hb, fun H l hn hl ha hb => H l hn ⟨hl.imp h, ha, hb⟩ hl⟩

end Cascade.Excursion.SimpleRoutes

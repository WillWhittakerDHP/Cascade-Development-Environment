import CascadeMemory.Form.Graph.Certificates.QuotientWalks

/-!
# Merging two ports into one vertex

Let `g` identify `p` and `q` and nothing else.  In the merged graph `b` is within `n` steps
of `a` iff it is so in `E`, or some route into `p` or `q` and some route out of the other have at most `n` steps
together (`reachLe_merge_iff`).  The merge therefore adds no bounded verdict
between `a` and `b` exactly when no such pair of routes is shorter than every route from `a` to `b`
(`merge_reachLe_exact_iff`).  Adding a free step `p → q` is another operation: it goes one way and counts as a step
(`reachLe_add_iff`).  For unbounded reachability between all vertices the condition is that `p` and `q` reach each other
(`Cascade.Relational.zoom_exact_iff`).
-/

set_option autoImplicit false

namespace Cascade.Form.Graph.Certificates.TranslatedObservation

open Abstraction (zoomRel)
open QuotientWalks (nreach_zoom)

variable {V W : Type} {E : V → V → Prop} {g : V → W} {p q : V}

theorem reachLe_merge_iff (hg : ∀ x y, g x = g y ↔ x = y ∨ x = p ∧ y = q ∨ x = q ∧ y = p) {a b : V} {n : ℕ} :
    ReachLe (zoomRel E g) (g a) (g b) n ↔ ReachLe E a b n ∨
      ∃ m k, (NReach E m a p ∧ NReach E k q b ∨ NReach E m a q ∧ NReach E k p b) ∧ m + k ≤ n := by
  have hpq : g p = g q := (hg p q).2 (.inr (.inl ⟨rfl, rfl⟩))
  constructor
  · rintro ⟨l, hl, h⟩
    induction l generalizing a n with
    | zero =>
      obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := (hg a b).1 h
      · exact .inl ⟨0, hl, rfl⟩
      · exact .inr ⟨0, 0, .inl ⟨rfl, rfl⟩, hl⟩
      · exact .inr ⟨0, 0, .inr ⟨rfl, rfl⟩, hl⟩
    | succ l ih =>
      obtain ⟨_, ⟨u, v, hu, rfl, e⟩, h⟩ := h
      obtain ⟨m, hm, h⟩ | ⟨m, k, ⟨h1, h2⟩ | ⟨h1, h2⟩, hn⟩ := ih le_rfl h <;>
        obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := (hg u a).1 hu
      · exact .inl ⟨m + 1, by omega, v, e, h⟩
      · exact .inr ⟨0, m + 1, .inr ⟨rfl, v, e, h⟩, by omega⟩
      · exact .inr ⟨0, m + 1, .inl ⟨rfl, v, e, h⟩, by omega⟩
      · exact .inr ⟨m + 1, k, .inl ⟨⟨v, e, h1⟩, h2⟩, by omega⟩
      · exact .inl ⟨k, by omega, h2⟩
      · exact .inr ⟨0, k, .inl ⟨rfl, h2⟩, by omega⟩
      · exact .inr ⟨m + 1, k, .inr ⟨⟨v, e, h1⟩, h2⟩, by omega⟩
      · exact .inr ⟨0, k, .inr ⟨rfl, h2⟩, by omega⟩
      · exact .inl ⟨k, by omega, h2⟩
  · rintro (⟨m, hm, h⟩ | ⟨m, k, ⟨h1, h2⟩ | ⟨h1, h2⟩, hn⟩)
    · exact ⟨m, hm, nreach_zoom h⟩
    · exact ⟨m + k, hn, (nreach_zoom h1).trans (hpq ▸ nreach_zoom h2)⟩
    · exact ⟨m + k, hn, (nreach_zoom h1).trans (hpq ▸ nreach_zoom h2)⟩

theorem merge_reachLe_exact_iff (hg : ∀ x y, g x = g y ↔ x = y ∨ x = p ∧ y = q ∨ x = q ∧ y = p) (a b : V) :
    (∀ n, ReachLe (zoomRel E g) (g a) (g b) n ↔ ReachLe E a b n) ↔
      ∀ m k, NReach E m a p ∧ NReach E k q b ∨ NReach E m a q ∧ NReach E k p b → ReachLe E a b (m + k) := by
  refine ⟨fun h m k hr => (h _).1 ((reachLe_merge_iff hg).2 (.inr ⟨m, k, hr, le_rfl⟩)), fun h n => ?_⟩
  refine (reachLe_merge_iff hg).trans ⟨?_, .inl⟩
  rintro (h' | ⟨m, k, hr, hn⟩)
  · exact h'
  · obtain ⟨l, hl, hr⟩ := h m k hr
    exact ⟨l, hl.trans hn, hr⟩

end Cascade.Form.Graph.Certificates.TranslatedObservation

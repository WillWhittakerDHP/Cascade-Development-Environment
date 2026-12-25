import Mathlib.Data.List.Basic

/-!
# Filters by support

Let `p X e` and `q X e` say that the element `e` of a list is supported by the elements in `X`.  If support in the sense
of `q` grows with `X`, implies support in the sense of `p`, and is kept when `X` is cut down to its `p`-supported
elements, then filtering by `p` first changes nothing in the result of filtering by `q` (`filter_support`).  So a list
cut down for a broader question can be cut down again for a narrower one.
-/

set_option autoImplicit false

namespace Cascade.Form.Graph.Certificates

theorem filter_support {α : Type*} (p q : List α → α → Bool)
    (mono : ∀ X Y : List α, (∀ x ∈ X, x ∈ Y) → ∀ e, q X e = true → q Y e = true)
    (ret : ∀ X e, e ∈ X → q X e = true → q (X.filter (p X)) e = true)
    (le : ∀ X e, q X e = true → p X e = true)
    (es : List α) : (es.filter (p es)).filter (q (es.filter (p es))) = es.filter (q es) := by
  rw [List.filter_filter]
  refine List.filter_congr fun e he => Bool.eq_iff_iff.2 ?_
  rw [Bool.and_eq_true]
  constructor
  · intro h
    exact mono _ _ (fun x hx => (List.mem_filter.1 hx).1) e h.1
  · exact fun h => ⟨ret es e he h, le es e h⟩

end Cascade.Form.Graph.Certificates

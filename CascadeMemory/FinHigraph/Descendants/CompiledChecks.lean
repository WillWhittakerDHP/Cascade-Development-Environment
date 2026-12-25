import Cascade.Org
import CascadeMemory.Inquiry.Wanted

/-!
# The heights and owners of the compiled admission checks

The compiled forms of the acyclicity check, of the strict disjointness clause and of atomic disjointness fall back on
the check they replace only if a single pass fails.  On a well-formed organization the owners pass (`ownerOf_eq`).
`heightsFast_decreases` states, without proof, that the heights pass on every acyclic containment.
-/

set_option autoImplicit false

namespace Cascade.FinHigraph.Descendants

theorem ownerOf_eq (O : Org) (h : O.wellFormed = true) {x : Fin O.n} (hx : O.H.sub x = []) {b : ℕ} (hb : b ∈ O.μ x) :
    O.ownerOf[b]? = some x.val := by
  have inner : ∀ (l : List ℕ) (m : Std.HashMap ℕ ℕ) (k : ℕ),
      (l.foldl (fun m b => m.insert b k) m)[b]? = if b ∈ l then some k else m[b]? := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      intro m k
      rw [List.foldl_cons, ih, Std.HashMap.getElem?_insert]
      by_cases h1 : b ∈ l <;> by_cases h2 : c = b <;> simp [h1, h2]
      intro e; exact absurd e.symm h2
  have outer : ∀ (l : List (Fin O.n)) (m : Std.HashMap ℕ ℕ), (m[b]? = some x.val ∨ x ∈ l) →
      (l.foldl (fun m x => if (O.H.sub x).isEmpty then (O.μ x).foldl (fun m b => m.insert b x.val) m else m) m)[b]? =
        some x.val := by
    intro l
    induction l with
    | nil => intro m h; simpa using h
    | cons y l ih =>
      intro m h'
      rw [List.foldl_cons]
      apply ih
      by_cases hxl : x ∈ l
      · exact .inr hxl
      left
      by_cases e : y = x
      · subst e; simp [hx, inner, hb]
      · have hm := h'.resolve_right (by simp [hxl, Ne.symm e])
        by_cases hy : O.H.sub y = []
        · simp [hy, inner, O.atomic_disjoint h (Ne.symm e) hx hy hb, hm]
        · simp [hy, hm]
  exact outer _ _ (.inr (List.mem_finRange x))

def heightsFast_decreases : Cascade.Wanted :=
  ⟨∀ (n : ℕ) (H : FinHigraph n), H.acyclicCheck = true → H.RankOK fun x => H.heightsFast.getD x.val 0⟩

end Cascade.FinHigraph.Descendants

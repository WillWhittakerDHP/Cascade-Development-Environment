import Cascade.Excursion
import Cascade.Frontier
import Mathlib.Data.Set.Card
import CascadeMemory.Inquiry.Wanted

/-!
# Links along gated edges, with a narrow frontier

`Linked` is reachability within a step bound along edges whose gates hold.  The wanted statement `gatedLinks_narrow`
is that auxiliary bits define it by constraints of polynomial size with, when the gates of any two edges are equal or
have no variable in common, an order of the variables of polynomial width.  Polynomial size alone is
`exists_linked_constraints`.
-/

set_option autoImplicit false

namespace Cascade.Ground
open G

/-- Some walk of at least one and at most `ℓ` of the edges `es`, each a source, a target and a gate, goes from `a` to
`z`, with every gate on it true under `w`. -/
def Linked {n : ℕ} (es : List (Fin n × Fin n × G)) (ℓ : ℕ) (w : GV → ℕ) (a z : Fin n) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ ℓ ∧
    Excursion.Steps (fun x y => ∃ e ∈ es, e.1 = x ∧ e.2.1 = y ∧ e.2.2.eval w = true) k a z

def gatedLinks_narrow : Cascade.Wanted := ⟨
  ∃ c : ℕ, ∀ (n ℓ : ℕ) (es : List (Fin n × Fin n × G)), (∀ e ∈ es, ∀ u ∈ e.2.2.vars, ∀ j, u ≠ .aux j) →
    ∃ (vs : List GV) (cs : List G) (r : Fin n → Fin n → ℕ),
      vs.Nodup ∧ (∀ g ∈ cs, ∀ u ∈ g.vars, u ∈ vs) ∧
      (∀ w : GV → ℕ, ∃ w' : GV → ℕ, (∀ u, (∀ j, u ≠ .aux j) → w' u = w u) ∧ (∀ j, w' (.aux j) ∈ [0, 1]) ∧
        ∀ g ∈ cs, g.eval w' = true) ∧
      (∀ w : GV → ℕ, (∀ g ∈ cs, g.eval w = true) → ∀ a z, w (.aux (r a z)) ≠ 0 ↔ Linked es ℓ w a z) ∧
      (cs.map size).sum ≤ (n + ℓ + (es.map fun e => e.2.2.size).sum + 2) ^ c ∧
      ((∀ e ∈ es, ∀ e' ∈ es, e.2.2 = e'.2.2 ∨ e.2.2.vars.Disjoint e'.2.2.vars) →
        ∀ g, (∀ e ∈ es, e.2.2.size ≤ g) → ∀ i,
          {u | Frontier.Problem.Needed ⟨vs, fun _ => [0, 1], cs, fun u => decide (∃ a z, u = .aux (r a z))⟩
            (vs.take i) u}.ncard ≤ (n + ℓ + g + 2) ^ c)⟩

end Cascade.Ground

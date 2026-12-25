import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic

/-!
# No values fixed in advance for every orthogonal basis

No assignment of one truth value to each integer vector in dimension four is true at exactly one member of every
orthogonal basis (`no_noncontextual_values`): the Kochen–Specker theorem, here by eighteen vectors that each lie in two
of nine bases.

The bases are those of A. Cabello, J. M. Estebaranz and G. García-Alcaine, *Bell-Kochen-Specker theorem: a proof with
18 vectors*, Phys. Lett. A 212 (1996) 183 (SRC-0338, arXiv quant-ph/9706009v1, eqs. (1)-(9), pp. 1-2), who show that
already these vectors have no such assignment; `Cascade.Choice.Transversal.Redescription.no_noncontextual_values` states
it for assignments to all integer vectors.
-/

set_option autoImplicit false

namespace Cascade.Choice.Transversal.Redescription

theorem no_noncontextual_values : ¬ ∃ v : (Fin 4 → ℤ) → Bool, ∀ b : Fin 4 → Fin 4 → ℤ, (∀ i, b i ≠ 0) →
    (∀ i j, i ≠ j → b i ⬝ᵥ b j = 0) → ∃! i, v (b i) = true := by
  rintro ⟨v, h⟩
  have key (b : Fin 4 → Fin 4 → ℤ) (h0 : ∀ i, b i ≠ 0) (h1 : ∀ i j, i ≠ j → b i ⬝ᵥ b j = 0) :
      (v (b 0)).toNat + (v (b 1)).toNat + (v (b 2)).toNat + (v (b 3)).toNat = 1 := by
    have hw : ∀ w : Fin 4 → Bool, (∃! i, w i = true) →
        (w 0).toNat + (w 1).toNat + (w 2).toNat + (w 3).toNat = 1 := by
      simp only [ExistsUnique]; decide
    exact hw _ (h b h0 h1)
  have h1 := key ![![0,0,0,1], ![0,0,1,0], ![1,1,0,0], ![1,-1,0,0]] (by decide) (by decide)
  have h2 := key ![![0,0,0,1], ![0,1,0,0], ![1,0,1,0], ![1,0,-1,0]] (by decide) (by decide)
  have h3 := key ![![1,-1,1,-1], ![1,-1,-1,1], ![1,1,0,0], ![0,0,1,1]] (by decide) (by decide)
  have h4 := key ![![1,-1,1,-1], ![1,1,1,1], ![1,0,-1,0], ![0,1,0,-1]] (by decide) (by decide)
  have h5 := key ![![0,0,1,0], ![0,1,0,0], ![1,0,0,1], ![1,0,0,-1]] (by decide) (by decide)
  have h6 := key ![![1,-1,-1,1], ![1,1,1,1], ![1,0,0,-1], ![0,1,-1,0]] (by decide) (by decide)
  have h7 := key ![![1,1,-1,1], ![1,1,1,-1], ![1,-1,0,0], ![0,0,1,1]] (by decide) (by decide)
  have h8 := key ![![1,1,-1,1], ![-1,1,1,1], ![1,0,1,0], ![0,1,0,-1]] (by decide) (by decide)
  have h9 := key ![![1,1,1,-1], ![-1,1,1,1], ![1,0,0,1], ![0,1,-1,0]] (by decide) (by decide)
  simp only [Matrix.cons_val] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  omega

end Cascade.Choice.Transversal.Redescription

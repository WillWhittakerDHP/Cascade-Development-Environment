import Organization.Atoms
import Cascade.Reference.Supplier

/-!
# Asking whether a whole reaches a bearer

The atom `reaches t Y ℓ` says that what `t` denotes reaches the whole `Y` within `ℓ` edges.  Reversing the edges of an
organization turns it into its forward counterpart, that `Y` reaches what `t` denotes (`reaches_reversed`).  One
supplier can give both, with a second whole `n + Y` read in the reversed organization for each blob `Y` of an
organization with `n` blobs (`reaches_twoWay`).  Questions about the original wholes keep their verdicts
(`semanticAnswerA_twoWay`).
-/

set_option autoImplicit false

namespace Cascade.Reference
open FinHigraph

/-- The organization with every edge reversed. -/
def reversed (O : Org) : Org := ⟨O.n, { O.H with edge := O.H.edge.map Prod.swap }, O.μ⟩

theorem walk_reversed {O : Org} {k : ℕ} {x y : Fin O.n} : (reversed O).H.Walk k x y ↔ O.H.Walk k y x := by
  have rev {H H' : FinHigraph O.n} (h : ∀ a b, (a, b) ∈ H.edge → (b, a) ∈ H'.edge) {k x y} (w : H.Walk k x y) :
      H'.Walk k y x := by
    have cons {k a b c} (e : (a, b) ∈ H'.edge) (w : H'.Walk k b c) : H'.Walk (k + 1) a c := by
      induction w with
      | nil => exact .snoc (.nil a) e
      | snoc _ e' ih => exact .snoc (ih e) e'
    induction w with
    | nil => exact .nil _
    | snoc _ e ih => exact cons (h _ _ e) ih
  exact ⟨rev (by simp [reversed]), rev (by simp [reversed])⟩

theorem reaches_reversed {O : Org} {b ℓ : ℕ} {Y : Fin O.n} : (reversed O).atoms.reaches b Y ℓ ↔
    ∃ y a : Fin O.n, O.H.sub y = [] ∧ b ∈ O.μ y ∧ O.H.SubStar a y ∧ ∃ k ≤ ℓ, O.H.Walk k Y a := by
  simp only [← walk_reversed (O := O)]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Y.2, h⟩⟩

/-- The supplier of an organization with a further whole `O.n + Y` for each blob `Y`, reached by the bearers that `Y`
reaches. -/
def twoWay (O : Org) : Atoms :=
  { O.atoms with reaches := (fun b X ℓ => O.atoms.reaches b X ℓ ∨
      ∃ Y : Fin O.n, X = O.n + Y ∧ (reversed O).atoms.reaches b Y ℓ) }

theorem reaches_twoWay {O : Org} {b ℓ : ℕ} {Y : Fin O.n} :
    (twoWay O).reaches b (O.n + Y) ℓ ↔ (reversed O).atoms.reaches b Y ℓ := by
  constructor
  · rintro (⟨h, -⟩ | ⟨Z, e, h⟩)
    · omega
    · rwa [show Y = Z from Fin.ext (by omega)]
  · exact fun h => .inr ⟨Y, rfl, h⟩

theorem semanticAnswerA_twoWay (O : Org) (I : InputA) (q : Question) (h : ∀ k ∈ relevantKeys I q, k.whole < O.n) :
    semanticAnswerA (twoWay O) I q = semanticAnswerA O.atoms I q := by
  refine semanticAnswerA_congr fun k hk b _ => ?_
  have := h k hk
  cases k <;> try exact Iff.rfl
  exact or_iff_left (by rintro ⟨Y, rfl, -⟩; simp [Key.whole] at this)

end Cascade.Reference

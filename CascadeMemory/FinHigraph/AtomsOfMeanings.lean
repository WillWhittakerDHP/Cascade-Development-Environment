import Cascade.Correspondence.Harel

/-!
# Entries of the ordered meanings of a blob

A bearer that occurs, at any depth, in a value of the ordered meaning of a blob is a constituent of the blob
(`constituent_of_entry`).  In particular an atom of the meaning is one (`constituent_of_means_atom`).
-/

set_option autoImplicit false

namespace Cascade.FinHigraph

open Correspondence.Harel

theorem constituent_of_entry {n : ℕ} {D : Type} (H : FinHigraph n) (μ : Fin n → List D) {x : Fin n} {b : D}
    {v : Value D}
    (hv : OrdMeans H μ x v) (hb : b ∈ entries v) : ConstituentOf H μ x b := by
  revert hb
  induction hv using OrdMeans.rec
    (motive_2 := fun x cs vs _ => b ∈ entriesList vs → ∃ y ∈ H.sub x, ConstituentOf H μ y b) with
  | atom h0 hd => rintro ⟨⟩; exact ⟨_, .refl, h0, hd⟩
  | union _ _ hy _ ih => intro hbv; obtain ⟨a, ha, h⟩ := ih hbv; exact ⟨a, .head hy ha, h⟩
  | prod _ _ ih => intro hbv; obtain ⟨y, hy, a, ha, h⟩ := ih hbv; exact ⟨a, .head hy ha, h⟩
  | nil => rename_i h; exact h.elim
  | cons hy _ _ ih ih' => rename_i h; exact Or.elim h (fun h => ⟨_, H.mem_sub_of_mem_component hy, ih h⟩) ih'

theorem constituent_of_means_atom {D : Type} {n : ℕ} (H : FinHigraph n) (μ : Fin n → List D) {x : Fin n} {b : D}
    (h : OrdMeans H μ x (.atom b)) : ConstituentOf H μ x b :=
  constituent_of_entry H μ h rfl

end Cascade.FinHigraph

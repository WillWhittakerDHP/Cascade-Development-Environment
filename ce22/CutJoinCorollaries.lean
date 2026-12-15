import ce22.CutJoin

namespace CE22
open Cascade.Assembly Cascade.TreeFamily

/-- **`Form.Pres.Open.Cut.fibre_product` is (G1) applied to `Form.Pres.Open.Cut.amalg`.** -/
theorem fibre_product_from_G1 {R : Form.Pres} (C : Form.Pres.Open.Cut R) (nm : ℕ → Form.Pres.Open.Side) :
    (fun G => (C.ins G, C.out G)) '' C.fam nm =
      join (C.ins '' C.fam nm) (C.out '' C.fam nm) (fun x y => C.face x = C.face y) :=
  (image_eq_join_iff_amalg (C.pre nm)).2 (C.amalg nm)

/-- **The edge join is the root-cut join with the edge's compatibility moved into the inside half.**
The inside half of the root cut that puts the first child alone on the inside carries the root
value `p`; the edge's compatibility `c p a` becomes a condition on that half, and the two halves
then meet by equality of root values. -/
theorem edge_join_iff_root_join {α : Type} (vals : List α) (c : α → α → Bool) (t : Tree α)
    (rest : Forest α) (p a : α) (ka ra : Labels α) :
    ((a, ka), (p, ra)) ∈ join {x | t.Fits x} {y | (⟨vals, rest⟩ : Tree α).Fits y}
        (fun x y => c y.1 x.1 = true) ↔
      (((p, Labels.cons a ka .nil), (p, ra)) ∈
        join {x | (⟨vals, Forest.cons c t.vals t.kids .nil⟩ : Tree α).Fits x}
          {y | (⟨vals, rest⟩ : Tree α).Fits y} (fun x y => x.1 = y.1)) := by
  simp only [join, Set.mem_ofPred_eq, Tree.Fits, Forest.Fits]
  tauto

end CE22

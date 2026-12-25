import Form.OpenGlue
import Organization.Rival
import Mathlib.Tactic

/-!
# Representatives of completions along a cut, and the map to pairs of parts

The disciplined completions of one naming have together the same route functions as all completions
(`normalized_profile_image`).

The map from a disciplined family to compatible pairs of parts is onto (`Form.Pres.Open.Cut.fibre_product`), but it is
not injective when a completion of the family has a connection: listing a connection twice gives a different completion
with the same two parts (`parts_forget_repetition`).
-/

namespace Cascade.Form.OpenGlue.Cuts
open _root_.Form Form.Pres.Open

theorem normalized_profile_image {R : Pres} (C : Cut R) {N : Nat}
    (hN : ∀ x ∈ R.refs, x < N) :
    R.Ans '' {G | R.Completes G} = R.Ans '' C.fam (C.stdName N) := by
  ext q
  constructor
  · rintro ⟨G,hG,rfl⟩
    obtain ⟨_,hd,hc,all⟩ := C.normalize hN hG
    exact ⟨_,⟨hc,hd⟩,funext fun S => funext fun T => funext fun n => propext (all S T n)⟩
  · rintro ⟨G,⟨hG,_⟩,rfl⟩
    exact ⟨G,hG,rfl⟩

theorem parts_forget_repetition {R : Pres} (C : Cut R) (nm : Nat → Side)
    {G : Comp} (hG : G ∈ C.fam nm) {e : Edge} (he : e ∈ G.E) :
    ∃ H ∈ C.fam nm, H ≠ G ∧ C.ins H = C.ins G ∧ C.out H = C.out G := by
  let H : Comp := ⟨G.leaves,G.owner,e :: G.E⟩
  have ec := hG.1.edges e he
  have hc : R.Completes H := Organization.Rival.completes_addEdge hG.1 ec.1 ec.2 (hG.1.lic e he)
  have same : ∀ f, f ∈ H.E ↔ f ∈ G.E := by
    intro f
    change f ∈ e :: G.E ↔ _
    simp only [List.mem_cons]
    constructor
    · rintro (rfl | h)
      · exact he
      · exact h
    · exact Or.inr
  refine ⟨H,⟨hc,hG.2⟩,?_,?_,?_⟩
  · intro h
    have len := congrArg (fun F : Comp => F.E.length) h
    change (e :: G.E).length = G.E.length at len
    simp at len
  · unfold Cut.ins
    congr 1
    ext f
    change (f ∈ H.E ∧ C.InEdge G f) ↔ _
    rw [same]
    rfl
  · unfold Cut.out
    congr 1
    ext f
    change (f ∈ H.E ∧ ¬ C.InEdge G f) ↔ _
    rw [same]
    rfl

end Cascade.Form.OpenGlue.Cuts

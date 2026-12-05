import Form.OpenGlue
import Organization.Rival
import Mathlib.Tactic

/-! First Draft D1. Check which set of observations has a single representative,
and distinguish surjectivity onto pairs of parts from literal injectivity. -/
namespace FirstDraftRecovery.Cut
open Form Form.Pres.Open

abbrev RouteProfile := List Nat → List Nat → Nat → Prop
def routes (R : Pres) (G : Comp) : RouteProfile := R.Ans G

/-- A single disciplined representative preserves a completion's entire route function. -/
theorem normalized_profile_image {R : Pres} (C : Cut R) {N : Nat}
    (hN : ∀ x ∈ R.refs, x < N) :
    (routes R) '' {G | R.Completes G} = (routes R) '' C.fam (C.stdName N) := by
  ext q
  constructor
  · rintro ⟨G,hG,rfl⟩
    obtain ⟨_,hd,hc,all⟩ := C.normalize hN hG
    exact ⟨_,⟨hc,hd⟩,funext fun S => funext fun T => funext fun n => propext (all S T n)⟩
  · rintro ⟨G,⟨hG,_⟩,rfl⟩
    exact ⟨G,hG,rfl⟩

/-- Repeated listing of an existing edge changes the raw completion but leaves
both observed parts identical. The result applies inside any disciplined family with an edge. -/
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

end FirstDraftRecovery.Cut

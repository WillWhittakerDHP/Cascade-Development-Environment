import CascadeMemory.Assembly.Compatibility.BeckChevalley
import CascadeMemory.Organization.Correspondence.Composites

/-!
# Two readings of the back conditions

On maps, `Back f S` says that transport commutes with composition by `S` whatever relation stands on the left.
For a correspondence, `CBack C S` is the Beck–Chevalley condition of a square of sets: the incidences `(b, x)` of `C`
and the pairs related by `transR C S`, over their first coarse element.  Nothing is asked of co-participation, so
this includes correspondences where it is not transitive, such as a seam.
-/

set_option autoImplicit false

namespace Cascade.Organization.Correspondence.Composites
open Cascade.Relational _root_.Organization.Correspondence Cascade.Assembly.Compatibility.BeckChevalley

variable {A B : Type}

theorem back_iff_all_left (f : A → B) (S : A → A → Prop) :
    Back f S ↔ ∀ (R : A → A → Prop) x z, comp (push f R) (push f S) x z → push f (comp R S) x z := by
  rw [← cback_graph_iff, right_back_iff_all_left]
  simp only [comp, transR_graph]

theorem cback_iff_beckChevalley (C : A → B → Prop) (S : A → A → Prop) :
    CBack C S ↔ BeckChevalley
      (A := {t : (A × B) × (A × B) // C t.1.1 t.1.2 ∧ S t.1.1 t.2.1 ∧ C t.2.1 t.2.2})
      (X := {e : A × B // C e.1 e.2}) (Y := {q : B × B // transR C S q.1 q.2})
      (fun t => ⟨t.1.1, t.2.1⟩) (fun t => ⟨(t.1.1.2, t.1.2.2), t.1.1.1, t.1.2.1, t.2.1, t.2.2.2, t.2.2.1⟩)
      (fun e => e.1.2) (fun q => q.1.1) := by
  rw [bc_iff_weakPullback]
  constructor
  · rintro h
    refine ⟨fun _ => rfl, ?_⟩
    rintro ⟨⟨b, x⟩, hb⟩ ⟨⟨x', z⟩, b', c, hb', hc, hs⟩ (rfl : x = x')
    obtain ⟨c', hs', hc'⟩ := h b b' c z ⟨x, hb, hb'⟩ hs hc
    exact ⟨⟨((b, x), (c', z)), hb, hs', hc'⟩, rfl, rfl⟩
  · rintro ⟨-, h⟩ b b' c z ⟨x, hb, hb'⟩ hs hc
    obtain ⟨⟨⟨⟨b₁, x₁⟩, ⟨c', z'⟩⟩, h1, h2, h3⟩, e, e'⟩ := h ⟨(b, x), hb⟩ ⟨(x, z), b', c, hb', hc, hs⟩ rfl
    cases congrArg Subtype.val e
    cases congrArg Subtype.val e'
    exact ⟨c', h2, h3⟩

end Cascade.Organization.Correspondence.Composites

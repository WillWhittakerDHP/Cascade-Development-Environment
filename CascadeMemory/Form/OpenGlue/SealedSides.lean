import Form.OpenGlue

/-!
# Sides that no licensed connection crosses

Assign a side to each holder of a presentation, and count a leaf without an owner as outside.  If the presentation
licenses no connection, in either direction, between an inside holder and an outside one or an unowned leaf, then in
every completion an edge with one end inside does not have its other end outside (`sealed_edge_of_sides`).  No condition
is put on the interface.
-/

set_option autoImplicit false

namespace Cascade.Form.OpenGlue
open _root_.Form _root_.Form.Pres _root_.Form.Pres.Open

theorem sealed_edge_of_sides {R : Pres} (s : ℕ → Side)
    (ext : ∀ o ∈ R.holders, s o = .ins → R.lic (some o) none = false ∧ R.lic none (some o) = false)
    (out : ∀ o ∈ R.holders, s o = .ins → ∀ o' ∈ R.holders, s o' = .out →
      R.lic (some o) (some o') = false ∧ R.lic (some o') (some o) = false)
    {G : Comp} (hG : R.Completes G) {e : Edge} (he : e ∈ G.E) :
    let cls := fun a => ((G.owner a).map s).getD .out
    (cls e.1 = .ins → cls e.2 ≠ .out) ∧ (cls e.2 = .ins → cls e.1 ≠ .out) := by
  intro cls
  have hl := hG.lic e he
  have hle := hG.edges e he
  have key : ∀ a ∈ G.leaves, ∀ b ∈ G.leaves, cls a = .ins → cls b = .out →
      R.lic (G.owner a) (G.owner b) = false ∧ R.lic (G.owner b) (G.owner a) = false := by
    intro a ha b hb h1 h2
    cases ho : G.owner a with
    | none => simp [cls, ho] at h1
    | some o =>
      have hoH := R.mem_holders.2 (hG.own a ha o ho).1
      have hs : s o = .ins := by simpa [cls, ho] using h1
      cases ho' : G.owner b with
      | none => exact ext o hoH hs
      | some o' =>
        exact out o hoH hs o' (R.mem_holders.2 (hG.own b hb o' ho').1) (by simpa [cls, ho'] using h2)
  constructor
  · intro h1 h2; rw [(key _ hle.1 _ hle.2 h1 h2).1] at hl; cases hl
  · intro h1 h2; rw [(key _ hle.2 _ hle.1 h1 h2).2] at hl; cases hl

end Cascade.Form.OpenGlue

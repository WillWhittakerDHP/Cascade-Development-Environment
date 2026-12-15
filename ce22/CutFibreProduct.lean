import Form.OpenGlue

/-!
CE-22 (proposal C3/C4 support). At a sealed cut with a naming discipline, the released
`Form.Pres.Open.Cut.fibre_product` (image = join of the family's own projections over face
values) is equivalent to `Amalg (C.pre nm)`. This is the projection case of B002's
`image_eq_join_iff` (h2m89gmt item 4), proved here directly against release 1.0.1 because the
B002 declarations are not in the release.
-/

namespace CE22

open Form Form.Pres Form.Pres.Open

theorem cut_fibre_product_iff_amalg {R : Form.Pres} (C : Form.Pres.Open.Cut R)
    (nm : Nat → Form.Pres.Open.Side) :
    ((fun G => (C.ins G, C.out G)) '' C.fam nm =
      Cascade.Assembly.join (C.ins '' C.fam nm) (C.out '' C.fam nm)
        (fun x y => C.face x = C.face y)) ↔
    Cascade.Assembly.Amalg (C.pre nm) := by
  constructor
  · intro h G₁ hG₁ G₂ hG₂ he
    have hmem : (C.ins G₁, C.out G₂) ∈
        Cascade.Assembly.join (C.ins '' C.fam nm) (C.out '' C.fam nm)
          (fun x y => C.face x = C.face y) :=
      ⟨⟨G₁, hG₁, rfl⟩, ⟨G₂, hG₂, rfl⟩, he⟩
    rw [← h] at hmem
    obtain ⟨G, hG, e⟩ := hmem
    simp only [Prod.mk.injEq] at e
    exact ⟨G, hG, e.1, e.2⟩
  · -- uses only the Amalg hypothesis and face compatibility, not `C.amalg`
    intro ha
    ext ⟨x, y⟩
    simp only [Set.mem_image, Cascade.Assembly.join, Set.mem_setOf_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨G, hG, rfl, rfl⟩; exact ⟨⟨G, hG, rfl⟩, ⟨G, hG, rfl⟩, C.face_compat G⟩
    · rintro ⟨⟨G₁, hG₁, rfl⟩, ⟨G₂, hG₂, rfl⟩, he⟩
      obtain ⟨G, hG, e1, e2⟩ := ha G₁ hG₁ G₂ hG₂ he
      exact ⟨G, hG, e1, e2⟩

/-- Consequently the released `fibre_product` is `Cut.amalg` transported along this equivalence. -/
theorem cut_fibre_product_of_amalg {R : Form.Pres} (C : Form.Pres.Open.Cut R)
    (nm : Nat → Form.Pres.Open.Side) :
    (fun G => (C.ins G, C.out G)) '' C.fam nm =
      Cascade.Assembly.join (C.ins '' C.fam nm) (C.out '' C.fam nm)
        (fun x y => C.face x = C.face y) :=
  (cut_fibre_product_iff_amalg C nm).2 (C.amalg nm)

end CE22

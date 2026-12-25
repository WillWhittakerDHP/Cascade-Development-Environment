import CascadeMemory.Reorganization.Refinement.Directional

/-!
# The premises on children, orthogonality, labels and edges compose

Composition of the premises of `Directional` along `g : O → O'` and `g' : O' → O''`.  `NoNewOrthogonality` composes when
the second step also keeps children and orthogonality status, `KeepsPartitioned` and `KeepsLabels` when the first keeps
children, and `KeepsChildren` and `NoNewEdges` without a further premise.  With
`Refines.comp`, the refinements that satisfy them compose when `O` is acyclic.
-/

set_option autoImplicit false

namespace Cascade.Reorganization.Refinement

open FinHigraph

variable {O O' O'' : Org} {g g' : ℕ → ℕ} {hr : ∀ X, X < O.n → g X < O'.n} {hr' : ∀ X, X < O'.n → g' X < O''.n}

theorem KeepsChildren.image_ne_nil (h : KeepsChildren O O' g hr) {X : Fin O.n} (hX : O.H.sub X ≠ []) :
    O'.H.sub (gF g hr X) ≠ [] := by simpa [h X hX] using hX

theorem KeepsChildren.comp (h : KeepsChildren O O' g hr) (h' : KeepsChildren O' O'' g' hr') :
    KeepsChildren O O'' (g' ∘ g) fun X hX => hr' _ (hr X hX) := fun X hX => by
  have := h' _ (h.image_ne_nil hX)
  rw [h X hX, List.map_map] at this
  exact this

theorem KeepsPartitioned.comp (h2 : KeepsChildren O O' g hr) (h : KeepsPartitioned O O' g hr)
    (h' : KeepsPartitioned O' O'' g' hr') : KeepsPartitioned O O'' (g' ∘ g) fun X hX => hr' _ (hr X hX) :=
  fun X hX => (h' _ (h2.image_ne_nil hX)).trans (h X hX)

theorem KeepsLabels.comp (h2 : KeepsChildren O O' g hr) (h : KeepsLabels O O' g hr) (h' : KeepsLabels O' O'' g' hr') :
    KeepsLabels O O'' (g' ∘ g) fun X hX => hr' _ (hr X hX) := fun X hX Y hY =>
  (h' _ (h2.image_ne_nil hX) (gF g hr Y) (by rw [h2 X hX]; exact List.mem_map_of_mem hY)).trans (h X hX Y hY)

theorem NoNewEdges.comp (h : NoNewEdges O O' g hr) (h' : NoNewEdges O' O'' g' hr') :
    NoNewEdges O O'' (g' ∘ g) fun X hX => hr' _ (hr X hX) := fun u v => by
  rw [h' u v]
  constructor
  · rintro ⟨_, _, he, rfl, rfl⟩
    obtain ⟨x, y, hxy, rfl, rfl⟩ := (h _ _).1 he
    exact ⟨x, y, hxy, rfl, rfl⟩
  · rintro ⟨x, y, he, rfl, rfl⟩
    exact ⟨_, _, (h _ _).2 ⟨x, y, he, rfl, rfl⟩, rfl, rfl⟩

theorem NoNewOrthogonality.comp (h : NoNewOrthogonality O O' g hr) (h' : NoNewOrthogonality O' O'' g' hr')
    (h2' : KeepsChildren O' O'' g' hr') (h3' : KeepsPartitioned O' O'' g' hr') :
    NoNewOrthogonality O O'' (g' ∘ g) fun X hX => hr' _ (hr X hX) := by
  intro X hX y hy
  have key : ∃ z, O'.H.SubStar (gF g hr X) z ∧ (y = gF g' hr' z ∨ O'.H.sub z = [] ∧ O''.H.SubStar (gF g' hr' z) y) := by
    induction hy with
    | refl => exact ⟨_, .refl, .inl rfl⟩
    | @tail y w _ hw ih =>
      obtain ⟨z, hz, rfl | ⟨h0, hy⟩⟩ := ih
      · by_cases h0 : O'.H.sub z = []
        · exact ⟨z, hz, .inr ⟨h0, .single hw⟩⟩
        · have hw : w ∈ O''.H.sub (gF g' hr' z) := hw
          rw [h2' z h0] at hw
          obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hw
          exact ⟨z', .tail hz hz', .inl rfl⟩
      · exact ⟨z, hz, .inr ⟨h0, .tail hy hw⟩⟩
  obtain ⟨z, hz, rfl | ⟨h0, hy⟩⟩ := key
  · by_cases h0 : O'.H.sub z = []
    · exact h' z h0 _ .refl
    · exact (h3' z h0).trans (h X hX z hz)
  · exact h' z h0 y hy

end Cascade.Reorganization.Refinement

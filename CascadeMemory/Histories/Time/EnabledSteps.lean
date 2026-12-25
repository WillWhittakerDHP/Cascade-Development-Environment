import CascadeMemory.Histories.Time.ReadoutLifting

/-!
# When a readout settles whether a step can be taken

Steps `R` between formed values lift along a readout `π` exactly when the readouts that can be reached by one step are
the same from any two formed values with one readout (`stepLifts_iff_reachable_readouts`).  If the readout before a step
determines the one after it, all that is left is whether some step can be taken: the steps lift exactly when `π` settles
that among the formed values (`stepLifts_iff_enabled`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

variable {V K : Type*} {Φ : V → Prop} {R : V → V → Prop} {π : V → K}

theorem stepLifts_iff_reachable_readouts (hR : ∀ x y, R x y → Φ x ∧ Φ y) :
    StepLifts Φ R π ↔ ∀ x x', Φ x → Φ x' → π x' = π x → {k | ∃ y, R x y ∧ π y = k} = {k | ∃ y, R x' y ∧ π y = k} := by
  constructor
  · intro H
    have key x x' (hx' : Φ x') (e : π x' = π x) : {k | ∃ y, R x y ∧ π y = k} ⊆ {k | ∃ y, R x' y ∧ π y = k} := by
      rintro _ ⟨y, h, rfl⟩
      obtain ⟨y', h1, -, h2⟩ := H h x' hx' e
      exact ⟨y', h1, h2⟩
    exact fun x x' hx hx' e => (key x x' hx' e).antisymm (key x' x hx e.symm)
  · intro H x y h x' hx' e
    obtain ⟨y', h1, h2⟩ := (H x x' (hR x y h).1 hx' e).subset ⟨y, h, rfl⟩
    exact ⟨y', h1, (hR _ _ h1).2, h2⟩

theorem stepLifts_iff_enabled (hR : ∀ x y, R x y → Φ x ∧ Φ y)
    (hπ : ∀ x y x' y', R x y → R x' y' → π x' = π x → π y' = π y) :
    StepLifts Φ R π ↔ ∀ x x', Φ x → Φ x' → π x' = π x → ((∃ y, R x y) ↔ ∃ y, R x' y) := by
  constructor
  · intro H
    have key x x' (hx' : Φ x') (e : π x' = π x) : (∃ y, R x y) → ∃ y, R x' y := fun ⟨_, h⟩ =>
      (H h x' hx' e).imp fun _ h => h.1
    exact fun x x' hx hx' e => ⟨key x x' hx' e, key x' x hx e.symm⟩
  · intro H x y h x' hx' e
    obtain ⟨y', h'⟩ := (H x x' (hR x y h).1 hx' e).1 ⟨y, h⟩
    exact ⟨y', h', (hR _ _ h').2, hπ _ _ _ _ h h' e⟩

end Cascade.Histories.Time

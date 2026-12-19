import Research.B005.ImageRetention

/-!
# B005 critic-2 probe on ImageRetention: the nonempty-survivor field-update separation is degenerate

Research Lean (not adopted), commission B005, participant critic-2.
-/

namespace B005.Critic2Image
open Cascade.Family Cascade.Sufficiency B005.ImageRetention

variable {M V W : Type}

/-- **P5.** Whenever `e` is *not* fibre-uniform for `α` on `D` (so no exact image update exists),
the nonempty-survivor field update holds iff `ρ` is constant on the `e`-part of `D`.  So every
separation (field update over the subfamilies with nonempty survivors, and `¬ Recognizes`) has a
demand that is constant on all survivors: the
"recovered" updated field is always the same singleton. -/
theorem fieldUpdatesNE_iff_const_of_not_uniform {D : Set M} {α : M → W} {ρ : M → V}
    {e : M → Prop} {m m' : M} (hm : m ∈ D) (hm' : m' ∈ D) (hα : α m = α m') (he : e m)
    (he' : ¬ e m') :
    FieldUpdates {Γ | Γ ⊆ D ∧ (restrict Γ e).Nonempty} α ρ e ↔
      ∀ x ∈ D, ∀ y ∈ D, e x → e y → ρ x = ρ y := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    have key : ∀ x ∈ D, e x → ρ m = ρ x := by
      intro x hx hex
      have h1 := hΦ {m', x} ⟨by
        intro z hz; rcases hz with rfl | rfl; exacts [hm', hx], ⟨x, by simp, hex⟩⟩
      have h2 := hΦ {m, x} ⟨by
        intro z hz; rcases hz with rfl | rfl; exacts [hm, hx], ⟨x, by simp, hex⟩⟩
      have himg : α '' ({m', x} : Set M) = α '' {m, x} := by
        rw [Set.image_pair, Set.image_pair, hα]
      rw [himg, h2] at h1
      have hmem : ρ m ∈ ρ '' restrict ({m', x} : Set M) e := h1 ▸ ⟨m, ⟨by simp, he⟩, rfl⟩
      obtain ⟨z, ⟨hz, hez⟩, hρ⟩ := hmem
      rcases hz with rfl | rfl
      · exact absurd hez he'
      · exact hρ.symm
    intro x hx y hy hex hey
    exact (key x hx hex).symm.trans (key y hy hey)
  · intro hc
    refine ⟨fun _ => ρ '' restrict D e, fun Γ ⟨hΓ, z, hzΓ, hez⟩ => ?_⟩
    ext v
    constructor
    · rintro ⟨x, ⟨hxD, hex⟩, rfl⟩
      exact ⟨z, ⟨hzΓ, hez⟩, hc z (hΓ hzΓ) x hxD hez hex⟩
    · rintro ⟨x, ⟨hxΓ, hex⟩, rfl⟩
      exact ⟨x, ⟨hΓ hxΓ, hex⟩, rfl⟩

end B005.Critic2Image

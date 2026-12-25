import CascadeMemory.Supply.RetainedImage.Serving

/-!
# Recovering the answer field after restrictions

If the field after every word of a repertoire is a function of the image, over all subfamilies of `D`, then the image
serves the demand and the repertoire: every restriction must be constant on the fibres of the view
(`serves_iff_words`).  Over the subfamilies with nonempty survivors, the field after one restriction is a function of
the image exactly when it is so over all subfamilies or the demand is constant on the survivors in `D`
(`fieldUpdatesNE_iff`).
-/

set_option autoImplicit false

namespace Cascade.Supply.RetainedImage.Serving

open Family Sufficiency
open Inquiry.RestrictionFutures (restrictWord)

variable {M V W : Type} {D : Set M} {α : M → W} {ρ : M → V}

theorem serves_iff_words {𝓔 : Set (M → Prop)} : Serves D α ρ 𝓔 ↔
    ∀ w : List (M → Prop), (∀ e ∈ w, e ∈ 𝓔) →
      ∃ Ψ : Set W → Set V, ∀ Γ ⊆ D, Ψ (α '' Γ) = ρ '' restrictWord (w.map setOf) Γ :=
  ⟨fun h w hw => (serves_word h w hw).2, fun h => ⟨(resolves_iff_image_factor D α ρ).2 (h [] (by simp)),
    fun e he => fieldUpdates_recognizes (h [e] (by simpa using he))⟩⟩

private theorem fieldUpdatesNE_iff_const_of_not_uniform {D : Set M} {α : M → W} {ρ : M → V}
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

theorem fieldUpdatesNE_iff {e : M → Prop} : FieldUpdates {Γ | Γ ⊆ D ∧ (restrict Γ e).Nonempty} α ρ e ↔
    FieldUpdates (𝒫 D) α ρ e ∨ ∀ x ∈ D, ∀ y ∈ D, e x → e y → ρ x = ρ y := by
  by_cases hr : Recognizes D α e
  · constructor
    · rintro ⟨Φ, hΦ⟩
      refine .inl ((fieldUpdates_iff D α ρ e).2 fun m hm m' hm' hα => ⟨hr m hm m' hm' hα, fun he => ?_⟩)
      have key x (hx : x ∈ D) (hex : e x) : Φ {α x} = {ρ x} := by
        have hs : restrict {x} e = {x} := Set.ext fun y => ⟨fun h => h.1, by rintro rfl; exact ⟨rfl, hex⟩⟩
        simpa [hs] using hΦ {x} ⟨Set.singleton_subset_iff.2 hx, by rw [hs]; exact Set.singleton_nonempty x⟩
      exact Set.singleton_injective ((key m hm he).symm.trans (hα ▸ key m' hm' ((hr m hm m' hm' hα).1 he)))
    · rintro (⟨Φ, hΦ⟩ | h)
      · exact ⟨Φ, fun Γ hΓ => hΦ Γ hΓ.1⟩
      · obtain ⟨Φ, hΦ⟩ := (fieldUpdates_iff D α ρ e).2 fun m hm m' hm' hα =>
          ⟨hr m hm m' hm' hα, fun he => h m hm m' hm' he ((hr m hm m' hm' hα).1 he)⟩
        exact ⟨Φ, fun Γ hΓ => hΦ Γ hΓ.1⟩
  · rw [or_iff_right fun h => hr (fieldUpdates_recognizes h)]
    simp only [Recognizes, not_forall] at hr
    obtain ⟨m, hm, m', hm', hα, h⟩ := hr
    by_cases he : e m
    · exact fieldUpdatesNE_iff_const_of_not_uniform hm hm' hα he fun he' => h (iff_of_true he he')
    · exact fieldUpdatesNE_iff_const_of_not_uniform hm' hm hα.symm
        (by_contra fun he' => h (iff_of_false he he')) he

end Cascade.Supply.RetainedImage.Serving

import CascadeMemory.Abstraction.Bridges.UnmediatedSteps

/-!
# Unmediated steps after coarsening, block by block along a detour

For an unmediated step between different blocks, the coarse step is unmediated exactly when, in every block on a
coarse detour, each point where a detour can enter (the source included) reaches inside the block each point where one
can leave (the target included).
-/

set_option autoImplicit false

namespace Cascade.Abstraction.Bridges

open Relation

variable {V β : Type*}

theorem coarse_adjUnmediated_iff_entry_exit {R : V → V → Prop} {f : V → β} {u v : V} (hne : f u ≠ f v)
    (h : AdjUnmediated R u v) :
    let D := DelArc (Coarse R f) (f u) (f v)
    AdjUnmediated (Coarse R f) (f u) (f v) ↔
      ∀ b, ReflTransGen D (f u) b → ReflTransGen D b (f v) → ∀ p q, f p = b → f q = b →
        (p = u ∨ ∃ a, ReflTransGen D (f u) (f a) ∧ D (f a) b ∧ R a p) →
        (q = v ∨ ∃ c, ReflTransGen D (f c) (f v) ∧ D b (f c) ∧ R q c) →
        ReflTransGen (InBlock R f b) p q := by
  intro D
  rw [adjUnmediated_iff_not_rtg_delArc] at h ⊢
  obtain ⟨_, hR, h⟩ := h
  refine ⟨fun ⟨_, _, hD⟩ b h1 h2 => absurd (h1.trans h2) hD, fun H => ⟨hne, ⟨hne, u, v, rfl, rfl, hR⟩, fun hD => h ?_⟩⟩
  -- from any entry point of a detour block the rest of the detour lifts
  have key : ∀ b, ReflTransGen D b (f v) → ReflTransGen D (f u) b → ∀ p, f p = b →
      (p = u ∨ ∃ a, ReflTransGen D (f u) (f a) ∧ D (f a) b ∧ R a p) → ReflTransGen (DelArc R u v) p v := by
    intro b hb
    induction hb using ReflTransGen.head_induction_on with
    | refl => exact fun h1 p hp he => rtg_inBlock_delArc hne (H _ h1 .refl p v hp rfl he (.inl rfl))
    | @head b c hbc hc ih =>
      intro h1 p hp he
      obtain ⟨⟨_, q, r, rfl, rfl, hqr⟩, hn⟩ := id hbc
      exact ((rtg_inBlock_delArc hne (H _ h1 (hc.head hbc) p q hp rfl he (.inr ⟨r, hc, hbc, hqr⟩))).tail
        ⟨hqr, fun ⟨e, e'⟩ => hn ⟨congrArg f e, congrArg f e'⟩⟩).trans
          (ih (h1.tail hbc) r rfl (.inr ⟨q, h1, hbc, hqr⟩))
  exact key _ hD .refl u rfl (.inl rfl)

end Cascade.Abstraction.Bridges

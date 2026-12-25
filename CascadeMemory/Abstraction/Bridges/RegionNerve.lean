import CascadeMemory.Abstraction.Bridges.Limits

/-!
# Unmediated steps between overlapping regions when a common member is a step

The nerve grammar for regions adds to `CoarseO` a step between any two regions with a common member.  Reflection of
unmediated steps (for covers) and preservation (for endpoints in one region each) hold for it with the hypotheses they
have for `CoarseO`, except that the regions required to be strong are those reachable in the nerve grammar.
`Examples.HypothesisLimits` shows what membership alone creates.
-/

set_option autoImplicit false

namespace Cascade.Abstraction.Bridges

open Relation

variable {V β : Type*} {R : V → V → Prop} {ρ : V → β → Prop} {u v : V} {A B : β}

theorem AdjUnmediated.of_le {S : V → V → Prop} (h : AdjUnmediated S u v) (hRS : ∀ p q, R p q → S p q) (hR : R u v) :
    AdjUnmediated R u v := by
  rw [adjUnmediated_iff_not_rtg_delArc] at h ⊢
  exact ⟨h.1, hR, fun hr => h.2.2 (ReflTransGen.mono (fun p q hpq => ⟨hRS p q hpq.1, hpq.2⟩) _ _ hr)⟩

theorem AdjUnmediated.eq_or (h : AdjUnmediated R u v) : AdjUnmediated (fun p q => p = q ∨ R p q) u v := by
  rw [adjUnmediated_iff_not_rtg_delArc] at h ⊢
  refine ⟨h.1, .inr h.2.1, fun hr => h.2.2 ?_⟩
  rw [← reflTransGen_reflGen]
  refine ReflTransGen.mono (fun p q hpq => ?_) _ _ hr
  rcases hpq with ⟨rfl | hpq, hne⟩
  exacts [.refl, .single ⟨hpq, hne⟩]

/-- The nerve grammar on regions: distinct regions are adjacent when an arc crosses from one to the other
(`CoarseO`) or when they have a common member. -/
def NerveO (R : V → V → Prop) (ρ : V → β → Prop) : β → β → Prop := CoarseO (fun p q => p = q ∨ R p q) ρ

instance [Fintype V] [DecidableEq V] [DecidableEq β] [DecidableRel R] [∀ v b, Decidable (ρ v b)] :
    DecidableRel (NerveO R ρ) := by unfold NerveO; infer_instance

theorem adjUnmediated_of_nerveO (hu : ρ u A) (hv : ρ v B) (hR : R u v) (huv : u ≠ v) (hcov : ∀ w, ∃ b, ρ w b)
    (hQ : AdjUnmediated (NerveO R ρ) A B) (huniq : UniqueCrossingO R ρ A B u v) : AdjUnmediated R u v :=
  adjUnmediated_of_coarseO huv hcov
    (hQ.of_le (fun _ _ ⟨h, p, q, hp, hq, hpq⟩ => ⟨h, p, q, hp, hq, .inr hpq⟩) ⟨hQ.1, u, v, hu, hv, hR⟩) huniq

theorem nerveO_adjUnmediated_of_adjUnmediated (hAB : A ≠ B) (hu : ρ u A) (hv : ρ v B)
    (hu1 : ∀ b, ρ u b → b = A) (hv1 : ∀ b, ρ v b → b = B)
    (hconn : ∀ b, ReflTransGen (DelArc (NerveO R ρ) A B) A b → RegionStrong R ρ b)
    (h : AdjUnmediated R u v) : AdjUnmediated (NerveO R ρ) A B :=
  coarseO_adjUnmediated_of_adjUnmediated hAB hu hv hu1 hv1
    (fun b hb p q hp hq => ReflTransGen.mono (fun _ _ h => ⟨.inr h.1, h.2⟩) _ _ (hconn b hb p q hp hq)) h.eq_or

end Cascade.Abstraction.Bridges

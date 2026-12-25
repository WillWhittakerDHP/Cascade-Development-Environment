import CascadeMemory.Sufficiency.PointDetermination.FixedImageLadder

/-!
# What an observation leaves of a question

Each outcome of an observation leaves a set of answers, `fibreField Γ obs q`.  A coarser reading `r` of the outcomes
loses nothing about the question exactly when it keeps apart the realized outcomes that leave different sets
(`field_kept_iff`), so the partition of the realized outcomes by the answers they leave is the coarsest that loses
nothing.

That partition restates the question exactly when the observation resolves it (`resolves_iff_restates_field`).  The
observation itself restates the question exactly when it resolves it and distinct realized outcomes leave distinct sets
(`restates_iff_injOn_field`).  An observation can be its own coarsest lossless reading and not resolve the question
(`lossless_not_resolves`).
-/

set_option autoImplicit false

namespace Cascade.Observation.FibreConstancy

open Cascade.Sufficiency.PointDetermination.Ladder (fibreField fibreField_eq_singleton_iff)

variable {M O R A : Type} {Γ : Set M} {obs : M → O} {q : M → A}

theorem field_kept_iff (r : O → R) :
    (∀ o ∈ obs '' Γ, fibreField Γ (r ∘ obs) q (r o) = fibreField Γ obs q o) ↔
      Resolves (obs '' Γ) r (fibreField Γ obs q) := by
  refine ⟨fun h o ho o' ho' e => by rw [← h o ho, ← h o' ho', e], fun h o ho => Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨m, ⟨hm, e⟩, rfl⟩
    exact h (obs m) ⟨m, hm, rfl⟩ o ho e ▸ ⟨m, ⟨hm, rfl⟩, rfl⟩
  · rintro _ ⟨m, ⟨hm, rfl⟩, rfl⟩
    exact ⟨m, ⟨hm, rfl⟩, rfl⟩

theorem resolves_iff_restates_field :
    Resolves Γ obs q ↔ Restates Γ (fun m => fibreField Γ obs q (obs m)) q := by
  refine ⟨fun h => restates_iff.2 fun m hm m' hm' => ?_, fun h m hm m' hm' e => h.1 m hm m' hm' (by simp only [e])⟩
  have key : ∀ m ∈ Γ, fibreField Γ obs q (obs m) = {q m} := fun m hm =>
    (fibreField_eq_singleton_iff ⟨m, hm, rfl⟩ _).2 fun m' hm' => h m' hm' m hm
  rw [key m hm, key m' hm', Set.singleton_eq_singleton_iff]

theorem restates_iff_injOn_field :
    Restates Γ obs q ↔ Resolves Γ obs q ∧ Set.InjOn (fibreField Γ obs q) (obs '' Γ) := by
  refine and_congr_right fun h => ?_
  have key : ∀ m ∈ Γ, fibreField Γ obs q (obs m) = {q m} := fun m hm =>
    (fibreField_eq_singleton_iff ⟨m, hm, rfl⟩ _).2 fun m' hm' => h m' hm' m hm
  refine ⟨?_, fun hi m hm m' hm' e => ?_⟩
  · rintro h' _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩ e
    rw [key m hm, key m' hm', Set.singleton_eq_singleton_iff] at e
    exact h' m hm m' hm' e
  · refine hi ⟨m, hm, rfl⟩ ⟨m', hm', rfl⟩ ?_
    rw [key m hm, key m' hm', e]

theorem lossless_not_resolves :
    let obs : Bool → Unit := fun _ => ()
    Set.InjOn (fibreField Set.univ obs id) (obs '' Set.univ) ∧ ¬ Resolves Set.univ obs id :=
  ⟨fun _ _ _ _ _ => rfl, fun h => Bool.noConfusion (h true trivial false trivial rfl)⟩

end Cascade.Observation.FibreConstancy

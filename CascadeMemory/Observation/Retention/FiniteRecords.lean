import CascadeMemory.Observation.Retention.DeclaredQuestions

/-!
# The size of a record that updates itself

On a nonempty family closed under the admissible operations, a record with values in `T` that answers the present
question and is updated from its old value and the operation alone exists exactly when the future-answer map takes at
most as many values as `T` has (`exists_record_iff`).  So a finite record exists exactly when the future-answer map
takes finitely many values, and their number is the least size.
-/

set_option autoImplicit false

namespace Cascade.Observation.Retention

theorem exists_record_iff {S Op O : Type} [Nonempty S] {act : S → Op → S} {obs : S → O} {Γ : Set S} {Ω : Set Op}
    (hclosed : ∀ o ∈ Ω, ∀ s ∈ Γ, act s o ∈ Γ) (T : Type) [Nonempty T] :
    (∃ (σ : S → T) (u : Op → T → T) (r : T → O),
        ∀ s ∈ Γ, obs s = r (σ s) ∧ ∀ o ∈ Ω, σ (act s o) = u o (σ s)) ↔
      Nonempty (futMap act obs Ω '' Γ ↪ T) := by
  classical
  constructor
  · rintro ⟨σ, u, r, h⟩
    have key : Resolves Γ σ (futMap act obs Ω) := refines_futMap hclosed
      (fun s hs s' hs' e => by rw [(h s hs).1, (h s' hs').1, e])
      (fun o ho s hs s' hs' e => by simp only [Function.comp, (h s hs).2 o ho, (h s' hs').2 o ho, e])
    choose s hs e using fun x : futMap act obs Ω '' Γ => x.2
    exact ⟨fun x => σ (s x), fun x y hxy => Subtype.ext <| by
      rw [← e x, ← e y]; exact key _ (hs x) _ (hs y) hxy⟩
  · rintro ⟨f⟩
    let E (x : Words Ω → O) : T := if h : x ∈ futMap act obs Ω '' Γ then f ⟨x, h⟩ else Classical.arbitrary T
    have hE : Set.InjOn E (futMap act obs Ω '' Γ) := fun x hx y hy h => by
      simpa only [E, dif_pos hx, dif_pos hy, f.injective.eq_iff, Subtype.mk.injEq] using h
    have : Nonempty (Words Ω → O) := ⟨futMap act obs Ω (Classical.arbitrary S)⟩
    let D := Function.invFunOn E (futMap act obs Ω '' Γ)
    have hD (s) (hs : s ∈ Γ) : D (E (futMap act obs Ω s)) = futMap act obs Ω s :=
      hE.leftInvOn_invFunOn (Set.mem_image_of_mem _ hs)
    choose F hF using fun o (ho : o ∈ Ω) => futMap_descends (act := act) (obs := obs) ho
    refine ⟨E ∘ futMap act obs Ω, fun o t => if ho : o ∈ Ω then E (F o ho (D t)) else t,
      fun t => D t ⟨[], by simp⟩, fun s hs => ⟨?_, fun o ho => ?_⟩⟩
    · simp only [Function.comp, hD s hs]; rfl
    · simp only [Function.comp, hD s hs, dif_pos ho]
      exact congrArg E (hF o ho s)

end Cascade.Observation.Retention

import CascadeMemory.Listed.Expansion.RegisterExpansion
import CascadeMemory.Supply.MissingEvidence

/-!
# The premise that nothing unlisted matters

"Has `x` no successor?" is asked over a family `Γ` of situations, on a listing and on a larger one.

* If the smaller listing shows no successor of `x` anywhere on `Γ`, the two answer fields are equal iff no situation of
  `Γ` has an unlisted successor of `x` (`field_eq_iff_noUnlisted`).  If it shows none in some situations only, the
  fields can be equal although the premise fails (`noUnlisted_not_necessary`).
* If the smaller listing shows no successor of `x` anywhere on `Γ`, and `Γ` is nonempty, one more bearer can turn the
  settled "none" into an open question, or into a settled "some" when `Γ` has one situation (`exists_extension_loses`).
* Records that some member set satisfies establish that every member is in `L` iff each thing outside `L` is excluded by
  some admitted record, which may be a different one for each (`closure_settled_iff`).
* A register covers a family iff every situation has a bearer and no bearer is unlisted (`registerCovers_iff`).
-/

set_option autoImplicit false

namespace Cascade.Listed.Expansion
open Cascade.Answer Cascade.Supply

variable {S B B' : Type} {r : S → B → B → Prop} {x : B} {Γ : Set S}

theorem field_eq_iff_noUnlisted {r' : S → B' → B' → Prop} {e : B → B'} (he : Extends r r' e)
    (hsmall : ∀ s ∈ Γ, ∀ y, ¬ r s x y) :
    Field Γ (fun s => ∀ y', ¬ r' s (e x) y') = Field Γ (fun s => ∀ y, ¬ r s x y) ↔
      ∀ s ∈ Γ, NoUnlisted r' e x s := by
  refine ⟨fun h s hs => ?_, field_eq he⟩
  obtain ⟨t, ht, hts⟩ := h.subset ⟨s, hs, rfl⟩
  exact closed_necessary (hsmall s hs) (iff_of_true (hts.mp (hsmall t ht)) (hsmall s hs))

theorem exists_extension_loses (hsmall : ∀ s ∈ Γ, ∀ y, ¬ r s x y) {s₀ : S} (h₀ : s₀ ∈ Γ) :
    ∃ r' : S → Option B → Option B → Prop, Extends r r' some ∧
      (Γ = {s₀} → Field.Determined Γ (fun s => ∀ y', ¬ r' s (some x) y') False) ∧
      (Γ ≠ {s₀} → Field.Underdetermined Γ (fun s => ∀ y', ¬ r' s (some x) y')) := by
  let r' : S → Option B → Option B → Prop := fun s a b =>
    (∃ a' b', a = some a' ∧ b = some b' ∧ r s a' b') ∨ s = s₀ ∧ a = some x ∧ b = none
  have h' : ¬ ∀ y', ¬ r' s₀ (some x) y' := fun h => h none (.inr ⟨rfl, rfl, rfl⟩)
  refine ⟨r', fun s a b => by simp [r'], ?_, fun hne => ?_⟩
  · rintro rfl
    exact ⟨⟨s₀, rfl⟩, by rintro s rfl; exact eq_false h'⟩
  · obtain ⟨s, hs, hss⟩ : ∃ s ∈ Γ, s ≠ s₀ := by
      by_contra! h
      exact hne (Set.eq_singleton_iff_unique_mem.2 ⟨h₀, h⟩)
    refine ⟨s, hs, s₀, h₀, fun h => h' (h.mp ?_)⟩
    rintro y' (⟨a, b, ha, -, hab⟩ | ⟨h, -⟩)
    exacts [hsmall s hs b (Option.some.inj ha ▸ hab), hss h]

theorem noUnlisted_not_necessary :
    ∃ (r : Fin 3 → Unit → Unit → Prop) (r' : Fin 3 → Option Unit → Option Unit → Prop), Extends r r' some ∧
      Field Set.univ (fun s => ∀ y', ¬ r' s (some ()) y') = Field Set.univ (fun s => ∀ y, ¬ r s () y) ∧
      ∃ s, (∀ y, ¬ r s () y) ∧ ¬ NoUnlisted r' some () s := by
  refine ⟨fun s _ _ => s = 0, fun s _ b => s = 0 ∧ b = some () ∨ s = 1 ∧ b = none, fun s _ _ => by simp, ?_,
    1, by simp, fun h => by simpa using h none (.inr ⟨rfl, rfl⟩)⟩
  ext p
  simp [Field, Fin.exists_fin_succ, Option.forall]

theorem closure_settled_iff {α σ : Type} {adm : Set σ} {R : Set (σ × MemberRecord α)} {L : Set α}
    (hne : (established adm R).Nonempty) :
    Field.Determined (established adm R) (fun M => M ⊆ L) True ↔
      ∀ a ∉ L, ∃ s ∈ adm, (∃ V, a ∈ V ∧ (s, .absent V) ∈ R) ∨ ∃ L', a ∉ L' ∧ (s, .complete L') ∈ R := by
  simp only [← nonmember_settled_iff hne, Field.Determined, hne, true_and, eq_iff_iff, iff_true, iff_false]
  exact ⟨fun h a ha M hM haM => ha (h M hM haM), fun h M hM a haM => by_contra fun ha => h a ha M hM haM⟩

theorem registerCovers_iff {C : Type} {reg : C → B} {bear : S → Option B} :
    (∀ s ∈ Γ, ∃ c, bear s = some (reg c)) ↔
      (∀ s ∈ Γ, bear s ≠ none) ∧ ∀ s ∈ Γ, ∀ b, bear s = some b → b ∈ Set.range reg := by
  rw [← forall₂_and]
  refine forall₂_congr fun s _ => ?_
  cases bear s <;> simp [eq_comm]

end Cascade.Listed.Expansion

import CascadeMemory.Withdrawal.FollowUps.Referent

/-!
# The two-valve model, the verdict as an image and the referent map

In the two-valve model the verdict after a withdrawal is a function of the warranted set and the reply's own warrant
(`valve_followup_function_of_set_and_own_bit`), but not of the reply's own warrant before and after
(`valve_followup_not_function_of_own_trajectory`).  A verdict is the same information as the image of the question on
the family, so interchangeability is agreement of these images on every part of the catalogue (`interch_iff_image`).
Interchangeability is not fixed by the response relation and the premises, even among follow-ups about a referent
(`interch_not_function_of_R_referent`).
-/

namespace Cascade.Withdrawal.FollowUps.Limits.Referent

open _root_.Organization.Incidence Cascade.Support Support.Grounds FollowUps.Referent Examples.Valve

/-! ## Two valves

The follow-up is a function of the warranted set together with the reply's own warrant, for every premise set `S`,
though not of the warranted set alone (`Examples.Valve.followup_not_function_of_warrant`). -/

theorem other_mem_iff (a : Side) (W : Set Side) :
    other a ∈ W ↔ W = Set.univ ∨ (W.Nonempty ∧ a ∉ W) := by
  constructor
  · intro h
    by_cases ha : a ∈ W
    · left
      refine Set.eq_univ_of_forall fun x => ?_
      cases a <;> cases x <;> assumption
    · exact Or.inr ⟨⟨_, h⟩, ha⟩
  · rintro (h | ⟨⟨x, hx⟩, ha⟩)
    · rw [h]; trivial
    · cases a <;> cases x <;> first | exact hx | exact absurd hx ha

theorem valve_followup_function_of_set_and_own_bit :
    ∃ F : Set Side → Prop → Prop × Prop,
      ∀ (S : Set Prem) (a : Side),
        verdict (Q a) (Γ S) = F (up R (Γ S)) (a ∈ up R (Γ S)) := by
  refine ⟨fun W aft => (W = Set.univ ∨ (W.Nonempty ∧ ¬ aft), False), fun S a => ?_⟩
  refine Prod.ext (propext ?_) (propext ⟨fun h => not_fails_all (other a) S h, False.elim⟩)
  exact other_mem_iff a (up R (Γ S))

theorem valve_followup_not_function_of_own_trajectory :
    ¬ ∃ G : Prop → Prop → Prop × Prop,
      ∀ (S : Set Prem) (a : Side),
        verdict (Q a) (Γ S) = G (a ∈ up R (Γ Set.univ)) (a ∈ up R (Γ S)) := by
  rintro ⟨G, hG⟩
  obtain ⟨⟨hl, hr, hyl, -⟩, -, ⟨hr', hnr, -⟩⟩ := valve_separation
  have h1 := hG Set.univ .left
  have h2 := hG W .right
  have e1 : (Side.left ∈ up R (Γ Set.univ)) = True := eq_true hl
  have e2 : (Side.right ∈ up R (Γ Set.univ)) = True := eq_true hr
  have e3 : (Side.right ∈ up R (Γ W)) = True := eq_true hr'
  rw [e1] at h1
  rw [e2, e3] at h2
  exact hnr (cast (congrArg Prod.fst (h1.trans h2.symm)) hyl)

/-! ## The verdict as an image

The four pairs of a verdict correspond to the four subsets of `{True, False}`, the possible images of the question on
the family. -/

section Rival
variable {M : Type}

theorem mem_image_true (φ : M → Prop) (Γ : Set M) : True ∈ φ '' Γ ↔ ∃ m ∈ Γ, φ m :=
  ⟨fun ⟨m, hm, h⟩ => ⟨m, hm, h ▸ trivial⟩, fun ⟨m, hm, h⟩ => ⟨m, hm, eq_true h⟩⟩

theorem mem_image_false (φ : M → Prop) (Γ : Set M) : False ∈ φ '' Γ ↔ ∃ m ∈ Γ, ¬ φ m :=
  ⟨fun ⟨m, hm, h⟩ => ⟨m, hm, of_eq_false h⟩, fun ⟨m, hm, h⟩ => ⟨m, hm, eq_false h⟩⟩

theorem verdict_fst_iff_image (φ : M → Prop) (Γ : Set M) :
    (verdict φ Γ).1 ↔ False ∉ φ '' Γ := by
  rw [mem_image_false]
  exact ⟨fun h ⟨m, hm, hn⟩ => hn (h m hm), fun h m hm => by_contra fun hn => h ⟨m, hm, hn⟩⟩

theorem verdict_snd_iff_image (φ : M → Prop) (Γ : Set M) :
    (verdict φ Γ).2 ↔ True ∉ φ '' Γ := by
  rw [mem_image_true]
  exact ⟨fun h ⟨m, hm, hp⟩ => h m hm hp, fun h m hm hp => h ⟨m, hm, hp⟩⟩

theorem verdict_eq_iff_image_eq (φ ψ : M → Prop) (Γ : Set M) :
    verdict φ Γ = verdict ψ Γ ↔ φ '' Γ = ψ '' Γ := by
  constructor
  · intro h
    have h1 : False ∈ φ '' Γ ↔ False ∈ ψ '' Γ := by
      rw [← not_iff_not, ← verdict_fst_iff_image, ← verdict_fst_iff_image, h]
    have h2 : True ∈ φ '' Γ ↔ True ∈ ψ '' Γ := by
      rw [← not_iff_not, ← verdict_snd_iff_image, ← verdict_snd_iff_image, h]
    ext p
    rcases Classical.propComplete p with rfl | rfl
    · exact h2
    · exact h1
  · intro h
    refine Prod.ext (propext ?_) (propext ?_)
    · rw [verdict_fst_iff_image, verdict_fst_iff_image, h]
    · rw [verdict_snd_iff_image, verdict_snd_iff_image, h]

theorem interch_iff_image {A P : Type} (base : Set M) (prem : P → M → Prop) (C : Set P)
    (Q : A → M → Prop) (a b : A) :
    Interch base prem C Q a b ↔ ∀ S ⊆ C, Q a '' fam base prem S = Q b '' fam base prem S :=
  forall₂_congr fun _ _ => verdict_eq_iff_image_eq _ _ _

end Rival

/-! ## Interchangeability depends on the referent map

For the same `R`, `f = other` and `f` constantly `left` give different `≈_C`. -/

theorem interch_not_function_of_R_referent :
    ¬ ∃ Φ : Side → Side → Prop,
      (∀ a b, Φ a b ↔ Interch Set.univ prem Set.univ (fun _ m => R m Side.left) a b) ∧
      (∀ a b, Φ a b ↔ Interch Set.univ prem Set.univ (fun a m => R m (other a)) a b) := by
  rintro ⟨Φ, h1, h2⟩
  exact interch_at_C_not_interch.2 ((h2 _ _).1 ((h1 _ _).2 fun _ _ => rfl))

end Cascade.Withdrawal.FollowUps.Limits.Referent

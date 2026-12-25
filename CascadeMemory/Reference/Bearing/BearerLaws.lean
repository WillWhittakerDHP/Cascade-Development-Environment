import Cascade.Answer.Field

/-!
# When a law about the bearers of an occurrence holds of given bearers

An account `ω` has a situation `world ω` and a set of subjects `subj ω` for one occurrence.  A law about each subject,
or about the set of subjects, is assumed for every account of a family `F`; `T` is a given set of bearers.

* A law about each subject holds of the members of `T`, for every attribute read in the situation, iff every member of
  `T` is, in each situation of the family, a subject of some account with that situation (`law_transfer_iff`).  So
  attributes that do not depend on the situation have the law at every possible bearer, and inclusion of `T` in every
  account suffices for all attributes.
* A law about the set of subjects holds of `T`, for every attribute of sets read in the situation, iff in each
  situation of the family some account has exactly `T` (`collective_transfer_iff`).  Inclusion of `T` in every account
  is not enough (`Examples.Collective.inclusion_fails`).
* `Examples.Dependent`: two families with the same possible bearers satisfy one law about each subject, whose
  attribute depends on the situation; for one bearer the law is open in the first (`alternatives_mixed`) and settled
  in the second (`joint_entailed`).
-/

namespace Cascade.Reference.Bearing
open Cascade.Answer

variable {Ω W C : Type*}

theorem law_transfer_iff (F : Set Ω) (world : Ω → W) (subj : Ω → Set C) (T : Set C) :
    (∀ Q : W → C → Prop, (∀ ω ∈ F, ∀ b ∈ subj ω, Q (world ω) b) → ∀ ω ∈ F, ∀ b ∈ T, Q (world ω) b) ↔
      ∀ ω ∈ F, ∀ b ∈ T, ∃ ω' ∈ F, world ω' = world ω ∧ b ∈ subj ω' :=
  ⟨fun h => h (fun w b => ∃ ω' ∈ F, world ω' = w ∧ b ∈ subj ω') fun ω hω _ hb => ⟨ω, hω, rfl, hb⟩,
    fun h Q hQ ω hω b hb => by obtain ⟨ω', h', e, hb'⟩ := h ω hω b hb; exact e ▸ hQ ω' h' b hb'⟩

theorem collective_transfer_iff (F : Set Ω) (world : Ω → W) (subj : Ω → Set C) (T : Set C) :
    (∀ Q : W → Set C → Prop, (∀ ω ∈ F, Q (world ω) (subj ω)) → ∀ ω ∈ F, Q (world ω) T) ↔
      ∀ ω ∈ F, ∃ ω' ∈ F, world ω' = world ω ∧ subj ω' = T := by
  simpa [eq_comm] using law_transfer_iff F world (fun ω => {subj ω}) {T}

/-! ## An attribute that depends on the situation -/

namespace Examples.Dependent

/-- An account: its bearers (a set of two candidates, `false` = a, `true` = b) and its situation. -/
abbrev Acc := Set Bool × Bool

/-- The attribute at a bearer: holds in situation `true`, and of candidate b in any situation. -/
def Q : Bool → Bool → Prop := fun w c => w = true ∨ c = true

/-- Alternatives: "a alone, in situation true" or "b alone, in situation false". -/
def alt : Set Acc := {ω | ω = ({false}, true) ∨ ω = ({true}, false)}

/-- Joint: "a and b together, in situation true". -/
def joint : Set Acc := {ω | ω = (Set.univ, true)}

theorem law_alt : ∀ ω ∈ alt, ∀ c ∈ ω.1, Q ω.2 c := by
  rintro ω (rfl | rfl) c hc
  · exact Or.inl rfl
  · exact Or.inr hc

theorem law_joint : ∀ ω ∈ joint, ∀ c ∈ ω.1, Q ω.2 c := by
  rintro ω rfl c -
  exact Or.inl rfl

theorem same_possible (c : Bool) : (∃ ω ∈ alt, c ∈ ω.1) ↔ ∃ ω ∈ joint, c ∈ ω.1 := by
  constructor
  · exact fun _ => ⟨(Set.univ, true), rfl, trivial⟩
  · intro _
    cases c
    · exact ⟨({false}, true), Or.inl rfl, rfl⟩
    · exact ⟨({true}, false), Or.inr rfl, rfl⟩

theorem alternatives_mixed : Field.Underdetermined alt (fun ω : Acc => Q ω.2 false) := by
  refine ⟨({false}, true), Or.inl rfl, ({true}, false), Or.inr rfl, ?_⟩
  have h1 : Q true false = True := eq_true (Or.inl rfl)
  have h2 : Q false false = False := eq_false (by rintro (h | h) <;> exact Bool.noConfusion h)
  show Q true false ≠ Q false false
  rw [h1, h2]; exact fun h => h ▸ trivial

theorem joint_entailed : Field.Determined joint (fun ω : Acc => Q ω.2 false) True :=
  ⟨⟨(Set.univ, true), rfl⟩, by rintro ω rfl; exact eq_true (Or.inl rfl)⟩

end Examples.Dependent

/-! ## A collective law does not transfer along inclusion -/

namespace Examples.Collective

theorem inclusion_fails :
    let subj : Unit → Set Bool := fun _ => Set.univ
    let T : Set Bool := {false}
    let L : Set Bool → Prop := fun X => true ∈ X
    (∀ ω : Unit, T ⊆ subj ω) ∧ (∀ ω : Unit, L (subj ω)) ∧ ¬ L T := by
  refine ⟨fun _ _ _ => trivial, fun _ => trivial, ?_⟩
  intro h
  exact Bool.noConfusion (Set.mem_singleton_iff.1 h)

end Examples.Collective

end Cascade.Reference.Bearing

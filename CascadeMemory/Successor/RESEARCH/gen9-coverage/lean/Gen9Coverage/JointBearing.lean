import Cascade.Answer.Field

/-!
# Gen9Coverage.JointBearing — what a law about bearers consumes: possible, included, or exact bearers

Recovered from the independent review of the Gen 9 Book I candidate r6 (1March05 review, first-stage answers
written before the candidate was seen): a "boundary fact" and two remarks on transfer that no Gen 9 Lean tree
states.  Gen 9 proved transfer of a law to the bearers of an occurrence under *joint attribution* (every account
names exactly the set `T`), with the slogan that joint attribution, not the set of possible bearers, licenses
the transfer.  The review shows when that slogan has force.

An account `ω` has a situation `world ω` and a set of subjects `subj ω` for the occurrence in question.

* `member_law_worldfree` — if the attribute read at a bearer does not depend on the account's situation, a
  member law reaches **every possible bearer**: joint and alternative bearing cannot be told apart by it.
* `Dependent.alternatives_mixed`, `Dependent.joint_entailed` — when the attribute does depend on the situation,
  two families with the same possible bearers and the same law differ: mixed under alternatives, settled under
  joint bearing.  (The Gen 9 control, restated over N's field.)
* `member_transfer_of_subset` — a member law transfers to `T` as soon as every account **includes** `T`.
* `collective_transfer_of_eq` — a law about the set of bearers transfers to `T` when every account has
  **exactly** `T`; `Collective.inclusion_fails` — inclusion is not enough.
* `collective_law_iff_conclusion` — under exact bearing the collective law premise is equivalent to its own
  conclusion: the transfer fixes a premise form and adds no inference (as the Gen 9 account itself said).

Version N has no set-valued reference; this module is stated over bare account families and N's answer field.
-/

namespace Gen9Coverage.JointBearing
open Cascade.Answer

variable {Ω W C A : Type}

/-- **A situation-free member law reaches every possible bearer.** -/
theorem member_law_worldfree (F : Set Ω) (subj : Ω → Set C) (q : C → A) (L : A → Prop)
    (h : ∀ ω ∈ F, ∀ b ∈ subj ω, L (q b)) : ∀ b, (∃ ω ∈ F, b ∈ subj ω) → L (q b) :=
  fun b ⟨ω, hω, hb⟩ => h ω hω b hb

/-- **Member transfer needs only inclusion.** -/
theorem member_transfer_of_subset (F : Set Ω) (hne : F.Nonempty) (world : Ω → W) (subj : Ω → Set C)
    (Q : W → C → A) (L : A → Prop) (T : Set C) (hT : ∀ ω ∈ F, T ⊆ subj ω)
    (h : ∀ ω ∈ F, ∀ b ∈ subj ω, L (Q (world ω) b)) :
    Field.Determined F (fun ω => ∀ b ∈ T, L (Q (world ω) b)) True :=
  ⟨hne, fun ω hω => eq_true fun b hb => h ω hω b (hT ω hω hb)⟩

/-- **Collective transfer under exact bearing.** -/
theorem collective_transfer_of_eq (F : Set Ω) (hne : F.Nonempty) (world : Ω → W) (subj : Ω → Set C)
    (Qc : W → Set C → A) (L : A → Prop) (T : Set C) (hT : ∀ ω ∈ F, subj ω = T)
    (h : ∀ ω ∈ F, L (Qc (world ω) (subj ω))) :
    Field.Determined F (fun ω => L (Qc (world ω) T)) True :=
  ⟨hne, fun ω hω => eq_true (hT ω hω ▸ h ω hω)⟩

/-- Under exact bearing the collective law is its own conclusion. -/
theorem collective_law_iff_conclusion (F : Set Ω) (world : Ω → W) (subj : Ω → Set C)
    (Qc : W → Set C → A) (L : A → Prop) (T : Set C) (hT : ∀ ω ∈ F, subj ω = T) :
    (∀ ω ∈ F, L (Qc (world ω) (subj ω))) ↔ ∀ ω ∈ F, L (Qc (world ω) T) :=
  forall₂_congr fun ω hω => by rw [hT ω hω]

/-! ## The attribute depends on the situation: joint and alternative bearing separate -/

namespace Dependent

/-- An account: its bearers (a set of two candidates, `false` = a, `true` = b) and its situation. -/
abbrev Acc := Set Bool × Bool

/-- The attribute at a bearer: holds in situation `true`, and of candidate b in any situation. -/
def Q : Bool → Bool → Prop := fun w c => w = true ∨ c = true

/-- Alternatives: "a alone, in situation true" or "b alone, in situation false". -/
def alt : Set Acc := {ω | ω = ({false}, true) ∨ ω = ({true}, false)}

/-- Joint: "a and b together, in situation true". -/
def joint : Set Acc := {ω | ω = (Set.univ, true)}

/-- Both satisfy the member law, and both have the same possible bearers. -/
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

/-- **Under alternatives "the law holds of candidate a" is open.** -/
theorem alternatives_mixed : Field.Underdetermined alt (fun ω : Acc => Q ω.2 false) := by
  refine ⟨({false}, true), Or.inl rfl, ({true}, false), Or.inr rfl, ?_⟩
  have h1 : Q true false = True := eq_true (Or.inl rfl)
  have h2 : Q false false = False := eq_false (by rintro (h | h) <;> exact Bool.noConfusion h)
  show Q true false ≠ Q false false
  rw [h1, h2]; exact fun h => h ▸ trivial

/-- **Under joint bearing it is settled.** -/
theorem joint_entailed : Field.Determined joint (fun ω : Acc => Q ω.2 false) True :=
  ⟨⟨(Set.univ, true), rfl⟩, by rintro ω rfl; exact eq_true (Or.inl rfl)⟩

end Dependent

/-! ## A collective law does not transfer along inclusion -/

namespace Collective

/-- One account with bearers `{a, b}`; the collective law "b is among the bearers"; `T = {a}`. -/
theorem inclusion_fails :
    let subj : Unit → Set Bool := fun _ => Set.univ
    let T : Set Bool := {false}
    let L : Set Bool → Prop := fun X => true ∈ X
    (∀ ω : Unit, T ⊆ subj ω) ∧ (∀ ω : Unit, L (subj ω)) ∧ ¬ L T := by
  refine ⟨fun _ _ _ => trivial, fun _ => trivial, ?_⟩
  intro h
  exact Bool.noConfusion (Set.mem_singleton_iff.1 h)

end Collective

end Gen9Coverage.JointBearing

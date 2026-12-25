import CascadeMemory.Withdrawal.Partners.ProfileCounts
import CascadeMemory.Withdrawal.LayeredPaths.OneWayMessages
import Cascade.Observation

/-!
# Messages about a side that serve every partner

A message about the sides of a class from which the composite with each partner in `P` can be told needs exactly as many
values as there are hitting profiles on `Tests P` in the class (`exists_message_iff_profiles`), and as many as there are
sides if the unions of tests contain every singleton (`exists_message_iff_sides`), as they do when every partner with
some reading may arise.  All relations between finite types `U` and `T` then need `|T| * |U|` bits, and the relations of
two readings to `k ≥ 1` interface values with no empty row and no empty column need `3 ^ k - 2` values
(`card_fullSides`).

When all that is known of a whole is a supplied observation, a side equivalent for the partners in `P` can be given from
it throughout a class of wholes iff the observation resolves the profile there (`exists_summary_iff`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Partners

variable {U T V : Type*}

theorem exists_message_iff_profiles {α : Type*} [Fintype α] (𝓛 : Set (U → T → Prop)) (P : Set (T → V → Prop)) :
    (∃ (msg : 𝓛 → α) (answer : α → P → U → V → Prop), ∀ L R, answer (msg L) R = Relation.Comp L.1 R.1) ↔
      (profile (Tests P) '' 𝓛).encard ≤ Fintype.card α := by
  rw [LayeredPaths.Messages.exists_message_iff fun (L : 𝓛) (R : P) => Relation.Comp L.1 R.1]
  let F (p : U → Tests P → Prop) (R : P) (u : U) (v : V) : Prop := p u ⟨_, R.1, R.2, v, rfl⟩
  have hF : Function.Injective F := fun p p' h => funext₂ fun u ⟨_, R, hR, v, e⟩ => by
    subst e; exact congrFun₂ (congrFun h ⟨R, hR⟩) u v
  have hr : (Set.range fun (L : 𝓛) (R : P) => Relation.Comp L.1 R.1) = F '' (profile (Tests P) '' 𝓛) := by
    have e (L : U → T → Prop) : (fun R : P => Relation.Comp L R.1) = F (profile (Tests P) L) :=
      funext fun R => funext₂ fun u v => propext (comp_iff_hits L R.1 u v)
    ext f
    simp [e]
  rw [hr, hF.encard_image]

theorem exists_message_iff_sides {α : Type*} [Fintype α] (𝓛 : Set (U → T → Prop)) {P : Set (T → V → Prop)}
    (hs : ∀ t, {t} ∈ UnionClosure (Tests P)) :
    (∃ (msg : 𝓛 → α) (answer : α → P → U → V → Prop), ∀ L R, answer (msg L) R = Relation.Comp L.1 R.1) ↔
      𝓛.encard ≤ Fintype.card α := by
  rw [exists_message_iff_profiles, Set.InjOn.encard_image fun L _ L' _ h =>
    (profileEq_iff_eq_of_singletons hs L L').1 (profile_eq_iff.1 h)]

/-- The relations of two readings to interface values with no empty row and no empty column. -/
def fullSides (T : Type*) : Set (Bool → T → Prop) := {L | (∀ u, ∃ t, L u t) ∧ ∀ t, ∃ u, L u t}

theorem card_fullSides [Finite T] [Nonempty T] : (fullSides T).ncard = 3 ^ Nat.card T - 2 := by
  let one (b : Bool) (_ : T) (u : Bool) : Prop := u = b
  let columns : Set (T → Bool → Prop) := Set.univ.pi fun _ => {fun _ => False}ᶜ
  have col (c : Bool → Prop) : c ∈ ({fun _ => False}ᶜ : Set (Bool → Prop)) ↔ ∃ u, c u := by
    simp [funext_iff]; tauto
  have e : fullSides T = Function.swap '' (columns \ {one true, one false}) := by
    ext L
    constructor
    · rintro ⟨hr, hc⟩
      refine ⟨Function.swap L, ⟨fun t _ => (col _).2 (hc t), ?_⟩, rfl⟩
      rintro (h | h)
      · obtain ⟨t, ht⟩ := hr false; exact absurd ((iff_of_eq (congrFun₂ h t false)).1 ht) (by simp [one])
      · obtain ⟨t, ht⟩ := hr true; exact absurd ((iff_of_eq (congrFun₂ h t true)).1 ht) (by simp [one])
    · rintro ⟨c, ⟨hc, hn⟩, rfl⟩
      refine ⟨fun b => by_contra fun h => hn ?_, fun t => (col _).1 (hc t trivial)⟩
      have : c = one (!b) := funext₂ fun t u => by
        have h₁ : ¬ c t b := fun h' => h ⟨t, h'⟩
        obtain ⟨u', h₂⟩ := (col _).1 (hc t trivial)
        cases b <;> cases u <;> cases u' <;> simp_all [one]
      cases b <;> simp [this]
  have hne : one true ≠ one false := fun h => by
    simpa [one] using congrFun₂ h (Classical.arbitrary T) true
  rw [e, Set.ncard_image_of_injective _ Function.swap_bijective.injective, Set.ncard_diff, Set.ncard_pair hne]
  · congr 1
    have : Nat.card ({fun _ => False}ᶜ : Set (Bool → Prop)) = 3 := by
      rw [Nat.card_coe_set_eq, Set.ncard_compl]; simp
    rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.Set.univPi _)]
    exact Nat.card_fun.trans (by rw [this])
  · rintro _ (rfl | rfl) t - <;> simp [one, funext_iff]

theorem exists_summary_iff {U T V M O : Type} (Γ : Set M) (obs : M → O) (L : M → U → T → Prop)
    (P : Set (T → V → Prop)) :
    (∃ g : O → U → T → Prop, ∀ m ∈ Γ, PEquiv P (L m) (g (obs m))) ↔
      Observation.Resolves Γ obs fun m => profile (Tests P) (L m) := by
  constructor
  · rintro ⟨g, hg⟩ m hm m' hm' e
    refine profile_eq_iff.2 ((pequiv_iff_profileEq P _ _).1 fun R hR => ?_)
    exact (hg m hm R hR).trans (e ▸ (hg m' hm' R hR).symm)
  · intro h
    obtain ⟨g, hg⟩ := Observation.resolves_iff_factor.1 h
    refine ⟨fun o => Function.invFun (profile (Tests P)) (g o), fun m hm => ?_⟩
    rw [pequiv_iff_profileEq, ← profile_eq_iff]
    exact (hg m hm).trans (Function.invFun_eq ⟨L m, hg m hm⟩).symm

end Cascade.Withdrawal.Partners

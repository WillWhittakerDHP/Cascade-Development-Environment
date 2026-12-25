import Cascade.Support
import Mathlib.Data.Fintype.Basic
import Organization.Incidence

/-!
# Record profiles, joint realizability and identity

The profile of a case is the set of records it satisfies.

* Two cases have one profile iff they satisfy the same records (`profile_eq_iff`), and profiles are injective on a
  family iff the records separate it (`profile_injOn_iff_separates`).
* Every two records of a set can be satisfied together by a case while no case satisfies them all
  (`triangle_pairwise_not_joint`).
* Two bodies with the same attributes satisfy the same attribute records.  With the records "this is body `b`" added the
  two are separated, and only by such records (`identity_records_separate`).
* Two bodies alike in every attribute stand in two places.  Records of position separate them in a given placement, and
  none of these records says which body it is.  Exchanging the bodies together with their places changes no such record
  (`position_records`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity.ProfileRival

open _root_.Organization.Incidence (wholesOf)

section Profile
variable {M R : Type}

/-! The profile of a case `m` is `Organization.Incidence.wholesOf sat m`, the set `{r | sat m r}` of records it
satisfies. -/

theorem profile_eq_iff (sat : M → R → Prop) (m m' : M) :
    wholesOf sat m = wholesOf sat m' ↔ ∀ r, sat m r ↔ sat m' r := by
  constructor
  · intro h r; exact Set.ext_iff.1 h r
  · intro h; ext r; exact h r

/-- Records separate the family. -/
def Separates (sat : M → R → Prop) (Γ : Set M) : Prop :=
  ∀ m ∈ Γ, ∀ m' ∈ Γ, m ≠ m' → ∃ r, ¬ (sat m r ↔ sat m' r)

theorem profile_injOn_iff_separates (sat : M → R → Prop) (Γ : Set M) :
    Set.InjOn (wholesOf sat) Γ ↔ Separates sat Γ := by
  constructor
  · intro h m hm m' hm' hne
    by_contra hn
    push Not at hn
    exact hne (h hm hm' ((profile_eq_iff sat m m').2 hn))
  · intro h m hm m' hm' e
    by_contra hne
    obtain ⟨r, hr⟩ := h m hm m' hm' hne
    exact hr ((profile_eq_iff sat m m').1 e r)

/-- A set of records is **pairwise realized** on `Γ`. -/
def PairwiseRealized (sat : M → R → Prop) (Γ : Set M) (S : Set R) : Prop :=
  ∀ r ∈ S, ∀ r' ∈ S, ∃ m ∈ Γ, sat m r ∧ sat m r'

theorem triangle_pairwise_not_joint :
    PairwiseRealized (fun (m r : Fin 3) => r ≠ m) Set.univ Set.univ ∧
      ¬ (Support.fam Set.univ (fun r m : Fin 3 => r ≠ m) Set.univ).Nonempty := by
  refine ⟨fun r _ r' _ => ?_, fun ⟨m, _, h⟩ => h m trivial rfl⟩
  revert r r'
  decide

end Profile

/-! ## Identity in the profile account -/

section Twins

/-- Records about two bodies: attribute records, and identity records "this is body `b`". -/
inductive TRec where
  | attr (a : Fin 2) (v : Bool)
  | isBody (b : Fin 2)

/-- Two bodies with identical attributes. -/
def twinAttr (_ : Fin 2) (a : Fin 2) : Bool := a == 0

/-- Satisfaction including identity records. -/
def satAll (m : Fin 2) : TRec → Prop
  | .attr a v => twinAttr m a = v
  | .isBody b => m = b

theorem identity_records_separate :
    Separates satAll Set.univ ∧ ∀ r : TRec, ¬ (satAll 0 r ↔ satAll 1 r) → ∃ b, r = .isBody b := by
  refine ⟨fun m _ m' _ hne => ⟨.isBody m, by simp [satAll, Ne.symm hne]⟩, fun r hr => ?_⟩
  cases r with
  | attr a v => exact absurd (by simp [satAll, twinAttr]) hr
  | isBody b => exact ⟨b, rfl⟩

end Twins

/-! ## Records of position

A case is a placement `s` with the body `b` asked about. -/

/-- The placement `s` puts body `b` at the place `s ^^ b`. -/
def At (c : Bool × Bool) (p : Bool) : Prop := (c.1 ^^ c.2) = p

theorem position_records :
    (∀ s, Separates At {c | c.1 = s}) ∧ (∀ p b, ¬ ∀ c, At c p ↔ c.2 = b) ∧
      ∀ s b, wholesOf At (s, b) = wholesOf At (!s, !b) := by
  simp only [Separates, profile_eq_iff, At, Set.mem_ofPred_eq, Prod.forall]
  decide

end Cascade.Reference.Identity.ProfileRival

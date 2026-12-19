import Cascade.Answer.Field
import Cascade.Family
import COMMISSIONS.«B3-A07».attribution.Kinds
import Mathlib.Data.Fintype.Basic
import Organization.Incidence

/-!
# The observational rival: report profiles, joint realizability and what identity needs

**B3-A07 research module on locked N-r2.**  Nothing here is adopted.

The strongest observational rival to a bearer with typed attributions says: a bearer's condition *is* the set
of records it satisfies; distinctions no record can make are not distinctions of the bearer.  This module
develops the rival fairly and states what it must be supplied.  The first two results transfer the
preparation's `profile_eq_iff_agree` and `profile_injective_iff_separates` to N-r2; the rest are new.

1. **Profiles are observational classes** (`profile_eq_iff`), and they recover cases exactly when the record
   language separates the family (`profile_injOn_iff_separates`).  Separation is supplied by the record
   language; the construction does not derive it.
2. **Candidate states need joint realizability** (`triangle_pairwise_not_joint`).  A set of records each pair of
   which is realized can fail to be realized by any case.  A profile account must therefore be supplied with
   the joint family; pairwise coherence of records is not that family.
3. **Identity in the profile account** (`twins_collapse`, `identity_records_separate`).  Two bodies with the same
   attribute records have one profile.  The profile account separates them exactly when some record does,
   and a record separating twins with identical attributes is by construction a record about which body it
   is: identity has been put into the record language.  The rival is therefore not refuted by twins; it
   *relocates* the identity attribution into the vocabulary.  Whether that relocation is the clearer interface
   is a separate, interpretive question.  *Revised after criticism:* the twins here are indiscernible in the
   chosen vocabulary by construction.  Relational or occasion-indexed records (position, continuity of tracking)
   can separate ordinary twins without naming them.  The robust form of the limit concerns vocabularies
   invariant under a swap of the twins.
4. **Profile freedom is ordinary freedom** (`profile_free_iff`): a question is free beyond the profile exactly
   when two cases no record separates answer it differently, connecting the rival to `Kinds.FreeOf`.
-/

set_option autoImplicit false

namespace CascadeResearch.A07

open Cascade.Answer Cascade.Family
open Organization.Incidence (wholesOf)

section Profile
variable {M R : Type}

/-! The **profile** of a case `m` is the set of records it satisfies, `{r | sat m r}`: the row of
the satisfaction relation at `m`.  That row is the adopted `Organization.Incidence.wholesOf sat m`
(the wholes a participant is incident to, read with cases for participants and records for
wholes), so it is used here under that name and not defined again. -/

/-- **Profiles are observational classes.** -/
theorem profile_eq_iff (sat : M → R → Prop) (m m' : M) :
    wholesOf sat m = wholesOf sat m' ↔ ∀ r, sat m r ↔ sat m' r := by
  constructor
  · intro h r; exact Set.ext_iff.1 h r
  · intro h; ext r; exact h r

/-- Records separate the family. -/
def Separates (sat : M → R → Prop) (Γ : Set M) : Prop :=
  ∀ m ∈ Γ, ∀ m' ∈ Γ, m ≠ m' → ∃ r, ¬ (sat m r ↔ sat m' r)

/-- **Profiles recover cases exactly when the records separate the family.** -/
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

/-- A set of records is **jointly realized** on `Γ`. -/
def JointlyRealized (sat : M → R → Prop) (Γ : Set M) (S : Set R) : Prop := ∃ m ∈ Γ, ∀ r ∈ S, sat m r

/-- A set of records is **pairwise realized** on `Γ`. -/
def PairwiseRealized (sat : M → R → Prop) (Γ : Set M) (S : Set R) : Prop :=
  ∀ r ∈ S, ∀ r' ∈ S, ∃ m ∈ Γ, sat m r ∧ sat m r'

/-- **Pairwise is not joint.**  Three cases, three records; case `i` satisfies every record except `i`. -/
theorem triangle_pairwise_not_joint :
    PairwiseRealized (fun (m r : Fin 3) => r ≠ m) Set.univ Set.univ ∧
      ¬ JointlyRealized (fun (m r : Fin 3) => r ≠ m) Set.univ Set.univ := by
  refine ⟨fun r _ r' _ => ?_, fun ⟨m, _, h⟩ => h m trivial rfl⟩
  revert r r'
  decide

/-- **Profile freedom is ordinary freedom.** -/
theorem profile_free_iff {A : Type} (sat : M → R → Prop) (Γ : Set M) (q : M → A) :
    FreeOf Γ q (wholesOf sat) ↔ ∃ m ∈ Γ, ∃ m' ∈ Γ, (∀ r, sat m r ↔ sat m' r) ∧ q m ≠ q m' := by
  constructor
  · rintro ⟨m, hm, m', hm', e, hne⟩; exact ⟨m, hm, m', hm', (profile_eq_iff sat m m').1 e, hne⟩
  · rintro ⟨m, hm, m', hm', e, hne⟩; exact ⟨m, hm, m', hm', (profile_eq_iff sat m m').2 e, hne⟩

end Profile

/-! ## Identity in the profile account -/

section Twins

/-- Records about two bodies: attribute records, and identity records "this is body `b`". -/
inductive TRec where
  | attr (a : Fin 2) (v : Bool)
  | isBody (b : Fin 2)

/-- Two bodies with identical attributes. -/
def twinAttr (_ : Fin 2) (a : Fin 2) : Bool := a == 0

/-- Satisfaction of attribute records only. -/
def satAttr (m : Fin 2) : TRec → Prop
  | .attr a v => twinAttr m a = v
  | .isBody _ => False

/-- Satisfaction including identity records. -/
def satAll (m : Fin 2) : TRec → Prop
  | .attr a v => twinAttr m a = v
  | .isBody b => m = b

/-- **Twins collapse on attribute records.** -/
theorem twins_collapse : wholesOf satAttr 0 = wholesOf satAttr 1 := by
  ext r; cases r <;> simp [wholesOf, satAttr, twinAttr]

/-- **Identity records separate them**, and every separating record is an identity record. -/
theorem identity_records_separate :
    Separates satAll Set.univ ∧ ∀ r : TRec, ¬ (satAll 0 r ↔ satAll 1 r) → ∃ b, r = .isBody b := by
  refine ⟨fun m _ m' _ hne => ⟨.isBody m, by simp [satAll, Ne.symm hne]⟩, fun r hr => ?_⟩
  cases r with
  | attr a v => exact absurd (by simp [satAll, twinAttr]) hr
  | isBody b => exact ⟨b, rfl⟩

end Twins

end CascadeResearch.A07

import CascadeMemory.Inquiry.Acceptance.Tests
import Mathlib.Data.Set.Function
import Mathlib.Logic.Function.Basic

/-!
# Who may grant, toward whom, and what a signature shows

A work can be in breach of several requirements `i`, each relieved only by its own grant.

* No correction is owed in any open case iff each requirement passes its own test (`no_owedAny_iff`).
* An authority with power over the requirements in `P` can relieve every open case iff no open case breaches a
  requirement outside `P` (`authority_suffices_iff`).
* Accepting the deviation toward `i` and admitting only the cases that meet `i` leave the same corrections owed iff no
  open breach of `i` is also owed to another requirement (`accept_eq_admit_iff`).

A grant `K` that is valid in the cases `V` relieves those in `K ∩ V`: no correction is owed on `J` iff none is owed on
the cases of `J` where the grant is valid and no other case of `J` is a breach (`no_owed_valid_iff`).

For a condition on the authority to grant, `withinAuthority_iff` says when a signer is within it in every open case: for
actual breach and for a breach established when signing, iff the open cases are all breaches; for an entered finding
`e`, iff `e` holds or no case is open.  A grant `K` that needed a breach established on the cases `Jt` open when it was
signed relieves the cases `Js` iff `K` covers their breaches and either there are none or `Jt ⊆ D`
(`established_when_signed_iff`).  Where signers obey the rule asking for an entered finding, a signature shows an
established breach iff entered findings are correct (`signature_shows_breach_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Acceptance

open Set

section Requirements
variable {α ι : Type*} (J : Set α) (D K : ι → Set α)

/-- Correction is owed under some requirement `i`: the case breaches it (`D i`) and no grant for it (`K i`) covers the
case.  `owed2` is the case of two requirements. -/
def owedAny (c : α) : Prop := ∃ i, owed (D i) (K i) c

theorem no_owedAny_iff : (∀ c ∈ J, ¬ owedAny D K c) ↔ ∀ i, J ∩ D i ⊆ K i := by
  simp only [owedAny, not_exists, ← no_owed_iff]
  exact ⟨fun h i c hc => h c hc i, fun h c hc i => h i c hc⟩

theorem authority_suffices_iff (P : Set ι) :
    (∃ K : ι → Set α, (∀ i ∉ P, K i = ∅) ∧ ∀ c ∈ J, ¬ owedAny D K c) ↔ ∀ i ∉ P, J ∩ D i = ∅ := by
  classical
  simp only [no_owedAny_iff]
  constructor
  · rintro ⟨K, hK, h⟩ i hi
    exact subset_empty_iff.1 (hK i hi ▸ h i)
  · refine fun h => ⟨fun i => if i ∈ P then univ else ∅, fun i hi => if_neg hi, fun i => ?_⟩
    by_cases hi : i ∈ P <;> simp [hi, h]

theorem accept_eq_admit_iff [DecidableEq ι] (i : ι) :
    {c ∈ J | owedAny D (Function.update K i univ) c} = {c ∈ J \ D i | owedAny D K c} ↔
      ∀ c ∈ J ∩ D i, ∀ j ≠ i, ¬ owed (D j) (K j) c := by
  have key : ∀ c, owedAny D (Function.update K i univ) c ↔ ∃ j ≠ i, owed (D j) (K j) c := fun c =>
    exists_congr fun j => by by_cases h : j = i <;> simp [h, owed]
  simp only [Set.ext_iff, mem_setOf_eq, key]
  constructor
  · exact fun h c hc j hj ho => ((h c).1 ⟨hc.1, j, hj, ho⟩).1.2 hc.2
  · refine fun h c => ⟨fun ⟨hc, j, hj, ho⟩ => ⟨⟨hc, fun hi => h c ⟨hc, hi⟩ j hj ho⟩, j, ho⟩, ?_⟩
    rintro ⟨⟨hc, hi⟩, j, ho⟩
    exact ⟨hc, j, by rintro rfl; exact hi ho.1, ho⟩

end Requirements

section Validity
variable {α : Type*} (J D K : Set α)

/-- `V J` holds the cases in which a grant signed on open cases `J` is valid.  Signing on `J` is within authority in
every open case. -/
def WithinAuthority (V : Set α → Set α) (J : Set α) : Prop := J ⊆ V J

theorem no_owed_valid_iff (V : Set α) :
    (∀ c ∈ J, ¬ owed D (K ∩ V) c) ↔ (∀ c ∈ J ∩ V, ¬ owed D K c) ∧ (J \ V) ∩ D = ∅ := by
  simp only [owed, eq_empty_iff_forall_notMem, mem_inter_iff, mem_sdiff]
  exact ⟨fun h => ⟨fun c hc => by have := h c hc.1; tauto, fun c hc => by have := h c hc.1.1; tauto⟩,
    fun h c hc => by have := h.1 c; have := h.2 c; tauto⟩

theorem withinAuthority_iff :
    (WithinAuthority (fun _ => D) J ↔ J ⊆ D) ∧
    (WithinAuthority (fun J => {_c | J ⊆ D}) J ↔ J ⊆ D) ∧
    (∀ e : Prop, WithinAuthority (fun _ => {_c | e}) J ↔ J = ∅ ∨ e) ∧
    ((∀ c ∈ J, ¬ owed D (K ∩ D) c) ↔ ∀ c ∈ J, ¬ owed D K c) := by
  refine ⟨Iff.rfl, ⟨fun h c hc => h hc hc, fun h _ _ => h⟩, fun e => ?_, by simp [no_owed_iff]⟩
  by_cases he : e <;> simp [WithinAuthority, he, subset_empty_iff]

theorem established_when_signed_iff (Jt Js : Set α) :
    (∀ c ∈ Js, ¬ owed D (K ∩ {_c | Jt ⊆ D}) c) ↔ Js ∩ D ⊆ K ∧ (Js ∩ D = ∅ ∨ Jt ⊆ D) := by
  rw [no_owed_iff, subset_inter_iff]
  by_cases h : Jt ⊆ D <;> simp [h, subset_empty_iff]

theorem signature_shows_breach_iff :
    ((∀ J, J ∩ D ⊆ K → J ⊆ D) ↔ D = univ) ∧
    ∀ e : Set α → Prop, (∀ J, WithinAuthority (fun J => {_c | e J}) J → J ⊆ D) ↔ ∀ J, e J → J ⊆ D := by
  refine ⟨⟨fun h => eq_univ_of_forall fun c => by_contra fun hc => hc (h {c} ?_ rfl), ?_⟩,
    fun e => ⟨fun h J he => h J fun _ _ => he, fun h J hJ c hc => h J (hJ hc) hc⟩⟩
  · rintro _ ⟨rfl, h⟩
    exact (hc h).elim
  · rintro rfl J -
    exact subset_univ J

end Validity

end Cascade.Inquiry.Acceptance

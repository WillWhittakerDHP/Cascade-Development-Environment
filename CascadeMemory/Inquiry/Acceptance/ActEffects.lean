import CascadeMemory.Inquiry.Acceptance.Tests
import Mathlib.Logic.Function.DependsOn

/-!
# What an act of acceptance changes, and which acts are interchangeable

An acceptance may relieve the duty to correct, meet a rule that reads "or an approved alternative", or change the rule.
`relief_alternative_amendment` takes two joints of width 4 under a limit of 3, the first accepted: under relief neither
complies and only the second is still to be corrected; under an approved alternative the first complies and the second
does not; under a limit raised to 4 both comply.

Under "the rule or approved", withdrawing the approvals leaves only pairs of a case and its compliance that were there
before exactly when the open cases narrow and hold no approved breach (`compliance_restricts_iff`).

A history has coordinates `i`, and `a s` is what an act yields in the history `s`.  Acts that read only the coordinates
in `C`, and agree in every history got from `s₀` by changing coordinates in `I`, are always equal exactly when no
coordinate in `C` outside `I` can vary (`agreement_settles_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Acceptance

open Set

theorem relief_alternative_amendment :
    let width := fun _ : Bool => 4
    let accepted : Set Bool := {true}
    ((∀ t, ¬ width t ≤ 3) ∧ ¬ owed {t | ¬ width t ≤ 3} accepted true ∧ owed {t | ¬ width t ≤ 3} accepted false) ∧
    (comp (width true ≤ 3) (true ∈ accepted) ∧ ¬ comp (width false ≤ 3) (false ∈ accepted)) ∧
    ∀ t, width t ≤ 4 := by
  simp [owed, comp]

theorem compliance_restricts_iff {α : Type*} (J J' D K : Set α) :
    pairs id J' (fun c => comp (c ∉ D) (c ∈ (∅ : Set α))) ⊆ pairs id J (fun c => comp (c ∉ D) (c ∈ K)) ↔
      J' ⊆ J ∧ J' ∩ (D ∩ K) = ∅ := by
  have key : ∀ c ∈ J', ((c, comp (c ∉ D) (c ∈ (∅ : Set α))) ∈ pairs id J fun c => comp (c ∉ D) (c ∈ K)) ↔
      c ∈ J ∧ c ∉ D ∩ K := fun c _ => by
    simp only [pairs, comp, id, mem_image, Prod.mk.injEq, eq_iff_iff, mem_inter_iff,
      mem_empty_iff_false]
    constructor
    · rintro ⟨c, hc, rfl, e⟩
      exact ⟨hc, by tauto⟩
    · exact fun ⟨hc, e⟩ => ⟨c, hc, rfl, by tauto⟩
  rw [← disjoint_iff_inter_eq_empty, disjoint_left, subset_def (s := J'), ← forall₂_and]
  exact image_subset_iff.trans (forall₂_congr key)

theorem agreement_settles_iff {ι : Type*} {X : ι → Type*} (s₀ : ∀ i, X i) (C I : Set ι) :
    (∀ a b : (∀ i, X i) → Prop, DependsOn a C → DependsOn b C → EqOn a b {s | ∀ i ∉ I, s i = s₀ i} → a = b) ↔
      ∀ i ∈ C \ I, ∀ x, x = s₀ i := by
  classical
  constructor
  · intro h i hi x
    have := h (fun s => s i = s₀ i) (fun _ => True) (fun s t e => by simp only [e i hi.1]) (fun _ _ _ => rfl)
      fun s hs => eq_true (hs i hi.2)
    simpa using congrFun this (Function.update s₀ i x)
  · intro h a b ha hb hab
    funext s
    have e : ∀ i ∈ C, s i = if i ∈ I then s i else s₀ i := fun i hi => by
      by_cases hI : i ∈ I
      · simp [hI]
      · simp [hI, h i ⟨hi, hI⟩ (s i)]
    rw [ha e, hb e]
    exact hab fun i hi => if_neg hi

end Cascade.Inquiry.Acceptance

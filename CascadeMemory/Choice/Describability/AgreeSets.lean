import CascadeMemory.Choice.Describability.Basic
import CascadeMemory.Choice.Transversal.ExactConverses

/-!
# Agree sets of pairs, domination, and joint observations

For a function-valued demand a maximal insufficient menu is the set of tests on which two situations with
different answers agree.  A describable family contains every menu that breaks, among the parts of `Γ`,
whatever one of its members breaks.  When a menu is read as one joint observation that only gets finer as
the menu grows, the sufficient menus still form an upper family, but it need not be describable by the
breaker sets of the single tests.
-/

set_option autoImplicit false

namespace Cascade.Choice.Describability

open Transversal Transversal.ExactConverses _root_.Inquiry.Resolution

variable {X ι O : Type} {t : ι → X → O} {Γ : Set X}

theorem maximal_insufficient_eq_agree {A : Type} {q : X → A} {M : Set ι}
    (hM : Maximal (· ∉ {J | Sufficient (partIssue q) t J Γ}) M) :
    ∃ x ∈ Γ, ∃ y ∈ Γ, q x ≠ q y ∧ M = {i | t i x = t i y} := by
  have hn : ¬ Sufficient (partIssue q) t M Γ := hM.1
  obtain ⟨z, -, -⟩ : ∃ z ∈ Γ, jointCell t M Γ z ∉ partIssue q := by simpa [Sufficient] using hn
  have : Nonempty A := ⟨q z⟩
  rw [sufficient_partIssue_iff] at hn
  push Not at hn
  obtain ⟨x, hx, y, hy, hq, hag⟩ := hn
  refine ⟨x, hx, y, hy, hq, hM.eq_of_subset (fun h => ?_) hag⟩
  obtain ⟨i, hi, hne⟩ := (sufficient_partIssue_iff q).1 h x hx y hy hq
  exact hne hi

theorem Describable.mem_of_breaks {F : Set (Set ι)} (hD : Describable t Γ F) {J M : Set ι} (hJ : J ∈ F)
    (h : ∀ S ⊆ Γ, ∀ i ∈ J, Breaks t i S → ∃ j ∈ M, Breaks t j S) : M ∈ F := by
  obtain ⟨E, hE, hF⟩ := hD
  refine (hF M).2 fun S hS => ?_
  obtain ⟨i, hi, hb⟩ := (hF J).1 hJ S hS
  exact h S (hE S hS) i hi hb

theorem isUpperSet_sufficient_of_refines {P : Type} {I : Issue X} (hI : IsLowerSet I)
    {tJ : Set ι → X → P}
    (h : ∀ J K, J ⊆ K → ∀ x ∈ Γ, ∀ y ∈ Γ, tJ K x = tJ K y → tJ J x = tJ J y) :
    IsUpperSet {J | Sufficient I tJ {J} Γ} :=
  fun J K hJK => forall_sufficient_imp_iff.2 (by simpa using h J K hJK) I hI

open Classical in
/-- Two tests, each constant when read alone, that together name the situation. -/
noncomputable def onlyTogether (J : Set Bool) (x : Bool) : Bool := if ∀ i, i ∈ J then x else «false»

theorem onlyTogether_not_describable :
    (∀ J K, J ⊆ K → ∀ x y, onlyTogether K x = onlyTogether K y → onlyTogether J x = onlyTogether J y) ∧
    (∀ J, Sufficient (partIssue id) onlyTogether {J} Set.univ ↔ ∀ i, i ∈ J) ∧
    ¬ Describable (single onlyTogether) Set.univ
        {J | Sufficient (partIssue id) onlyTogether {J} Set.univ} := by
  have hs : ∀ J, Sufficient (partIssue id) onlyTogether {J} Set.univ ↔ ∀ i, i ∈ J := fun J => by
    rw [sufficient_partIssue_iff]
    by_cases hJ : ∀ i, i ∈ J <;> simp [onlyTogether, hJ, -Bool.forall_bool]
  refine ⟨fun J K hJK x y => ?_, hs, fun hD => ?_⟩
  · by_cases hJ : ∀ i, i ∈ J
    · simp only [onlyTogether, hJ, fun i => hJK (hJ i)]; exact id
    · simp only [onlyTogether, hJ, if_false, implies_true]
  · refine (hs ∅).1 (hD.mem_of_breaks (J := Set.univ) ((hs _).2 fun _ => trivial) ?_) «true»
    rintro S - i - ⟨x, -, y, -, hne⟩
    have : ¬ ∀ j, j ∈ ({i} : Set Bool) := fun h => by simpa using h (!i)
    exact absurd (by simp only [single, onlyTogether, this, if_false]) hne

end Cascade.Choice.Describability

import CascadeMemory.Choice.Transversal.Basic
import CascadeMemory.Choice.Transversal.Allowance

/-!
# Which upper families of menus are hitting families of breaker sets

Setting: tests `t : ι → X → O`, live part `Γ : Set X`. The breaker set of `S` is
`{i | Breaks t i S}`. A family `F` of menus (`Set ι`) is *describable by breaker sets* if some
family `E` of subsets of `Γ` has `F = {J | ∀ S ∈ E, ∃ i ∈ J, Breaks t i S}`.

For any class `C` of sets of situations, `F` is *describable in `C`* if it is the family of menus breaking every
member of some part of `C` (`DescribableIn`).  This holds iff `F` is described by those members of `C` whose unbroken
tests form a non-member of `F` (`describableIn_iff_canon`), and then every maximal non-member of `F` is the set of tests
that leave some member of `C` unbroken (`DescribableIn.exists_breaks_iff`).  For finite `ι` and upper-closed `F` the
converse holds (`describableIn_iff`); finiteness is necessary (`finite_needed`).

Breaker sets of parts of `Γ` are the case `C = {S | S ⊆ Γ}`: `F` is describable iff every maximal non-member `M` of `F`
has *some* `S ⊆ Γ` whose breaker set is exactly the complement of `M` (`describable_iff`); equivalently
(`describable_iff_cells`) `M = univ` or some joint cell of `Γ` under `M` is broken by every test outside `M`.  The menus
sufficient for a downward-closed issue are describable for any `ι` (`describable_sufficient`).

So a maximal non-member `M ≠ univ` with only singleton joint cells rules out a description
(`not_describable_of_cells_subsingleton`). The converse fails: a family can be undescribable although no maximal
non-member has only singleton joint cells (`Examples.DoubledFourPoint.not_describable_without_subsingleton_cells`).
-/

namespace Cascade.Choice.Describability

open Transversal
open Settling (Inseparable)

variable {X ι O : Type}

/-- `F` is describable by breaker sets of parts of `Γ`: it is the hitting family of the breaker
sets of some family `E` of subsets of `Γ`. -/
def Describable (t : ι → X → O) (Γ : Set X) (F : Set (Set ι)) : Prop :=
  ∃ E : Set (Set X), (∀ S ∈ E, S ⊆ Γ) ∧ ∀ J : Set ι, J ∈ F ↔ ∀ S ∈ E, ∃ i ∈ J, Breaks t i S

/-- The menu `M` is *witnessed* in `Γ`: some part of `Γ` has breaker set exactly `Mᶜ`. -/
def Witnessed (t : ι → X → O) (Γ : Set X) (M : Set ι) : Prop :=
  ∃ S ⊆ Γ, ∀ i, Breaks t i S ↔ i ∉ M

/-- `F` is the family of menus breaking every member of some subclass of `C`.  `Describable t Γ` is the case
`C = {S | S ⊆ Γ}`. -/
def DescribableIn (C : Set (Set X)) (t : ι → X → O) (F : Set (Set ι)) : Prop :=
  ∃ E ⊆ C, ∀ J, J ∈ F ↔ ∀ S ∈ E, ∃ i ∈ J, Breaks t i S

variable {t : ι → X → O} {Γ : Set X} {F : Set (Set ι)} {C : Set (Set X)}

theorem describableIn_iff_canon :
    DescribableIn C t F ↔
      ∀ J, J ∈ F ↔ ∀ S ∈ C, {i | ¬ Breaks t i S} ∉ F → ∃ i ∈ J, Breaks t i S := by
  constructor
  · rintro ⟨E, hE, h⟩ J
    refine ⟨fun hJ S _ hS => ?_, fun hJ => (h J).2 fun S hS => hJ S (hE hS) fun hn => ?_⟩
    · by_contra hc
      push Not at hc
      exact hS ((h _).2 fun T hT => let ⟨i, hi, hb⟩ := (h J).1 hJ T hT; ⟨i, hc i hi, hb⟩)
    · obtain ⟨i, hi, hb⟩ := (h _).1 hn S hS
      exact hi hb
  · exact fun h => ⟨{S ∈ C | {i | ¬ Breaks t i S} ∉ F}, Set.sep_subset .., fun J => (h J).trans
      ⟨fun h S hS => h S hS.1 hS.2, fun h S h1 h2 => h S ⟨h1, h2⟩⟩⟩

theorem DescribableIn.exists_breaks_iff (hD : DescribableIn C t F) {M : Set ι} (hM : Maximal (· ∉ F) M) :
    ∃ S ∈ C, ∀ i, Breaks t i S ↔ i ∉ M := by
  have hn := (describableIn_iff_canon.1 hD M).not.1 hM.1
  push Not at hn
  obtain ⟨S, hS, hF, h⟩ := hn
  exact ⟨S, hS, fun i => ⟨fun hb hi => h i hi hb, fun hi => by_contra fun hb => hi (hM.2 hF h hb)⟩⟩

theorem describableIn_iff [Finite ι] (hF : IsUpperSet F) :
    DescribableIn C t F ↔ ∀ M, Maximal (· ∉ F) M → ∃ S ∈ C, ∀ i, Breaks t i S ↔ i ∉ M := by
  refine ⟨fun hD _ => hD.exists_breaks_iff, fun h => describableIn_iff_canon.2 fun J =>
    ⟨fun hJ S _ hS => ?_, fun hJ => by_contra fun hn => ?_⟩⟩
  · by_contra hc
    push Not at hc
    exact hS (hF hc hJ)
  · obtain ⟨M, hle, hM⟩ := Finite.exists_le_maximal (p := (· ∉ F)) hn
    obtain ⟨S, hS, h⟩ := h M hM
    obtain ⟨i, hi, hb⟩ := hJ S hS (by simpa [h] using hM.1)
    exact (h i).1 hb (hle hi)

theorem exists_cell_of_breaks_iff {S : Set X} (hS : S ⊆ Γ) (hne : S.Nonempty) {M : Set ι}
    (h : ∀ i, Breaks t i S ↔ i ∉ M) :
    ∃ x ∈ Γ, S ⊆ jointCell t M Γ x ∧ ∀ i, Breaks t i (jointCell t M Γ x) ↔ i ∉ M := by
  obtain ⟨x, hx⟩ := hne
  have hsub := subset_jointCell_of_inseparable hS hx (inseparable_iff_not_breaks.2 fun i hi hb => (h i).1 hb hi)
  exact ⟨x, hS hx, hsub, fun i => ⟨fun hb hi => inseparable_iff_not_breaks.1 (jointCell_inseparable x) i hi hb,
    fun hi => ((h i).2 hi).mono hsub⟩⟩

theorem not_breaks_empty (i : ι) : ¬ Breaks t i (∅ : Set X) := by
  rintro ⟨x, hx, -⟩
  exact hx

theorem not_breaks_of_subsingleton {i : ι} {S : Set X} (h : S.Subsingleton) : ¬ Breaks t i S := by
  rintro ⟨x, hx, y, hy, hne⟩
  exact hne (by rw [h hx hy])

theorem witnessed_iff_cell (M : Set ι) :
    Witnessed t Γ M ↔
      M = Set.univ ∨ ∃ x ∈ Γ, ∀ i, Breaks t i (jointCell t M Γ x) ↔ i ∉ M := by
  constructor
  · rintro ⟨S, hSΓ, hS⟩
    rcases S.eq_empty_or_nonempty with rfl | hne
    · left
      ext i
      simp only [Set.mem_univ, iff_true]
      by_contra hi
      exact not_breaks_empty i ((hS i).2 hi)
    · exact .inr ((exists_cell_of_breaks_iff hSΓ hne hS).imp fun _ h => ⟨h.1, h.2.2⟩)
  · rintro (rfl | ⟨x, -, hx⟩)
    · exact ⟨∅, Set.empty_subset _, fun i => by simp [not_breaks_empty i]⟩
    · exact ⟨_, jointCell_subset x, hx⟩

theorem witnessed_of_describable (hD : Describable t Γ F) {M : Set ι}
    (hM : Maximal (· ∉ F) M) : Witnessed t Γ M :=
  DescribableIn.exists_breaks_iff (C := {S | S ⊆ Γ}) hD hM

theorem describable_iff [Finite ι] (hF : IsUpperSet F) :
    Describable t Γ F ↔ ∀ M, Maximal (· ∉ F) M → Witnessed t Γ M :=
  describableIn_iff (C := {S | S ⊆ Γ}) hF

theorem describable_iff_cells [Finite ι] (hF : IsUpperSet F) :
    Describable t Γ F ↔ ∀ M, Maximal (· ∉ F) M →
      M = Set.univ ∨ ∃ x ∈ Γ, ∀ i, Breaks t i (jointCell t M Γ x) ↔ i ∉ M := by
  rw [describable_iff hF]
  exact forall_congr' fun M => imp_congr_right fun _ => witnessed_iff_cell M

theorem describable_iff_canon :
    Describable t Γ F ↔ ∀ J, J ∈ F ↔ ∀ S ⊆ Γ, {i | ¬ Breaks t i S} ∉ F → ∃ i ∈ J, Breaks t i S :=
  describableIn_iff_canon (C := {S | S ⊆ Γ})

/-! ## Degenerate cases -/

theorem describable_empty : Describable t Γ (∅ : Set (Set ι)) :=
  ⟨{∅}, fun S hS => by rw [hS]; exact Set.empty_subset Γ, fun J => by
    simp only [Set.mem_empty_iff_false, Set.mem_singleton_iff, forall_eq, false_iff, not_exists,
      not_and]
    exact fun i _ => not_breaks_empty i⟩

theorem describable_univ : Describable t Γ (Set.univ : Set (Set ι)) :=
  ⟨∅, fun _ h => h.elim, fun J => by simp⟩

theorem describable_emptyΓ_iff :
    Describable t (∅ : Set X) F ↔ F = ∅ ∨ F = Set.univ := by
  constructor
  · rintro ⟨E, hEΓ, hE⟩
    have hE0 : ∀ S ∈ E, S = ∅ := fun S hS => Set.subset_empty_iff.1 (hEΓ S hS)
    rcases E.eq_empty_or_nonempty with rfl | ⟨S, hS⟩
    · right
      exact Set.eq_univ_of_forall fun J => (hE J).2 fun _ h => h.elim
    · left
      refine Set.eq_empty_of_forall_notMem fun J hJ => ?_
      obtain ⟨i, -, hb⟩ := (hE J).1 hJ S hS
      rw [hE0 S hS] at hb
      exact not_breaks_empty i hb
  · rintro (rfl | rfl)
    · exact describable_empty
    · exact describable_univ

theorem finite_needed :
    let F : Set (Set ℕ) := {J | J.Infinite}
    IsUpperSet F ∧ (∀ M, ¬ Maximal (· ∉ F) M) ∧
      ¬ Describable (fun (_ : ℕ) (_ : Unit) => ()) Set.univ F := by
  intro F
  refine ⟨fun A B hAB hA => hA.mono hAB, fun M hM => ?_, ?_⟩
  · have hfin : M.Finite := not_not.1 hM.1
    obtain ⟨n, hn⟩ := hfin.infinite_compl.nonempty
    have hins : insert n M ∉ F := fun h => h (hfin.insert n)
    exact hn (hM.2 hins (Set.subset_insert n M) (Set.mem_insert n M))
  · rintro ⟨E, -, hE⟩
    have nb : ∀ (i : ℕ) (S : Set Unit), ¬ Breaks (fun (_ : ℕ) (_ : Unit) => ()) i S :=
      fun i S ⟨_, _, _, _, h⟩ => h rfl
    rcases E.eq_empty_or_nonempty with rfl | ⟨S, hS⟩
    · exact ((hE ∅).2 fun _ h => h.elim) Set.finite_empty
    · obtain ⟨i, -, hb⟩ := (hE Set.univ).1 Set.infinite_univ S hS
      exact nb i S hb

/-! ## A maximal non-member `M ≠ univ` whose joint cells are singletons rules out a description -/

theorem not_describable_of_cells_unbroken {M : Set ι} (hM : Maximal (· ∉ F) M)
    (hU : M ≠ Set.univ) (hC : ∀ x ∈ Γ, ∀ i, ¬ Breaks t i (jointCell t M Γ x)) :
    ¬ Describable t Γ F := by
  intro hD
  rcases (witnessed_iff_cell M).1 (witnessed_of_describable hD hM) with h | ⟨x, hx, h⟩
  · exact hU h
  · obtain ⟨i, hi⟩ := (Set.ne_univ_iff_exists_notMem M).1 hU
    exact hC x hx i ((h i).2 hi)

theorem not_describable_of_cells_subsingleton {M : Set ι} (hM : Maximal (· ∉ F) M)
    (hU : M ≠ Set.univ) (hC : ∀ x ∈ Γ, (jointCell t M Γ x).Subsingleton) :
    ¬ Describable t Γ F :=
  not_describable_of_cells_unbroken hM hU fun x hx _ => not_breaks_of_subsingleton (hC x hx)

/-! ## Free allowance: static sufficiency is always describable -/

section Sufficient

open _root_.Inquiry.Resolution

theorem describable_sufficient {I : Issue X} (hI : IsLowerSet I) :
    Describable t Γ {J | Sufficient I t J Γ} :=
  ⟨{S | S ⊆ Γ ∧ S.Nonempty ∧ S ∉ I}, fun _ hS => hS.1, fun J => by
    rw [Set.mem_setOf_eq, sufficient_iff_hits hI]
    exact ⟨fun h S hS => h S hS.1 hS.2.1 hS.2.2, fun h S h1 h2 h3 => h S ⟨h1, h2, h3⟩⟩⟩

theorem unresolved_cell_breakers {I : Issue X} (hI : IsLowerSet I) {M : Set ι}
    (hM : Maximal (· ∉ {J | Sufficient I t J Γ}) M) {x : X} (hx : x ∈ Γ)
    (hC : jointCell t M Γ x ∉ I) (i : ι) :
    Breaks t i (jointCell t M Γ x) ↔ i ∉ M := by
  refine ⟨fun hb hi => inseparable_iff_not_breaks.1 (jointCell_inseparable x) i hi hb,
    fun hi => ?_⟩
  have hins : Sufficient I t (insert i M) Γ := by
    by_contra hno
    exact hi (hM.2 hno (Set.subset_insert i M) (Set.mem_insert i M))
  rw [sufficient_iff_hits hI] at hins
  obtain ⟨j, hj, hb⟩ := hins _ (jointCell_subset x) ⟨x, mem_jointCell_self hx⟩ hC
  rcases hj with rfl | hj
  · exact hb
  · exact absurd hb (inseparable_iff_not_breaks.1 (jointCell_inseparable x) j hj)

end Sufficient

/-! ## One reading on four cases

The menus that settle the four cases of `Allowance.Examples.SettleabilityBoundary` in one reading are those containing
test `2` (`settleable_one_iff` there).  Here the family is taken in that form, `{J | 2 ∈ J}`. -/

namespace Examples.AllowanceMenus

open Allowance.Examples

theorem sep01 : ∀ a b : Fin 4, SettleabilityBoundary.t 0 a = SettleabilityBoundary.t 0 b →
    SettleabilityBoundary.t 1 a = SettleabilityBoundary.t 1 b → a = b := by decide

theorem maximal01 : Maximal (· ∉ {J : Set (Fin 3) | 2 ∈ J}) {0, 1} := by
  refine ⟨by simp, fun M' hM' _ i hi => ?_⟩
  have hi2 : i ≠ 2 := fun e => hM' (e ▸ hi)
  fin_cases i
  · simp
  · simp
  · exact absurd rfl hi2

theorem cells01 (x : Fin 4) : (jointCell SettleabilityBoundary.t {0, 1} Set.univ x).Subsingleton := by
  intro y hy z hz
  exact sep01 y z ((hy.2 0 (by simp)).trans (hz.2 0 (by simp)).symm)
    ((hy.2 1 (by simp)).trans (hz.2 1 (by simp)).symm)

theorem not_describable : ¬ Describable SettleabilityBoundary.t Set.univ {J : Set (Fin 3) | 2 ∈ J} :=
  not_describable_of_cells_subsingleton maximal01
    (fun h => by
      have : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := by rw [h]; exact Set.mem_univ 2
      simp at this)
    (fun x _ => cells01 x)

end Examples.AllowanceMenus

end Cascade.Choice.Describability

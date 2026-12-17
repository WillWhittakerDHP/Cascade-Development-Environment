import Research.Choice.Transversal

/-!
# Choice.Describability — which upper families of menus are hitting families of breaker sets

Research Lean (not adopted), commission B014, participant formalizer-1, against Cascade 1.0.1.
Built on `Research/Choice/Transversal.lean` (B011, @ 531c21fcdd8aa8888cc8c03298d3c6e26c5e95a3,
unchanged), whose `Breaks`, `Inseparable`, `jointCell`, `Sufficient` are reused.

Setting: tests `t : ι → X → O`, live part `Γ : Set X`. The breaker set of `S` is
`{i | Breaks t i S}`. A family `F` of menus (`Set ι`) is *describable by breaker sets* if some
family `E` of subsets of `Γ` has `F = {J | ∀ S ∈ E, ∃ i ∈ J, Breaks t i S}`.

Main theorem (`describable_iff`): for finite `ι` and upper-closed `F`, `F` is describable iff every
maximal non-member `M` of `F` has *some* `S ⊆ Γ` whose breaker set is exactly the complement of `M`;
equivalently (`describable_iff_cells`) `M = univ` or some joint cell of `Γ` under `M` is broken by
every test outside `M`. Only the `←` direction uses finiteness and upper closure
(`witnessed_of_describable` needs neither); finiteness is necessary (`finite_needed`).
-/

namespace Choice.Describability

open Choice.Transversal
open A009.Settle (Inseparable)

variable {X ι O : Type}

/-- `F` is describable by breaker sets of parts of `Γ`: it is the hitting family of the breaker
sets of some family `E` of subsets of `Γ`. -/
def Describable (t : ι → X → O) (Γ : Set X) (F : Set (Set ι)) : Prop :=
  ∃ E : Set (Set X), (∀ S ∈ E, S ⊆ Γ) ∧ ∀ J : Set ι, J ∈ F ↔ ∀ S ∈ E, ∃ i ∈ J, Breaks t i S

/-- The menu `M` is *witnessed* in `Γ`: some part of `Γ` has breaker set exactly `Mᶜ`. -/
def Witnessed (t : ι → X → O) (Γ : Set X) (M : Set ι) : Prop :=
  ∃ S ⊆ Γ, ∀ i, Breaks t i S ↔ i ∉ M

/-- The canonical edge family: parts of `Γ` whose unbroken tests form a non-member of `F`. -/
def canonE (t : ι → X → O) (Γ : Set X) (F : Set (Set ι)) : Set (Set X) :=
  {S | S ⊆ Γ ∧ {i | ¬ Breaks t i S} ∉ F}

variable {t : ι → X → O} {Γ : Set X} {F : Set (Set ι)}

theorem not_breaks_empty (i : ι) : ¬ Breaks t i (∅ : Set X) := by
  rintro ⟨x, hx, -⟩
  exact hx

theorem not_breaks_of_subsingleton {i : ι} {S : Set X} (h : S.Subsingleton) : ¬ Breaks t i S := by
  rintro ⟨x, hx, y, hy, hne⟩
  exact hne (by rw [h hx hy])

/-- **Cell form of the witness condition.** A part of `Γ` with breaker set `Mᶜ` exists iff
`M = univ` (take `∅`) or some joint cell of `Γ` under `M` has breaker set `Mᶜ` (an unbroken part
lies in one joint cell, and breaking is monotone, so the whole cell is the best candidate). -/
theorem witnessed_iff_cell (M : Set ι) :
    Witnessed t Γ M ↔
      M = Set.univ ∨ ∃ x ∈ Γ, ∀ i, Breaks t i (jointCell t M Γ x) ↔ i ∉ M := by
  constructor
  · rintro ⟨S, hSΓ, hS⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · left
      ext i
      simp only [Set.mem_univ, iff_true]
      by_contra hi
      exact not_breaks_empty i ((hS i).2 hi)
    · right
      have hins : Inseparable t M S :=
        inseparable_iff_not_breaks.2 fun i hi hb => (hS i).1 hb hi
      have hsub := subset_jointCell_of_inseparable hSΓ hx hins
      refine ⟨x, hSΓ hx, fun i => ⟨fun hb hi => ?_, fun hi => ((hS i).2 hi).mono hsub⟩⟩
      exact inseparable_iff_not_breaks.1 (jointCell_inseparable x) i hi hb
  · rintro (rfl | ⟨x, -, hx⟩)
    · exact ⟨∅, Set.empty_subset _, fun i => by simp [not_breaks_empty i]⟩
    · exact ⟨_, jointCell_subset x, hx⟩

/-- **(⇒), no finiteness, no upper closure.** In a describable family, every maximal non-member is
witnessed. -/
theorem witnessed_of_describable (hD : Describable t Γ F) {M : Set ι}
    (hM : Maximal (· ∉ F) M) : Witnessed t Γ M := by
  obtain ⟨E, hEΓ, hE⟩ := hD
  have hMF : M ∉ F := hM.1
  rw [hE] at hMF
  push_neg at hMF
  obtain ⟨S, hSE, hS⟩ := hMF
  refine ⟨S, hEΓ S hSE, fun i => ⟨fun hb hi => hS i hi hb, fun hi => ?_⟩⟩
  have hins : insert i M ∈ F := by
    by_contra hno
    exact hi (hM.2 hno (Set.subset_insert i M) (Set.mem_insert i M))
  obtain ⟨j, hj, hb⟩ := (hE _).1 hins S hSE
  rcases hj with rfl | hj
  · exact hb
  · exact absurd hb (hS j hj)

/-- Every upper family is contained in the hitting family of its canonical edges. -/
theorem hits_canonE (hF : IsUpperSet F) {J : Set ι} (hJ : J ∈ F) :
    ∀ S ∈ canonE t Γ F, ∃ i ∈ J, Breaks t i S := by
  rintro S ⟨-, hS⟩
  by_contra hc
  push_neg at hc
  exact hS (hF (fun i hi => hc i hi) hJ)

/-- **(⇐), finite tests, upper family.** If every maximal non-member is witnessed, `F` is the
hitting family of its canonical edges. -/
theorem eq_hits_canonE_of_witnessed [Finite ι] (hF : IsUpperSet F)
    (hW : ∀ M, Maximal (· ∉ F) M → Witnessed t Γ M) (J : Set ι) :
    J ∈ F ↔ ∀ S ∈ canonE t Γ F, ∃ i ∈ J, Breaks t i S := by
  refine ⟨hits_canonE hF, fun h => ?_⟩
  by_contra hJ
  obtain ⟨M, hJM, hM⟩ := Finite.exists_le_maximal (p := (· ∉ F)) hJ
  obtain ⟨S, hSΓ, hS⟩ := hW M hM
  have hSE : S ∈ canonE t Γ F := by
    refine ⟨hSΓ, ?_⟩
    have : {i | ¬ Breaks t i S} = M := by
      ext i
      simp only [Set.mem_setOf_eq, hS, not_not]
    rw [this]
    exact hM.1
  obtain ⟨i, hi, hb⟩ := h S hSE
  exact (hS i).1 hb (hJM hi)

/-- **1. Describability theorem.** For finitely many tests and an upper family `F` of menus, `F` is
the hitting family of the breaker sets of some family of parts of `Γ` iff every maximal menu
outside `F` is witnessed: some part of `Γ` is broken by exactly the tests outside it. -/
theorem describable_iff [Finite ι] (hF : IsUpperSet F) :
    Describable t Γ F ↔ ∀ M, Maximal (· ∉ F) M → Witnessed t Γ M :=
  ⟨fun hD _ hM => witnessed_of_describable hD hM,
    fun hW => ⟨canonE t Γ F, fun _ hS => hS.1, eq_hits_canonE_of_witnessed hF hW⟩⟩

/-- **1, cell form.** For finitely many tests and an upper family `F`: `F` is describable iff every
maximal menu `M ∉ F` is either the full menu or has a joint cell of `Γ` broken by every test
outside `M` (and, automatically, by none inside). -/
theorem describable_iff_cells [Finite ι] (hF : IsUpperSet F) :
    Describable t Γ F ↔ ∀ M, Maximal (· ∉ F) M →
      M = Set.univ ∨ ∃ x ∈ Γ, ∀ i, Breaks t i (jointCell t M Γ x) ↔ i ∉ M := by
  rw [describable_iff hF]
  exact forall_congr' fun M => imp_congr_right fun _ => witnessed_iff_cell M

/-- **1, canonical form.** When `F` is describable at all, its canonical edges describe it. -/
theorem describable_iff_canon [Finite ι] (hF : IsUpperSet F) :
    Describable t Γ F ↔ ∀ J : Set ι, J ∈ F ↔ ∀ S ∈ canonE t Γ F, ∃ i ∈ J, Breaks t i S :=
  ⟨fun hD => eq_hits_canonE_of_witnessed hF fun _ hM => witnessed_of_describable hD hM,
    fun h => ⟨canonE t Γ F, fun _ hS => hS.1, h⟩⟩

/-! ## Degenerate cases -/

/-- No menu suffices: describable, by the single edge `∅` (broken by nothing). Any `ι`, any `Γ`. -/
theorem describable_empty : Describable t Γ (∅ : Set (Set ι)) :=
  ⟨{∅}, fun S hS => by rw [hS]; exact Set.empty_subset Γ, fun J => by
    simp only [Set.mem_empty_iff_false, Set.mem_singleton_iff, forall_eq, false_iff, not_exists,
      not_and]
    exact fun i _ => not_breaks_empty i⟩

/-- Every menu suffices: describable, by no edges. -/
theorem describable_univ : Describable t Γ (Set.univ : Set (Set ι)) :=
  ⟨∅, fun _ h => h.elim, fun J => by simp⟩

/-- An upper family containing the empty menu contains every menu, so it is describable. -/
theorem describable_of_empty_mem (hF : IsUpperSet F) (h0 : (∅ : Set ι) ∈ F) :
    Describable t Γ F := by
  have : F = Set.univ := Set.eq_univ_of_forall fun J => hF (Set.empty_subset J) h0
  rw [this]
  exact describable_univ

/-- **Empty live part.** With `Γ = ∅` the only part is `∅`, broken by nothing, so exactly the two
trivial families are describable (any `ι`, any `F`, no upper closure needed). -/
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

/-- **Finiteness of `ι` is needed for (⇐).** Tests indexed by `ℕ` on a one-point type (no test
breaks anything); `F` = infinite menus is upper closed and has no maximal non-member (so the
witness condition holds vacuously), yet it is not describable. -/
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

/-! ## Critic-1's conjecture (B011), the direction that holds -/

/-- If some maximal non-member `M ≠ univ` leaves every joint cell unbroken by every test (e.g. all
its joint cells are singletons), `F` is not describable. Any `ι`. -/
theorem not_describable_of_cells_unbroken {M : Set ι} (hM : Maximal (· ∉ F) M)
    (hU : M ≠ Set.univ) (hC : ∀ x ∈ Γ, ∀ i, ¬ Breaks t i (jointCell t M Γ x)) :
    ¬ Describable t Γ F := by
  intro hD
  rcases (witnessed_iff_cell M).1 (witnessed_of_describable hD hM) with h | ⟨x, hx, h⟩
  · exact hU h
  · obtain ⟨i, hi⟩ := (Set.ne_univ_iff_exists_notMem M).1 hU
    exact hC x hx i ((h i).2 hi)

/-- The singleton-cell form of the conjecture's "if" direction. -/
theorem not_describable_of_cells_subsingleton {M : Set ι} (hM : Maximal (· ∉ F) M)
    (hU : M ≠ Set.univ) (hC : ∀ x ∈ Γ, (jointCell t M Γ x).Subsingleton) :
    ¬ Describable t Γ F :=
  not_describable_of_cells_unbroken hM hU fun x hx _ => not_breaks_of_subsingleton (hC x hx)

/-! ## 2. Free allowance: static sufficiency is always describable -/

section Sufficient

open Inquiry.Resolution

/-- Static sufficiency (free allowance) is describable, by the nonempty non-resolving parts of `Γ`
(`sufficient_iff_hits`). No finiteness. -/
theorem describable_sufficient {I : Issue X} (hI : DownClosed I) :
    Describable t Γ {J | Sufficient I t J Γ} :=
  ⟨{S | S ⊆ Γ ∧ S.Nonempty ∧ S ∉ I}, fun _ hS => hS.1, fun J => by
    rw [Set.mem_setOf_eq, sufficient_iff_hits hI]
    exact ⟨fun h S hS => h S hS.1 hS.2.1 hS.2.2, fun h S h1 h2 h3 => h S ⟨h1, h2, h3⟩⟩⟩

/-- Hence every maximal insufficient menu is witnessed (no finiteness). -/
theorem sufficient_witnessed {I : Issue X} (hI : DownClosed I) {M : Set ι}
    (hM : Maximal (· ∉ {J | Sufficient I t J Γ}) M) : Witnessed t Γ M :=
  witnessed_of_describable (describable_sufficient hI) hM

/-- Directly: every unresolved joint cell of a maximal insufficient menu `M` is broken by every
test outside `M` (and by none inside). -/
theorem unresolved_cell_breakers {I : Issue X} (hI : DownClosed I) {M : Set ι}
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

/-! ## 4. The one-reading witness of `Choice.Allowance.Example`

`Research/Choice/Allowance.lean` (@ 88b2b567, namespace `Choice.Allowance.Example`) proves
`settleable_one_iff : Settleable R t J 1 univ ↔ 2 ∈ J` for the test function copied verbatim
below. That file imports `Research/A009/*`, which clashes with the `Research/A009Copy/Settle.lean`
used by B011's depth witness, and is not on this workspace's base; so here the family is taken in
the form `settleable_one_iff` gives it, `{J | 2 ∈ J}`. Combining the two is a rewrite, not checked
here. -/

namespace AllowanceExample

/-- Verbatim copy (renamed) of `Choice.Allowance.Example.t`. -/
def tAl (i : Fin 3) (x : Fin 4) : Fin 4 :=
  if i = 0 then (if x.val < 2 then 1 else 0)
  else if i = 1 then (if x.val % 2 = 1 then 1 else 0)
  else x

theorem sep01 : ∀ a b : Fin 4, tAl 0 a = tAl 0 b → tAl 1 a = tAl 1 b → a = b := by decide

/-- `{0,1}` is the unique maximal menu without test `2`. -/
theorem maximal01 : Maximal (· ∉ {J : Set (Fin 3) | 2 ∈ J}) {0, 1} := by
  refine ⟨by simp, fun M' hM' _ i hi => ?_⟩
  have hi2 : i ≠ 2 := fun e => hM' (e ▸ hi)
  fin_cases i
  · simp
  · simp
  · exact absurd rfl hi2

theorem cells01 (x : Fin 4) : (jointCell tAl {0, 1} Set.univ x).Subsingleton := by
  intro y hy z hz
  exact sep01 y z ((hy.2 0 (by simp)).trans (hz.2 0 (by simp)).symm)
    ((hy.2 1 (by simp)).trans (hz.2 1 (by simp)).symm)

/-- **4 (second witness), via the describability theorem.** The one-reading family `{J | 2 ∈ J}`
is not describable by breaker sets of parts of `univ`: its maximal non-member `{0,1}` has singleton
joint cells. (With `settleable_one_iff`, this is `Choice.Allowance.Example.no_obstruction_family`.) -/
theorem not_describable : ¬ Describable tAl Set.univ {J : Set (Fin 3) | 2 ∈ J} :=
  not_describable_of_cells_subsingleton maximal01
    (fun h => by
      have : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := by rw [h]; exact Set.mem_univ 2
      simp at this)
    (fun x _ => cells01 x)

end AllowanceExample

end Choice.Describability

import Research.Choice.Describable
import Research.A009.Characterize
import Research.RelativeSplitThreeCoords

open RelativeSplit.Bool3 (fin3_cases)


/-!
# Choice.Describability — describability by *obstructions* vs by arbitrary parts of Γ

Research Lean (not adopted), commission B014, participant critic-1, against Cascade 1.0.1.
Built on `Research/Choice/Describable.lean` @ 1f0959fa (px8rm2vw), unchanged.

`Describable t Γ F` (px8rm2vw) lets the edge family `E` contain *any* parts of `Γ`, resolving ones
included. The stricter reading of "sufficiency is a hitting family of obstructions" asks the edges
to be breaker sets of nonempty non-resolving parts. This file:

* `obsDescribable_iff`: for finitely many tests, an upper family `F` and a downward-closed demand,
  `F` is the hitting family of breaker sets of nonempty non-resolving parts of `Γ` iff every maximal
  `M ∉ F` has an *unresolved* joint cell broken by exactly the tests outside `M`.
* `Dup`: a one-reading example (identify `x` up to merging `2` and `3`; tests "is it 0?",
  "is it 1?", "report x") whose settleable menus `{J | 2 ∈ J}` are describable by breaker sets of
  parts of Γ (the edge `{2,3}`, which resolves) but not by breaker sets of obstructions.
-/

namespace Choice.Describability

open Choice.Transversal Inquiry.Resolution
open A009.Settle (Inseparable)

section General

variable {X ι O : Type}

/-- `F` is the hitting family of breaker sets of nonempty non-resolving parts of `Γ`. -/
def ObsDescribable (I : Issue X) (t : ι → X → O) (Γ : Set X) (F : Set (Set ι)) : Prop :=
  ∃ E : Set (Set X), (∀ S ∈ E, S ⊆ Γ ∧ S.Nonempty ∧ S ∉ I) ∧
    ∀ J : Set ι, J ∈ F ↔ ∀ S ∈ E, ∃ i ∈ J, Breaks t i S

/-- `M` is witnessed by an unresolved joint cell. -/
def ObsWitnessed (I : Issue X) (t : ι → X → O) (Γ : Set X) (M : Set ι) : Prop :=
  ∃ x ∈ Γ, jointCell t M Γ x ∉ I ∧ ∀ i, Breaks t i (jointCell t M Γ x) ↔ i ∉ M

variable {I : Issue X} {t : ι → X → O} {Γ : Set X} {F : Set (Set ι)}

theorem obsWitnessed_of_obsDescribable (hI : DownClosed I) (hD : ObsDescribable I t Γ F)
    {M : Set ι} (hM : Maximal (· ∉ F) M) : ObsWitnessed I t Γ M := by
  obtain ⟨E, hEΓ, hE⟩ := hD
  have hMF : M ∉ F := hM.1
  rw [hE] at hMF
  push_neg at hMF
  obtain ⟨S, hSE, hS⟩ := hMF
  obtain ⟨hSΓ, ⟨x, hx⟩, hSI⟩ := hEΓ S hSE
  have hins : Inseparable t M S := inseparable_iff_not_breaks.2 fun i hi hb => hS i hi hb
  have hsub := subset_jointCell_of_inseparable hSΓ hx hins
  refine ⟨x, hSΓ hx, fun hc => hSI (hI _ _ hsub hc), fun i => ⟨fun hb hi => ?_, fun hi => ?_⟩⟩
  · exact inseparable_iff_not_breaks.1 (jointCell_inseparable x) i hi hb
  · have hins' : insert i M ∈ F := by
      by_contra hno
      exact hi (hM.2 hno (Set.subset_insert i M) (Set.mem_insert i M))
    obtain ⟨j, hj, hb⟩ := (hE _).1 hins' S hSE
    rcases hj with rfl | hj
    · exact hb.mono hsub
    · exact absurd hb (hS j hj)

/-- **Obstruction form of the describability criterion.** -/
theorem obsDescribable_iff [Finite ι] (hI : DownClosed I) (hF : IsUpperSet F) :
    ObsDescribable I t Γ F ↔ ∀ M, Maximal (· ∉ F) M → ObsWitnessed I t Γ M := by
  refine ⟨fun hD _ hM => obsWitnessed_of_obsDescribable hI hD hM, fun hW => ?_⟩
  refine ⟨{S | S ⊆ Γ ∧ S.Nonempty ∧ S ∉ I ∧ {i | ¬ Breaks t i S} ∉ F},
    fun S hS => ⟨hS.1, hS.2.1, hS.2.2.1⟩, fun J => ⟨?_, ?_⟩⟩
  · rintro hJ S ⟨-, -, -, hS⟩
    by_contra hc
    push_neg at hc
    exact hS (hF (fun i hi => hc i hi) hJ)
  · intro h
    by_contra hJ
    obtain ⟨M, hJM, hM⟩ := Finite.exists_le_maximal (p := (· ∉ F)) hJ
    obtain ⟨x, hx, hxI, hS⟩ := hW M hM
    have hSE : jointCell t M Γ x ∈
        {S | S ⊆ Γ ∧ S.Nonempty ∧ S ∉ I ∧ {i | ¬ Breaks t i S} ∉ F} := by
      refine ⟨jointCell_subset x, ⟨x, mem_jointCell_self hx⟩, hxI, ?_⟩
      have : {i | ¬ Breaks t i (jointCell t M Γ x)} = M := by
        ext i
        simp only [Set.mem_setOf_eq, hS, not_not]
      rw [this]
      exact hM.1
    obtain ⟨i, hi, hb⟩ := h _ hSE
    exact (hS i).1 hb (hJM hi)

theorem describable_of_obsDescribable (h : ObsDescribable I t Γ F) : Describable t Γ F :=
  let ⟨E, hE, hF⟩ := h
  ⟨E, fun S hS => (hE S hS).1, hF⟩

end General

/-! ## The separating example: one reading, a resolving edge -/

namespace Dup

open A009.Settle

/-- The acceptable response: the case, with `2` and `3` merged. -/
def c (x : Fin 4) : Fin 4 := if x.val ≤ 2 then x else 2

def R (x y : Fin 4) : Prop := c x = y

/-- `0`: "is it 0?", `1`: "is it 1?", `2`: report `x`. -/
def t (i : Fin 3) (x : Fin 4) : Fin 4 :=
  if i = 0 then (if x = 0 then 1 else 0)
  else if i = 1 then (if x = 1 then 1 else 0)
  else x

theorem not_mem_of_c {S : Set (Fin 4)} {a b : Fin 4} (ha : a ∈ S) (hb : b ∈ S) (h : c a ≠ c b) :
    S ∉ mentionSome R := fun ⟨_, hy⟩ => h ((hy a ha).trans (hy b hb).symm)


/-- One reading suffices exactly with the reporting test. -/
theorem settleable_one_iff (J : Set (Fin 3)) : Settleable R t J 1 Set.univ ↔ 2 ∈ J := by
  constructor
  · intro h
    rcases (settleable_succ_iff R t _ 0 _).1 h with hm | ⟨i, hi, hc⟩
    · exact absurd hm (not_mem_of_c (a := 0) (b := 1) trivial trivial (by decide))
    · simp only [settleable_zero_iff] at hc
      rcases fin3_cases i with rfl | rfl | rfl
      · exact absurd (hc 0) (not_mem_of_c (a := 1) (b := 2)
          ⟨trivial, by decide⟩ ⟨trivial, by decide⟩ (by decide))
      · exact absurd (hc 0) (not_mem_of_c (a := 0) (b := 2)
          ⟨trivial, by decide⟩ ⟨trivial, by decide⟩ (by decide))
      · exact hi
  · intro h
    refine ⟨.ask 2 (fun o => .stop (c o)), ⟨h, fun _ => trivial⟩, ?_⟩
    rintro o x ⟨-, hx⟩
    show c x = c o
    rw [← hx]
    rfl

theorem breaks_23 (i : Fin 3) : Breaks t i ({2, 3} : Set (Fin 4)) ↔ i = 2 := by
  constructor
  · rintro ⟨x, hx, y, hy, hne⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [t]
  · rintro rfl
    exact ⟨2, by simp, 3, by simp, by decide⟩

/-- Describable in px8rm2vw's sense, by the single (resolving) edge `{2,3}`. -/
theorem describable : Describable t Set.univ {J : Set (Fin 3) | Settleable R t J 1 Set.univ} := by
  refine ⟨{{2, 3}}, fun _ _ => Set.subset_univ _, fun J => ?_⟩
  simp only [Set.mem_setOf_eq, settleable_one_iff, Set.mem_singleton_iff, forall_eq, breaks_23]
  exact ⟨fun h => ⟨2, h, rfl⟩, fun ⟨i, hi, e⟩ => e ▸ hi⟩

/-- The edge is not an obstruction: `{2,3}` resolves. -/
theorem edge_resolves : ({2, 3} : Set (Fin 4)) ∈ mentionSome R :=
  ⟨2, fun x hx => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> (show c _ = 2; decide)⟩

theorem agree01 : ∀ a b : Fin 4, t 0 a = t 0 b → t 1 a = t 1 b → c a = c b := by decide

/-- Not describable by breaker sets of obstructions (nonempty non-resolving parts). -/
theorem not_obsDescribable :
    ¬ ObsDescribable (mentionSome R) t Set.univ {J : Set (Fin 3) | Settleable R t J 1 Set.univ} := by
  rintro ⟨E, hE, hJ⟩
  have h01 : ({0, 1} : Set (Fin 3)) ∉ {J : Set (Fin 3) | Settleable R t J 1 Set.univ} := by
    simp only [Set.mem_setOf_eq, settleable_one_iff]
    decide
  rw [hJ] at h01
  push_neg at h01
  obtain ⟨S, hSE, hS⟩ := h01
  obtain ⟨-, -, hSI⟩ := hE S hSE
  apply hSI
  rcases S.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact ⟨0, fun x hx => hx.elim⟩
  · refine ⟨c z, fun x hx => agree01 x z ?_ ?_⟩
    · by_contra hne; exact hS 0 (by simp) ⟨x, hx, z, hz, hne⟩
    · by_contra hne; exact hS 1 (by simp) ⟨x, hx, z, hz, hne⟩

end Dup

end Choice.Describability

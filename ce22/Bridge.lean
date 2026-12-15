import Cascade.Support
import Mathlib.Order.Minimal

/-!
# CE-22 — bridges from `Cascade.Support` to whole answer fields, to Mathlib's `Minimal`, and an
executable essentiality test

Written for CE-22 (investigator-21).  Nothing here is adopted.

1. **A whole answer field is kept by removing premises iff the answers outside it stay excluded**
   (`field_eq_iff_excludes_compl`).  So every comparison "same answer with fewer premises" that the
   scope reports of `Cascade.Answer.Scope` make is, over a premise catalogue, an exclusion test of the
   complement of the full field; with `recorded_iff_support` it is "some support lies inside the kept
   premises" (`field_eq_iff_support`), and for one removal it is "the premise is not essential"
   (`field_eq_diff_iff_not_essential`).  Determination forms: `determined_iff_support_inside`,
   `determined_diff_iff_not_essential`.
2. **`IsSupport` is Mathlib's `Minimal`** on the excluding subsets of the catalogue
   (`isSupport_iff_minimal`).
3. **An executable essentiality test** over a listed background (`essentialB`, `essentialB_iff`).
-/

namespace CE22.SupportBridge
open Cascade.Support Cascade.Answer

variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A}

/-! ## 1. Whole fields -/

/-- **Removing premises keeps the whole answer field iff the answers outside the full field stay
excluded.** -/
theorem field_eq_iff_excludes_compl {R C : Set P} (hRC : R ⊆ C) :
    Field (fam base prem R) q = Field (fam base prem C) q ↔
      Excludes base prem q (Field (fam base prem C) q)ᶜ R := by
  rw [excludes_iff_field, Set.disjoint_compl_right_iff_subset]
  exact ⟨fun h => h.le, fun h => le_antisymm h (field_anti hRC)⟩

/-- The full catalogue always excludes the complement of its own field. -/
theorem excludes_compl_field (C : Set P) :
    Excludes base prem q (Field (fam base prem C) q)ᶜ C :=
  (field_eq_iff_excludes_compl (le_refl C)).1 rfl

/-- **Kept premises keep the field iff some support of the exclusion of the complement of the full
field lies inside them** (finite catalogues). -/
theorem field_eq_iff_support [DecidableEq P] (C R : Finset P) (hR : R ⊆ C) :
    Field (fam base prem (↑R : Set P)) q = Field (fam base prem ↑C) q ↔
      ∃ S, IsSupport base prem q (Field (fam base prem ↑C) q)ᶜ ↑C S ∧ S ⊆ ↑R := by
  rw [field_eq_iff_excludes_compl (Finset.coe_subset.2 hR)]
  exact recorded_iff_support C R hR

/-- **Removing one premise keeps the field iff the premise is not essential** to the exclusion of the
complement of the field (any catalogue). -/
theorem field_eq_diff_iff_not_essential {C : Set P} {p : P} (hp : p ∈ C) :
    Field (fam base prem (C \ {p})) q = Field (fam base prem C) q ↔
      ¬ Essential base prem q (Field (fam base prem C) q)ᶜ C p := by
  rw [field_eq_iff_excludes_compl Set.sdiff_subset]
  constructor
  · rintro h ⟨-, -, h'⟩; exact h' h
  · intro h; by_contra h'; exact h ⟨hp, excludes_compl_field C, h'⟩

/-- **Determination form**: when the full catalogue determines `a`, the kept premises determine `a`
iff some support of the exclusion of the other answers lies inside them (finite catalogues). -/
theorem determined_iff_support_inside [DecidableEq P] (C R : Finset P) (hR : R ⊆ C) {a : A}
    (hC : Field.Determined (fam base prem ↑C) q a) :
    Field.Determined (fam base prem ↑R) q a ↔
      ∃ S, IsSupport base prem q {b | b ≠ a} ↑C S ∧ S ⊆ ↑R := by
  rw [← recorded_iff_support C R hR, determined_iff_excludes]
  exact ⟨fun h => h.2, fun h => ⟨hC.1.mono (fam_anti (Finset.coe_subset.2 hR)), h⟩⟩

/-- **Determination form of single removal**: when `C` determines `a`, removing `p ∈ C` keeps the
determination iff `p` is not essential to the exclusion of the other answers. -/
theorem determined_diff_iff_not_essential {C : Set P} {p : P} (hp : p ∈ C) {a : A}
    (hC : Field.Determined (fam base prem C) q a) :
    Field.Determined (fam base prem (C \ {p})) q a ↔
      ¬ Essential base prem q {b | b ≠ a} C p := by
  have hxC : Excludes base prem q {b | b ≠ a} C := (determined_iff_excludes.1 hC).2
  rw [determined_iff_excludes]
  constructor
  · rintro ⟨-, h⟩ ⟨-, -, h'⟩; exact h' h
  · intro h
    refine ⟨hC.1.mono (fam_anti Set.sdiff_subset), ?_⟩
    by_contra h'; exact h ⟨hp, hxC, h'⟩

/-! ## 2. Supports are minimal elements -/

/-- **`IsSupport` is Mathlib's `Minimal`** on the excluding subsets of the catalogue. -/
theorem isSupport_iff_minimal {X : Set A} {C S : Set P} :
    IsSupport base prem q X C S ↔ Minimal (fun T => T ⊆ C ∧ Excludes base prem q X T) S := by
  constructor
  · rintro ⟨hSC, hx, hmin⟩
    refine ⟨⟨hSC, hx⟩, fun T hT hTS => ?_⟩
    by_contra hST
    exact hmin T ⟨hTS, hST⟩ hT.2
  · rintro ⟨⟨hSC, hx⟩, hmin⟩
    exact ⟨hSC, hx, fun T hTS hxT => hTS.2 (hmin ⟨hTS.1.trans hSC, hxT⟩ hTS.1)⟩

/-! ## 3. An executable essentiality test over a listed background -/

/-- Premise `p` is essential: it is listed, the catalogue excludes, and the catalogue without (every
occurrence of) `p` does not. -/
def essentialB [DecidableEq P] (bs : List M) (prem : P → M → Bool) (q : M → A) (X : A → Bool)
    (C : List P) (p : P) : Bool :=
  decide (p ∈ C) && excludesB bs prem q X C && !excludesB bs prem q X (C.filter (· ≠ p))

theorem essentialB_iff [DecidableEq P] (bs : List M) (prem : P → M → Bool) (q : M → A)
    (X : A → Bool) (C : List P) (p : P) :
    essentialB bs prem q X C p = true ↔
      Essential {m | m ∈ bs} (fun p m => prem p m = true) q {a | X a = true} {r | r ∈ C} p := by
  have e : ({r | r ∈ C} : Set P) \ {p} = {r | r ∈ C.filter (· ≠ p)} := by
    ext r; simp [List.mem_filter]
  unfold essentialB Essential
  rw [e, ← excludesB_iff, ← excludesB_iff]
  simp [and_assoc]

/-- One exclusion test per premise decides every premise's essentiality: the essential premises of a
listed catalogue, computed. -/
def essentialsB [DecidableEq P] (bs : List M) (prem : P → M → Bool) (q : M → A) (X : A → Bool)
    (C : List P) : List P :=
  C.filter (essentialB bs prem q X C)

theorem mem_essentialsB [DecidableEq P] (bs : List M) (prem : P → M → Bool) (q : M → A)
    (X : A → Bool) (C : List P) (p : P) :
    p ∈ essentialsB bs prem q X C ↔
      Essential {m | m ∈ bs} (fun p m => prem p m = true) q {a | X a = true} {r | r ∈ C} p := by
  unfold essentialsB
  rw [List.mem_filter, essentialB_iff]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨h.1, h⟩

end CE22.SupportBridge

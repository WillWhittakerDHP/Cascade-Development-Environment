import Cascade.Support
import CascadeMemory.Withdrawal.Core
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.TFAE

/-!
# Withdrawal · keeping a particular exclusion

The premise sets that exclude the answers `X` (`Cascade.Support.Excludes`) form an upward closed family, whose grounds
inside a catalogue are the supports `Cascade.Support.IsSupport`.  Withdrawing `Y` from a minimal-ground complete
catalogue keeps the exclusion exactly when some support avoids `Y` (`exclusion_survives_iff`), and completeness is
needed for this to hold for every `Y` (`excluding_minComplete_iff`).  Finite catalogues are complete, and so is every
catalogue when finitely many situations of the base answer in `X` (`compact_excluding_of_finite`,
`minComplete_of_compact`).  A determined answer is the exclusion of every other answer over a nonempty family, so the
same criterion governs it (`determined_survives_iff`).

When the essential premises exclude, they are the only support (`isSupport_iff_eq_essential`).  On a minimal-ground
complete catalogue that excludes, this is so exactly when every relevant premise is essential, and exactly when there is
one support (`unique_support_tfae`).
-/

namespace Cascade.Withdrawal
open Cascade.Support Cascade.Answer

variable {M A P : Type} (base : Set M) (prem : P → M → Prop) (q : M → A) (X : Set A)

/-- The premise sets that exclude `X`. -/
def Excluding : Set (Set P) := {S | Excludes base prem q X S}

variable {base prem q X}

theorem isUpperSet_excluding : IsUpperSet (Excluding base prem q X) :=
  fun _ _ h hS => Excludes.mono hS h

theorem grounds_excluding_iff (C S : Set P) :
    S ∈ Grounds (Excluding base prem q X) C ↔ IsSupport base prem q X C S :=
  Iff.rfl

theorem exclusion_survives_iff {C : Set P} (hc : MinComplete (Excluding base prem q X) C) (Y : Set P) :
    Excludes base prem q X (C \ Y) ↔ ∃ S, IsSupport base prem q X C S ∧ Disjoint S Y :=
  survives_iff isUpperSet_excluding hc Y

theorem exclusion_survives_iff_finite {C : Set P} (hC : C.Finite) (Y : Set P) :
    Excludes base prem q X (C \ Y) ↔ ∃ S, IsSupport base prem q X C S ∧ Disjoint S Y :=
  exclusion_survives_iff (minComplete_of_finite _ hC) Y

theorem exclusion_dies_iff {C : Set P} (hc : MinComplete (Excluding base prem q X) C) (Y : Set P) :
    ¬ Excludes base prem q X (C \ Y) ↔ ∀ S, IsSupport base prem q X C S → (S ∩ Y).Nonempty :=
  dies_iff isUpperSet_excluding hc Y

theorem excludes_sub_iff {C : Set P} (hc : MinComplete (Excluding base prem q X) C) {T : Set P}
    (hT : T ⊆ C) : Excludes base prem q X T ↔ ∃ S, IsSupport base prem q X C S ∧ S ⊆ T :=
  mem_iff_ground_sub isUpperSet_excluding hc hT

theorem isSupport_sdiff_iff (C Y S : Set P) :
    IsSupport base prem q X (C \ Y) S ↔ IsSupport base prem q X C S ∧ Disjoint S Y := by
  have h := Set.ext_iff.1 (grounds_sdiff (Excluding base prem q X) C Y) S
  exact h

theorem excluding_minComplete_iff (C : Set P) :
    MinComplete (Excluding base prem q X) C ↔
      ∀ Y, Excludes base prem q X (C \ Y) → ∃ S, IsSupport base prem q X C S ∧ Disjoint S Y :=
  minComplete_iff_survives isUpperSet_excluding C

theorem essential_iff_forall_support' {C : Set P} (hc : MinComplete (Excluding base prem q X) C)
    (hx : Excludes base prem q X C) (p : P) :
    Essential base prem q X C p ↔ p ∈ C ∧ ∀ S, IsSupport base prem q X C S → p ∈ S := by
  have h := single_dies_iff (isUpperSet_excluding (base := base) (prem := prem) (q := q) (X := X)) hc p
  constructor
  · intro he; exact ⟨he.1, fun S hS => he.mem_support hS⟩
  · rintro ⟨hp, hall⟩; exact ⟨hp, hx, h.2 hall⟩

theorem isSupport_iff_eq_essential {C : Set P} (hE : Excludes base prem q X {p | Essential base prem q X C p})
    (S : Set P) : IsSupport base prem q X C S ↔ S = {p | Essential base prem q X C p} := by
  constructor
  · intro hS
    by_contra hne
    exact hS.2.2 _ (Set.ssubset_iff_subset_ne.2 ⟨fun p hp => Essential.mem_support hp hS, Ne.symm hne⟩) hE
  · rintro rfl
    exact ⟨fun p hp => hp.1, hE, fun T hT hx => hT.2 fun p hp => by_contra fun hn =>
      (hp : Essential base prem q X C p).2.2 (hx.mono fun r hr => ⟨(hT.1 hr).1, fun e => hn (e ▸ hr)⟩)⟩

theorem unique_support_tfae {C : Set P} (hc : MinComplete (Excluding base prem q X) C)
    (hx : Excludes base prem q X C) : List.TFAE [
      ∀ p, Relevant base prem q X C p → Essential base prem q X C p,
      Excludes base prem q X {p | Essential base prem q X C p},
      ∃! S, IsSupport base prem q X C S,
      ∀ S, IsSupport base prem q X C S ↔ S = {p | Essential base prem q X C p}] := by
  tfae_have 1 → 2 := fun h => by
    obtain ⟨S, hS, -⟩ := (excludes_sub_iff hc subset_rfl).1 hx
    exact hS.2.1.mono fun p hp => h p ⟨S, hS, hp⟩
  tfae_have 2 → 4 := isSupport_iff_eq_essential
  tfae_have 4 → 3 := fun h => ⟨_, (h _).2 rfl, fun S hS => (h S).1 hS⟩
  tfae_have 3 → 1 := fun ⟨S, _, hu⟩ p ⟨T, hT, hp⟩ =>
    (essential_iff_forall_support' hc hx p).2 ⟨hT.1 hp, fun U hU => hu U hU ▸ hu T hT ▸ hp⟩
  tfae_finish

theorem compact_excluding_of_finite (hK : {m | m ∈ base ∧ q m ∈ X}.Finite) :
    Compact (Excluding base prem q X) := by
  intro S hS
  have key : ∀ m : {m | m ∈ base ∧ q m ∈ X}, ∃ p ∈ S, ¬ prem p m := by
    rintro ⟨m, hb, hX⟩
    by_contra hn
    push Not at hn
    exact hS m ⟨hb, hn⟩ hX
  choose f hfS hf using key
  have := hK.to_subtype
  exact ⟨Set.range f, Set.range_subset_iff.2 hfS, Set.finite_range f,
    fun m hm hX => hf ⟨m, hm.1, hX⟩ (hm.2 _ ⟨_, rfl⟩)⟩

/-! ## An infinite catalogue that is not complete

The catalogue of `Cascade.Support.Infinite` excludes and has no support, so the criterion fails there for the empty
withdrawal. -/

theorem excluding_infinite_not_minComplete :
    ¬ MinComplete (Excluding Set.univ Cascade.Support.Infinite.prem Cascade.Support.Infinite.q Set.univ)
      (Set.univ : Set ℕ) := by
  intro hc
  obtain ⟨S, -, hS⟩ := hc Set.univ subset_rfl Cascade.Support.Infinite.catalogue_excludes
  exact Cascade.Support.Infinite.no_support S ⟨Set.subset_univ S, hS.1, hS.2⟩

/-! ## A determined answer -/

theorem determined_sub_iff {C : Set P} {a : A}
    (hc : MinComplete (Excluding base prem q {b | b ≠ a}) C)
    (hd : Field.Determined (fam base prem C) q a) {T : Set P} (hT : T ⊆ C) :
    Field.Determined (fam base prem T) q a ↔ ∃ S, IsSupport base prem q {b | b ≠ a} C S ∧ S ⊆ T := by
  rw [determined_iff_excludes, excludes_sub_iff hc hT]
  exact ⟨fun h => h.2, fun h => ⟨hd.1.mono (fam_anti hT), h⟩⟩

theorem determined_survives_iff {C : Set P} {a : A}
    (hc : MinComplete (Excluding base prem q {b | b ≠ a}) C)
    (hd : Field.Determined (fam base prem C) q a) (Y : Set P) :
    Field.Determined (fam base prem (C \ Y)) q a ↔
      ∃ S, IsSupport base prem q {b | b ≠ a} C S ∧ Disjoint S Y := by
  rw [determined_iff_excludes, exclusion_survives_iff hc]
  exact ⟨fun h => h.2, fun h => ⟨hd.1.mono (fam_anti Set.sdiff_subset), h⟩⟩

end Cascade.Withdrawal

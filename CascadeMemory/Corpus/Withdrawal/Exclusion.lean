import Cascade.Support
import CascadeMemory.Corpus.Withdrawal.Core

/-!
# Withdrawal · keeping a particular exclusion

The family here is the adopted one: the premise sets that exclude the answers `X`
(`Cascade.Support.Excludes`).  It is upward closed, its grounds inside a catalogue are exactly the adopted
supports, and the survival criterion of `Core` becomes: withdrawing `Y` keeps the exclusion exactly when
some support avoids `Y`.  A determined answer is the exclusion of every other answer over a nonempty
family, so the same criterion governs it; and withdrawal can lose a determined answer but cannot change it.
-/

namespace Corpus.Withdrawal
open Cascade.Support Cascade.Answer

variable {M A P : Type} (base : Set M) (prem : P → M → Prop) (q : M → A) (X : Set A)

/-- The premise sets that exclude `X`. -/
def Excluding : Set (Set P) := {S | Excludes base prem q X S}

variable {base prem q X}

theorem isUpperSet_excluding : IsUpperSet (Excluding base prem q X) :=
  fun _ _ h hS => Excludes.mono hS h

/-- **The grounds of an exclusion inside a catalogue are its adopted supports.** -/
theorem grounds_excluding_iff (C S : Set P) :
    S ∈ Grounds (Excluding base prem q X) C ↔ IsSupport base prem q X C S :=
  Iff.rfl

/-- **Survival of a particular exclusion.**  On a minimal-ground complete catalogue, withdrawing `Y` keeps
the exclusion of `X` exactly when some support avoids `Y`. -/
theorem exclusion_survives_iff {C : Set P} (hc : MinComplete (Excluding base prem q X) C) (Y : Set P) :
    Excludes base prem q X (C \ Y) ↔ ∃ S, IsSupport base prem q X C S ∧ Disjoint S Y :=
  survives_iff isUpperSet_excluding hc Y

/-- The finite case: every finite catalogue is complete. -/
theorem exclusion_survives_iff_finite {C : Set P} (hC : C.Finite) (Y : Set P) :
    Excludes base prem q X (C \ Y) ↔ ∃ S, IsSupport base prem q X C S ∧ Disjoint S Y :=
  exclusion_survives_iff (minComplete_of_finite _ hC) Y

/-- **The hitting form.**  A withdrawal loses the exclusion exactly when it meets every support. -/
theorem exclusion_dies_iff {C : Set P} (hc : MinComplete (Excluding base prem q X) C) (Y : Set P) :
    ¬ Excludes base prem q X (C \ Y) ↔ ∀ S, IsSupport base prem q X C S → (S ∩ Y).Nonempty :=
  dies_iff isUpperSet_excluding hc Y

/-- **The kept-premises form.**  Inside a complete catalogue, a subset excludes exactly when a support of
the catalogue lies inside it. -/
theorem excludes_sub_iff {C : Set P} (hc : MinComplete (Excluding base prem q X) C) {T : Set P}
    (hT : T ⊆ C) : Excludes base prem q X T ↔ ∃ S, IsSupport base prem q X C S ∧ S ⊆ T :=
  mem_iff_ground_sub isUpperSet_excluding hc hT

/-- recovers: B005.WithdrawalSurvival.isSupport_withdraw_iff @ exp:d8c33d4a4223b50e65f9e5caaf25bcbbe714f4e9

**The supports left after a withdrawal are the supports that avoid it.**  No hypothesis. -/
theorem isSupport_sdiff_iff (C Y S : Set P) :
    IsSupport base prem q X (C \ Y) S ↔ IsSupport base prem q X C S ∧ Disjoint S Y := by
  have h := Set.ext_iff.1 (grounds_sdiff (Excluding base prem q X) C Y) S
  exact h

/-- **Completeness is exactly the hypothesis.**  The criterion holds for every withdrawal from `C` iff
every excluding subset of `C` contains a support. -/
theorem excluding_minComplete_iff (C : Set P) :
    MinComplete (Excluding base prem q X) C ↔
      ∀ Y, Excludes base prem q X (C \ Y) → ∃ S, IsSupport base prem q X C S ∧ Disjoint S Y :=
  minComplete_iff_survives isUpperSet_excluding C

/-- **Single withdrawal.**  With the catalogue excluding and complete, a premise is essential exactly
when it lies in every support. -/
theorem essential_iff_forall_support' {C : Set P} (hc : MinComplete (Excluding base prem q X) C)
    (hx : Excludes base prem q X C) (p : P) :
    Essential base prem q X C p ↔ p ∈ C ∧ ∀ S, IsSupport base prem q X C S → p ∈ S := by
  have h := single_dies_iff (isUpperSet_excluding (base := base) (prem := prem) (q := q) (X := X)) hc p
  constructor
  · intro he; exact ⟨he.1, fun S hS => he.mem_support hS⟩
  · rintro ⟨hp, hall⟩; exact ⟨hp, hx, h.2 hall⟩

/-! ## The adopted infinite catalogue is not complete -/

/-- `Cascade.Support.Infinite`: the catalogue excludes and has no support, so it is not complete, and the
criterion fails there for the empty withdrawal. -/
theorem excluding_infinite_not_minComplete :
    ¬ MinComplete (Excluding Set.univ Cascade.Support.Infinite.prem Cascade.Support.Infinite.q Set.univ)
      (Set.univ : Set ℕ) := by
  intro hc
  obtain ⟨S, -, hS⟩ := hc Set.univ subset_rfl Cascade.Support.Infinite.catalogue_excludes
  exact Cascade.Support.Infinite.no_support S ⟨Set.subset_univ S, hS.1, hS.2⟩

/-! ## A determined answer -/

/-- recovers: RR13.determined_sub_eq @ exp:5014b89873ac318c8bf742b2ca197a08e144002b

**Withdrawal cannot change a determined answer.**  If the catalogue determines `a` and a part of it
determines `b`, then `b = a`: withdrawal can lose a determined answer, never replace it. -/
theorem determined_sub_eq {C T : Set P} (hT : T ⊆ C) {a b : A}
    (ha : Field.Determined (fam base prem C) q a) (hb : Field.Determined (fam base prem T) q b) :
    b = a := by
  obtain ⟨m, hm⟩ := ha.1
  rw [← hb.2 m (fam_anti hT hm), ha.2 m hm]

/-- **A determined answer inside a complete catalogue.**  If `C` determines `a`, a subset of `C` still
determines `a` exactly when it contains a support of the exclusion of every other answer. -/
theorem determined_sub_iff {C : Set P} {a : A}
    (hc : MinComplete (Excluding base prem q {b | b ≠ a}) C)
    (hd : Field.Determined (fam base prem C) q a) {T : Set P} (hT : T ⊆ C) :
    Field.Determined (fam base prem T) q a ↔ ∃ S, IsSupport base prem q {b | b ≠ a} C S ∧ S ⊆ T := by
  rw [determined_iff_excludes, excludes_sub_iff hc hT]
  exact ⟨fun h => h.2, fun h => ⟨hd.1.mono (fam_anti hT), h⟩⟩

/-- **Survival of a determined answer.**  What is left after withdrawing `Y` still determines `a` exactly
when a support of the exclusion of every other answer avoids `Y`. -/
theorem determined_survives_iff {C : Set P} {a : A}
    (hc : MinComplete (Excluding base prem q {b | b ≠ a}) C)
    (hd : Field.Determined (fam base prem C) q a) (Y : Set P) :
    Field.Determined (fam base prem (C \ Y)) q a ↔
      ∃ S, IsSupport base prem q {b | b ≠ a} C S ∧ Disjoint S Y := by
  rw [determined_iff_excludes, exclusion_survives_iff hc]
  exact ⟨fun h => h.2, fun h => ⟨hd.1.mono (fam_anti Set.sdiff_subset), h⟩⟩

end Corpus.Withdrawal

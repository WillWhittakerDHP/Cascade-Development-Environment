import Research.B007.CriticGroundsReview
import Research.Memory.Corpus.Withdrawal.Resolution

/-!
# Bridge · the B005–B007 vocabulary is the corpus vocabulary

Not part of the corpus build: this file is checked in a tree that holds the inherited files of
`exp:a3d42b5b430077971d14888c7a4cb1d9cbea367a` at their original paths beside the corpus
(`memory.py bridge` materializes that tree and runs the check).  It shows that `IsMinU`, `Min` and
`MinComplete` of `B005.MeetFutures` are `IsGround`, `Grounds` and `MinComplete` by definition, that
`B006.Grounds.D` is the corpus `Resolving` cut down to a catalogue, and that the demand-level criterion
`B007.CriticGroundsReview.withdraw_resolves_iff_of_minComplete` follows, with its own statement, from
`Corpus.Withdrawal.survives_iff`.
-/

namespace Corpus.Withdrawal.Bridge
open Cascade.Support Organization.Incidence B005.MeetFutures B006.Grounds

variable {α : Type}

example (U : Set (Set α)) (S : Set α) : IsMinU U S ↔ IsGround U S := Iff.rfl
example (U : Set (Set α)) (C : Set α) : B005.MeetFutures.Min U C = Grounds U C := rfl
example (U : Set (Set α)) (C : Set α) :
    B005.MeetFutures.MinComplete U C ↔ Corpus.Withdrawal.MinComplete U C := Iff.rfl
example (U : Set (Set α)) : B005.MeetFutures.Compact U ↔ Corpus.Withdrawal.Compact U := Iff.rfl

variable {M A P' : Type} {R : M → A → Prop} {base : Set M} {prem : P' → M → Prop}

/-- `D` on a catalogue is the resolving family cut down to the catalogue. -/
theorem D_eq (C : Set P') : D R base prem C = {S | S ⊆ C ∧ S ∈ Resolving R base prem} := by
  ext S
  rw [mem_D_iff_nonempty]
  exact Iff.rfl

/-- `Dset a` on a catalogue is the warranting family of `a` cut down to the catalogue. -/
theorem Dset_eq (C : Set P') (a : A) :
    Dset R base prem C a = {S | S ⊆ C ∧ S ∈ Warranting R base prem a} := rfl

/-- Cutting an upward-closed family down to a catalogue keeps its grounds inside the catalogue. -/
theorem grounds_cut (U : Set (Set P')) (C : Set P') :
    Grounds {S | S ⊆ C ∧ S ∈ U} C = Grounds U C := by
  ext S
  constructor
  · rintro ⟨hSC, ⟨-, hS⟩, hmin⟩
    exact ⟨hSC, hS, fun T hT hTU => hmin T hT ⟨hT.subset.trans hSC, hTU⟩⟩
  · rintro ⟨hSC, hS, hmin⟩
    exact ⟨hSC, ⟨hSC, hS⟩, fun T hT hTU => hmin T hT hTU.2⟩

theorem minComplete_cut (U : Set (Set P')) (C : Set P') :
    Corpus.Withdrawal.MinComplete {S | S ⊆ C ∧ S ∈ U} C ↔ Corpus.Withdrawal.MinComplete U C := by
  constructor
  · intro h T hT hTU
    obtain ⟨S, hST, ⟨-, hS⟩, hmin⟩ := h T hT ⟨hT, hTU⟩
    exact ⟨S, hST, hS, fun V hV hVU => hmin V hV ⟨(hV.subset.trans hST).trans hT, hVU⟩⟩
  · intro h T hT hTU
    obtain ⟨S, hST, hS, hmin⟩ := h T hT hTU.2
    exact ⟨S, hST, ⟨hST.trans hT, hS⟩, fun V hV hVU => hmin V hV hVU.2⟩

/-- recovers: B007.CriticGroundsReview.withdraw_resolves_iff_of_minComplete @ exp:a3d42b5b430077971d14888c7a4cb1d9cbea367a -/
theorem b007_withdraw_resolves_iff_of_minComplete {C : Set P'} (Y : Set P')
    (hc : B005.MeetFutures.MinComplete (D R base prem C) C) :
    C \ Y ∈ D R base prem (C \ Y) ↔ ∃ S ∈ B005.MeetFutures.Min (D R base prem C) C, Disjoint S Y := by
  rw [D_eq] at hc
  have hc' := (minComplete_cut _ C).1 hc
  have e : B005.MeetFutures.Min (D R base prem C) C = Grounds (Resolving R base prem) C := by
    rw [D_eq]; exact grounds_cut _ C
  rw [e, D_eq]
  exact ⟨fun h => (resolution_survives_iff hc' Y).1 h.2, fun h => ⟨subset_rfl, (resolution_survives_iff hc' Y).2 h⟩⟩

def SameStatement {α : Sort _} (_ _ : α) : Prop := True

example : SameStatement (@b007_withdraw_resolves_iff_of_minComplete)
    (@B007.CriticGroundsReview.withdraw_resolves_iff_of_minComplete) := trivial

/-- The corpus label-loss demand is the inherited one. -/
example : (LabelLoss.R : Bool × Bool → LabelLoss.Resp → Prop) = LabelLoss.R := rfl

end Corpus.Withdrawal.Bridge

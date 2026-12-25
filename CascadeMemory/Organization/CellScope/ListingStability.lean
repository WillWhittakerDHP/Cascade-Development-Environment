import CascadeMemory.Organization.CellScope.CallLocality
import Cascade.Examples.Supplied

/-!
# The converse of marker soundness fails

When the marker is `listed`, the verdict is the same over every listing extension (`Spec.cellScope_listed`,
`Spec.listing_invariant`).  *Listing-stable* (`ListingStable`) is that conclusion itself, and does not imply `listed`:

* (a) an uncalled law reads a cell blob: marker `cellBlobs`, stable, and `listed` when law calls are followed
  (`a_witness`, `a_markerC`);
* (b) a description the question does not read has an unlisted candidate: marker `unlisted`, also with law calls
  followed, stable (`b_witness`, `b_markerC`);
  (b′) an unlisted candidate under a tautological question: marker `unlisted`, stable (`b2_witness`);
* (c) a question reads a cell blob in a disjunct that cannot matter: marker `cellBlobs`, stable (`c_witness`).

The value `unclassifiedAlong` is returned only for stable questions (`listingStable_of_unclassifiedAlong`,
`MarkerValues.lean`).  Reading the same cell blob alone is not stable: a listing extension that lists a new
bearer first renumbers the cells (`Counterexamples.cell_unstable`).

The classification: one perspective, one class (`gas`, blob `2`); bearer `10` listed and gas; `13`
unlisted.  Blob `0` root, `1` perspective, `2` class, cells from `3`.
-/

namespace Cascade.Organization.CellScope.Listing
open Cascade Cascade.Reference _root_.Organization.CellGen
open Cascade.Examples.Supplied (world world_admissible)

/-- The verdict over every listing extension is the verdict over `S`. -/
def ListingStable (S : Spec) (I : Input) (q : Question) : Prop :=
  ∀ S' : Spec, Spec.ListingExtension S S' →
    semanticAnswer { I with org := S'.org } q = semanticAnswer { I with org := S.org } q

/-! ## Determined verdicts, for any supplier -/

theorem verdict_yes {A : Atoms} {I : InputA} {q : Question} (hex : ∃ W, AdmissibleA A I W)
    (hall : ∀ W, AdmissibleA A I W →
      fsemA A I.nDesc W I.laws [] q.presup ∧ fsemA A I.nDesc W I.laws [] q.body) :
    semanticAnswerA A I q = .determined .yes := by
  obtain ⟨W, hW⟩ := hex
  have hy : PossibleAnsA A I q .yes := ⟨W, hW, by simp [answerOfA, (hall W hW).1, (hall W hW).2]⟩
  have hn : ¬ PossibleAnsA A I q .no := by
    rintro ⟨W', hW', h⟩; simp [answerOfA, (hall W' hW').1, (hall W' hW').2] at h
  have hi : ¬ PossibleAnsA A I q .inapplicable := by
    rintro ⟨W', hW', h⟩; simp [answerOfA, (hall W' hW').1, (hall W' hW').2] at h
  unfold semanticAnswerA possSemA
  simp [hy, hn, hi, Verdict.ofPoss]

theorem verdict_no {A : Atoms} {I : InputA} {q : Question} (hex : ∃ W, AdmissibleA A I W)
    (hall : ∀ W, AdmissibleA A I W →
      fsemA A I.nDesc W I.laws [] q.presup ∧ ¬ fsemA A I.nDesc W I.laws [] q.body) :
    semanticAnswerA A I q = .determined .no := by
  obtain ⟨W, hW⟩ := hex
  have hy : ¬ PossibleAnsA A I q .yes := by
    rintro ⟨W', hW', h⟩; simp [answerOfA, (hall W' hW').1, (hall W' hW').2] at h
  have hn : PossibleAnsA A I q .no := ⟨W, hW, by simp [answerOfA, (hall W hW).1, (hall W hW).2]⟩
  have hi : ¬ PossibleAnsA A I q .inapplicable := by
    rintro ⟨W', hW', h⟩; simp [answerOfA, (hall W' hW').1, (hall W' hW').2] at h
  unfold semanticAnswerA possSemA
  simp [hy, hn, hi, Verdict.ofPoss]

theorem ref0 {A : Atoms} {I : InputA} {W : World} (hW : AdmissibleA A I W) (h1 : 0 < I.nDesc)
    {b : Nat} (h2 : I.cands.getD 0 [] = [some b]) : W.ref 0 = some b := by
  have := hW.dom 0
  rw [InputA.candOf, if_pos h1, h2] at this
  simpa using this

/-- One description, with the single candidate `b`. -/
def single (S : Spec) (b : ℕ) : Input := ⟨1, [[some b]], S.org, [], [], [], []⟩

theorem semanticAnswer_single (S : Spec) {b X : Nat} : semanticAnswer ⟨1, [[some b]], S.org, [], [], [], []⟩
    ⟨.denotes (.d 0), .constituent X (.d 0)⟩ =
      .determined (open Classical in if S.org.atoms.constituent X b then .yes else .no) := by
  rw [Organization.Atoms.semanticAnswer_eq]
  have hex : ∃ W, AdmissibleA S.org.atoms ⟨1, [[some b]], [], [], [], []⟩ W :=
    ⟨world [some b], world_admissible rfl rfl _ rfl (by simp)⟩
  split_ifs with h
  · exact verdict_yes hex fun W hA => by simp [fsemA, Tm.eval, ref0 hA (Nat.one_pos) rfl, h]
  · exact verdict_no hex fun W hA => by simp [fsemA, Tm.eval, ref0 hA (Nat.one_pos) rfl, h]

namespace Counterexamples

def S : Spec := ⟨1, [0], [10], fun k b => k == 0 && b == 10⟩

theorem gas10 {S' : Spec} (h : Spec.ListingExtension S S') : S'.org.atoms.constituent 2 10 := by
  have h0 : S.org.atoms.holds (.constituent 2) 10 :=
    (S.constituent_classBlob_iff (X := 2) (by decide) 10).2 ⟨by decide, by unfold Spec.ClassPred; decide⟩
  exact (h.holds_agree (k := .constituent 2) (by decide) (by decide)).1 h0

/-- The question "does description 0 denote a gas bearer?". -/
def qGas : Question := ⟨.denotes (.d 0), .constituent 2 (.d 0)⟩

/-! ### (a) an uncalled law reads a cell blob -/

def Ia : Input := ⟨1, [[some 10]], S.org, [], [], [], [⟨0, .constituent 3 (.d 0)⟩]⟩

theorem a_marker : S.cellScope Ia qGas = .cellBlobs [3] := by decide

theorem a_keysC : relevantKeysC Ia.toA qGas = [.constituent 2] := by
  simp [relevantKeysC, ckeys, qGas, Ia, Input.toA]

theorem a_markerC : cellScopeC S Ia qGas = .listed := by
  unfold cellScopeC gapsC readPerspsC; rw [a_keysC]; decide

theorem a_witness : ListingStable S Ia qGas ∧ S.cellScope Ia qGas = .cellBlobs [3] :=
  ⟨fun _ h => (cellScopeC_listed_sound S a_markerC h).symm, a_marker⟩

/-! ### (b) an unlisted candidate the verdict cannot depend on -/

/-- Description `1` has the unlisted candidate `13`; the question reads only description `0`. -/
def Ib : Input := ⟨2, [[some 10], [some 13]], S.org, [], [], [], []⟩

theorem b_marker : S.cellScope Ib qGas = .unlisted [13] := by decide
theorem b_keysC : relevantKeysC Ib.toA qGas = [.constituent 2] := by
  simp [relevantKeysC, ckeys, qGas, Ib, Input.toA]
theorem b_markerC : cellScopeC S Ib qGas = .unlisted [13] := by
  unfold cellScopeC gapsC readPerspsC; rw [b_keysC]; decide

theorem b_yes {S' : Spec} (h : Spec.ListingExtension S S') :
    semanticAnswer { Ib with org := S'.org } qGas = .determined .yes := by
  rw [Organization.Atoms.semanticAnswer_eq]
  show semanticAnswerA S'.org.atoms Ib.toA qGas = _
  apply verdict_yes
  · exact ⟨world [some 10, some 13], world_admissible rfl rfl _ rfl (by decide)⟩
  · intro W hW
    have h0 : W.ref 0 = some 10 := ref0 hW (by decide) rfl
    simp only [qGas, fsemA, Tm.eval]
    simp [h0, gas10 h]

theorem b_witness : ListingStable S Ib qGas ∧ S.cellScope Ib qGas = .unlisted [13] :=
  ⟨fun _ h => by rw [b_yes h, b_yes (Spec.ListingExtension.refl S)], b_marker⟩

/-- (b′) A tautological question about an unlisted candidate. -/
def Ib2 : Input := ⟨1, [[some 13]], S.org, [], [], [], []⟩
def qTaut : Question := ⟨.tt, .or (.constituent 2 (.d 0)) (.not (.constituent 2 (.d 0)))⟩

theorem b2_marker : S.cellScope Ib2 qTaut = .unlisted [13] := by decide

theorem b2_yes (S' : Spec) : semanticAnswer { Ib2 with org := S'.org } qTaut = .determined .yes := by
  rw [Organization.Atoms.semanticAnswer_eq]
  show semanticAnswerA S'.org.atoms Ib2.toA qTaut = _
  apply verdict_yes
  · exact ⟨world [some 13], world_admissible rfl rfl _ rfl (by decide)⟩
  · intro W _
    simp only [qTaut, fsemA]
    exact ⟨trivial, Classical.em _⟩

theorem b2_witness : ListingStable S Ib2 qTaut ∧ S.cellScope Ib2 qTaut = .unlisted [13] :=
  ⟨fun S' _ => by rw [b2_yes S', b2_yes S], b2_marker⟩

/-! ### (c) a question that reads a cell blob, and is stable -/

def Ic : Input := ⟨1, [[some 10]], S.org, [], [], [], []⟩
def qOr : Question := ⟨.denotes (.d 0), .or (.constituent 2 (.d 0)) (.constituent 3 (.d 0))⟩

theorem c_marker : S.cellScope Ic qOr = .cellBlobs [3] := by decide
theorem c_keysC : relevantKeysC Ic.toA qOr = [.constituent 2, .constituent 3] := by
  simp [relevantKeysC, ckeys, qOr, Ic, Input.toA]
theorem c_markerC : cellScopeC S Ic qOr = .cellBlobs [3] := by
  unfold cellScopeC gapsC readPerspsC; rw [c_keysC]; decide

theorem c_yes {S' : Spec} (h : Spec.ListingExtension S S') :
    semanticAnswer { Ic with org := S'.org } qOr = .determined .yes := by
  rw [Organization.Atoms.semanticAnswer_eq]
  show semanticAnswerA S'.org.atoms Ic.toA qOr = _
  apply verdict_yes
  · exact ⟨world [some 10], world_admissible rfl rfl _ rfl (by decide)⟩
  · intro W hW
    have h0 : W.ref 0 = some 10 := ref0 hW (by decide) rfl
    simp only [qOr, fsemA, Tm.eval]
    simp [h0, gas10 h]

theorem c_witness : ListingStable S Ic qOr ∧ S.cellScope Ic qOr = .cellBlobs [3] ∧
    cellScopeC S Ic qOr = .cellBlobs [3] :=
  ⟨fun _ h => by rw [c_yes h, c_yes (Spec.ListingExtension.refl S)], c_marker, c_markerC⟩

/-! ### The cell blob alone -/

def qCell : Question := ⟨.denotes (.d 0), .constituent 3 (.d 0)⟩

/-- The extension listing `11` (in no class) *before* `10`: its first realized signature is `11`'s. -/
def S2 : Spec := ⟨1, [0], [11, 10], fun k b => k == 0 && b == 10⟩

theorem S2_ext : Spec.ListingExtension S S2 :=
  ⟨rfl, rfl, by decide, fun _ _ _ => rfl⟩

theorem cell3_S : S.org.atoms.constituent 3 10 :=
  ⟨by decide, (Cascade.Org.mem_constSet S.org S.acyclic ⟨3, by decide⟩ 10).1 (by decide)⟩

theorem cell3_S2 : ¬ S2.org.atoms.constituent 3 10 := by
  rintro ⟨h, hc⟩
  have hn : 10 ∉ S2.org.constSet ⟨3, by decide⟩ := by decide
  exact hn ((Cascade.Org.mem_constSet S2.org S2.acyclic _ 10).2 hc)

theorem cell_unstable : ¬ ListingStable S Ic qCell := by
  intro h
  have no := (semanticAnswer_single S2).trans (congrArg _ (if_neg cell3_S2))
  have yes := (semanticAnswer_single S).trans (congrArg _ (if_pos cell3_S))
  cases no.symm.trans ((h S2 S2_ext).trans yes)

end Counterexamples
end Cascade.Organization.CellScope.Listing

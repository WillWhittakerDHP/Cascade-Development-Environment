import CascadeMemory.Organization.CellScope.ReachedDescriptions

/-!
# Agreement on the interpretations admitted by one supplier is not enough

Two suppliers that agree at the referents of the interpretations admissible under either give the same verdict
(`Cascade.Organization.CellScope.Listing.semanticAnswerA_congr_reach`).  Agreement at the referents of those admissible
under one of them does not suffice, even when there are some: the other supplier can allow a further referent, about
which the two were never compared.
-/

set_option autoImplicit false

namespace Cascade.Reference.Locality
open Cascade.Organization.CellScope.Listing

theorem one_sided_agreement_insufficient : ∃ (A A' : Atoms) (I : InputA) (q : Question),
    (∀ W, AdmissibleA A I W → ∀ k d b, W.ref d = some b → (A.holds k b ↔ A'.holds k b)) ∧
      semanticAnswerA A I q = .determined .yes ∧ PossibleAnsA A' I q .no := by
  let I : InputA := ⟨1, [[some 0, some 1]], [], [], [.constituent 0 (.d 0)], []⟩
  let q : Question := ⟨.tt, .member 0 (.d 0)⟩
  let T : AtomTable := ⟨1, [(.constituent 0, 0), (.member 0, 0)]⟩
  let T' : AtomTable := ⟨1, [(.constituent 0, 0), (.constituent 0, 1), (.member 0, 0)]⟩
  let V (b : ℕ) : World := ⟨fun d => if d = 0 then some b else none, fun _ => true, fun _ _ => true⟩
  have adm (T : AtomTable) (b : ℕ) (hb : b < 2) (h : (.constituent 0, b) ∈ T.entries) :
      AdmissibleA T.toAtoms I (V b) := by
    refine ⟨fun d => ?_, fun _ _ _ _ => rfl, ?_, by simp [I]⟩
    · by_cases hd : d = 0 <;> simp [V, I, InputA.candOf, hd]; omega
    · simpa [I, V, fsemA, Tm.eval, AtomTable.toAtoms, Atoms.ofHolds] using h
  have ref W (hW : AdmissibleA T.toAtoms I W) : W.ref 0 = some 0 := by
    have hd := hW.dom 0
    have hc := hW.cons _ (List.mem_singleton_self _)
    simp only [fsemA, Tm.eval] at hc
    obtain ⟨b, hb, h⟩ := hc
    simp_all [T, AtomTable.toAtoms, Atoms.ofHolds]
  refine ⟨T.toAtoms, T'.toAtoms, I, q, fun W hW k d b hb => ?_, ?_, V 1, adm T' 1 (by simp) (by simp [T']), ?_⟩
  · have hd := hW.dom d
    by_cases h : d = 0
    · obtain rfl : 0 = b := by simpa [h, ref W hW] using hb
      simp [T, T', AtomTable.toAtoms]
    · simp [I, InputA.candOf, hb, h] at hd
  · refine verdict_yes ⟨V 0, adm T 0 (by simp) (by simp [T])⟩ fun W hW => ?_
    simp [q, fsemA, Tm.eval, ref W hW, T, AtomTable.toAtoms, Atoms.ofHolds]
  · simp [answerOfA, q, V, fsemA, Tm.eval, T', AtomTable.toAtoms, Atoms.ofHolds]

end Cascade.Reference.Locality

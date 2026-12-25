import CascadeMemory.Organization.CellScope.ListingStability

/-!
# Locality at the descriptions a question reaches

`reach` lists the pairs (key, description) at which `fsemA` can consult its supplier.  Two suppliers
that agree at the bearers which the interpretations admissible under either refer to through reached pairs
give the same verdict (`semanticAnswerA_congr_reach`).  So a question whose reached pairs name class blobs, and only
descriptions with every candidate listed, is listing-stable (`ReachListed.listingStable`), whatever
the candidates of other descriptions.
-/

set_option autoImplicit false

namespace Cascade.Organization.CellScope.Listing
open Cascade Cascade.Reference _root_.Organization.CellGen

theorem semanticAnswerA_congr_reach {A A' : Atoms} {I : InputA} {q : Question}
    (h : ∀ W, AdmissibleA A I W ∨ AdmissibleA A' I W → AgreeReached A A' W (reached I q)) :
    semanticAnswerA A I q = semanticAnswerA A' I q := by
  have hp (a : Ans) : PossibleAnsA A I q a ↔ PossibleAnsA A' I q a := by
    constructor
    · rintro ⟨W, hW, rfl⟩
      obtain ⟨hW', he⟩ := admissibleA_congr_reach (h W (.inl hW)) hW
      exact ⟨W, hW', he.symm⟩
    · rintro ⟨W, hW, rfl⟩
      obtain ⟨hW', he⟩ := admissibleA_congr_reach (fun p hp b hb => (h W (.inr hW) p hp b hb).symm) hW
      exact ⟨W, hW', he.symm⟩
  unfold semanticAnswerA possSemA
  congr 2 <;> exact decide_eq_decide.2 (hp _)

/-- The listing marker read at reached pairs only: each names a class blob, and a description all of whose
candidates are listed. -/
def ReachListed (S : Spec) (I : Input) (q : Question) : Prop :=
  ∀ p ∈ reached I.toA q, p.1.whole < S.classBlobBound ∧ ∀ o ∈ I.toA.candOf p.2, ∀ b ∈ o, b ∈ S.bs

instance (S : Spec) (I : Input) (q : Question) : Decidable (ReachListed S I q) := by
  unfold ReachListed; infer_instance

theorem ReachListed.listingStable {S : Spec} {I : Input} {q : Question} (h : ReachListed S I q) :
    ListingStable S I q := by
  intro S' hS
  rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq]
  refine (semanticAnswerA_congr_reach fun W hW p hp b hb => ?_).symm
  have hd : W.ref p.2 ∈ I.toA.candOf p.2 := hW.elim (·.dom _) (·.dom _)
  exact hS.holds_agree (h p hp).1 ((h p hp).2 _ hd b hb)

theorem reachListed_of_cellScopeC {S : Spec} {I : Input} {q : Question} (h : cellScopeC S I q = .listed) :
    ReachListed S I q := by
  obtain ⟨hb, hk⟩ := cellScopeC_listed S h
  refine fun p hp => ⟨hk _ (reached_keys hp), fun o ho b hbo => hb b ?_⟩
  obtain rfl : o = some b := hbo
  by_cases hd : p.2 < I.toA.nDesc
  · simp only [InputA.candBearers, List.mem_flatMap, List.mem_range, List.mem_filterMap, id_eq]
    exact ⟨p.2, hd, _, ho, rfl⟩
  · simp [InputA.candOf, hd] at ho

theorem Counterexamples.b_reachListed : ReachListed S Ib qGas ∧ cellScopeC S Ib qGas = .unlisted [13] :=
  ⟨by simp [ReachListed, reached, reach, qGas, Ib, Input.toA]; decide, b_markerC⟩

end Cascade.Organization.CellScope.Listing

import Cascade.Answer.Readings
import CascadeMemory.Organization.CellScope.PrefixExtensions

/-!
# The listing extensions of a classification as readings of one record

`extensionSpace` has one stratum member, the classification, with its listing extensions as meanings and the verdict
over an extension as the answer.  The space is invariant exactly when the question is listing-stable
(`extensionSpace_invariant_iff`), and exactly then there is one possible answer
(`extensionSpace_possible_eq_singleton_iff`).  Where the relevant keys are below the class-blob bound, finitely many
canonical extensions attain every possible answer (`extensionSpace_possible_iff_canonical`).

With the extensions as stratum members instead, one meaning each, the space is invariant whatever the verdicts are
(`Space.pointwise_invariant`).
-/

set_option autoImplicit false

namespace Cascade.Organization.CellScope.Listing
open Cascade Cascade.Answer.Readings Cascade.Reference _root_.Organization.CellGen

/-- The meanings of the single member are the listing extensions of `S`; the answer at one is the verdict over it. -/
noncomputable def extensionSpace (S : Spec) (I : Input) (q : Question) : Space Unit Spec Verdict where
  base _ := True
  within _ S' := Spec.ListingExtension S S'
  cons _ _ := True
  ans _ S' := semanticAnswer { I with org := S'.org } q

variable (S : Spec) (I : Input) (q : Question)

theorem extensionSpace_possible_eq_singleton_iff (v : Verdict) :
    {w | (extensionSpace S I q).Possible w} = {v} ↔
      ListingStable S I q ∧ semanticAnswer { I with org := S.org } q = v := by
  simp only [Set.eq_singleton_iff_unique_mem, Set.mem_ofPred_eq, Space.Possible, extensionSpace, ListingStable]
  constructor
  · rintro ⟨-, h⟩
    have h0 := h _ ⟨(), trivial, S, .refl S, trivial, rfl⟩
    exact ⟨fun S' hS => (h _ ⟨(), trivial, S', hS, trivial, rfl⟩).trans h0.symm, h0⟩
  · rintro ⟨h, rfl⟩
    exact ⟨⟨(), trivial, S, .refl S, trivial, rfl⟩, fun w ⟨_, _, S', hS, _, e⟩ => e ▸ h S' hS⟩

theorem extensionSpace_invariant_iff : (extensionSpace S I q).Invariant ↔ ListingStable S I q := by
  rw [Space.invariant_iff]
  constructor
  · intro h S' hS
    obtain ⟨_, _, hf⟩ := h _ ⟨(), trivial, S, .refl S, trivial, rfl⟩
    exact (hf S' hS).2
  · rintro h _ ⟨_, _, S', hS, _, rfl⟩
    exact ⟨(), trivial, fun S'' hS' => ⟨trivial, (h S'' hS').trans (h S' hS).symm⟩⟩

theorem extensionSpace_possible_iff_canonical (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.classBlobBound)
    (v : Verdict) : (extensionSpace S I q).Possible v ↔
      ∃ α ∈ assigns (unlistedCands S I) S.K,
        semanticAnswer { I with org := (extend S (unlistedCands S I) α).org } q = v := by
  constructor
  · rintro ⟨_, _, S', hS, _, rfl⟩
    obtain ⟨β, hβ, hab⟩ := cover_assigns S.K (assignOf S') (unlistedCands S I)
    exact ⟨β, hβ, verdict_extend hk hS hab⟩
  · rintro ⟨α, _, rfl⟩
    exact ⟨(), trivial, _, extend_ext .., trivial, rfl⟩

end Cascade.Organization.CellScope.Listing

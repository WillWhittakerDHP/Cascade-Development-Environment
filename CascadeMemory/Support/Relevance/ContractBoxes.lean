import CascadeMemory.Support.Relevance.DepartedReadings
import CascadeMemory.Support.Relevance.JointPotentialBridge
import CascadeMemory.Support.Relevance.Examples.AlternativeSlots

/-!
# Contracts as a box of readings, and as premises

At a fixed situation the readings of a joint question that lie within the contracts at its essential instances form a
box, so the junta theorem holds on them.  The essential instances are the least set of instances at which it is enough
to check a reading against its contract, whatever the contracts, provided each allows some value.

For one box the sets of instances enough to check are the excluding sets of a premise catalogue whose premise `i` says
that the reading keeps contract `i`.  For the constraint `T1 ∨ T2` with both contracted true, each of these premises is
a support and neither is essential, although both instances are essential to the contribution.
-/

set_option autoImplicit false

namespace Cascade.Support.Relevance

theorem gateSound_iff_excludes {ι β γ : Type} {f : (ι → β) → γ} {E : Set ι} {K : ι → β → Prop} :
    GateSound f E K ↔ Excludes Set.univ (fun i σ => K i (σ i)) f {c | ¬ ∃ τ, Within K τ ∧ f τ = c} E :=
  ⟨fun h σ hσ hn => hn (h σ hσ.2), fun h σ hσ => not_not.1 (h σ ⟨trivial, hσ⟩)⟩

namespace JointPotentialBridge
open Form.Joint

variable (J : JInput) (s : JSit) (q : JQ)

theorem withinEss_junta :
    (∃ K : String × List ℕ → Set Prop, {x | J.WithinEss s q (cur x)} = {x | ∀ p, x p ∈ K p}) ∧
      GraftClosed {x | J.WithinEss s q (cur x)} ∧
      (∀ p, PRelevant {x | J.WithinEss s q (cur x)} (outF J s q) p ↔
        Flip {x | J.WithinEss s q (cur x)} (outF J s q) p) ∧
      Determines {x | J.WithinEss s q (cur x)} (outF J s q)
        {p | Flip {x | J.WithinEss s q (cur x)} (outF J s q) p} := by
  have hK : ∃ K : String × List ℕ → Set Prop, {x | J.WithinEss s q (cur x)} = {x | ∀ p, x p ∈ K p} :=
    ⟨fun p => {a | J.Essential s q p → ∀ lo hi, J.contractLf p.1 p.2 = some (lo, hi) →
      (lo.holds J.pres s.G s.v → a) ∧ (a → hi.holds J.pres s.G s.v)}, rfl⟩
  have hg : GraftClosed {x | J.WithinEss s q (cur x)} := by
    obtain ⟨K, h⟩ := hK
    exact h ▸ graftClosed_box K
  have hd : Determines {x | J.WithinEss s q (cur x)} (outF J s q) ↑(J.readInsts s.ref q).toFinset :=
    fun x _ y _ => determines_read J s q x trivial y trivial
  exact ⟨hK, hg, graft_relevant_iff_flip hg _ hd, (graft_least hg _ hd).1⟩

theorem essential_least_gate :
    IsLeast {E | ∀ K : String × List ℕ → Prop → Prop, (∀ p, ∃ b, K p b) → GateSound (outF J s q) E K}
      {p | J.Essential s q p} := by
  simp only [essential_iff_flip]
  exact ⟨flip_gate_sound _ (determines_read J s q), fun _ hE _ => gate_contains_flip hE⟩

end JointPotentialBridge

namespace Limits.OrBox
open Examples.Disjunction

theorem alternative_premises :
    (∀ S : Set (Fin 2), IsSupport Set.univ (fun i σ => σ i = true) ff {false} Set.univ S ↔ ∃ i, S = {i}) ∧
      ∀ i, ¬ Essential Set.univ (fun i σ => σ i = true) ff {false} Set.univ i := by
  have hX : {c | ¬ ∃ τ, Within SingleFlip.Examples.OrBox.K τ ∧ ff τ = c} = {false} := by
    ext c
    cases c
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
      rintro ⟨τ, hτ, h⟩
      simp [ff, show τ 0 = true from hτ 0] at h
    · simpa using ⟨fun _ => true, fun _ => rfl, rfl⟩
  have hx (E : Set (Fin 2)) : Excludes Set.univ (fun i σ => σ i = true) ff {false} E ↔ E.Nonempty :=
    hX ▸ gateSound_iff_excludes.symm.trans gateSound_iff
  constructor
  · intro S
    simp only [IsSupport, hx, Set.subset_univ, true_and, Set.not_nonempty_iff_eq_empty]
    refine ⟨fun ⟨⟨i, hi⟩, hm⟩ => ⟨i, by_contra fun hne => ?_⟩, ?_⟩
    · exact Set.singleton_ne_empty i (hm {i} (Set.ssubset_iff_subset_ne.2 ⟨by simpa using hi, Ne.symm hne⟩))
    · rintro ⟨i, rfl⟩
      exact ⟨Set.singleton_nonempty i, fun T hT => Set.ssubset_singleton_iff.1 hT⟩
  · rintro i ⟨-, -, h⟩
    exact h ((hx _).2 ⟨i + 1, trivial, by fin_cases i <;> decide⟩)

end Limits.OrBox

namespace Examples.AlternativeSlots
open _root_.Form Form.Joint Form.Joint.JInput Form.JointSlotsDemo Form.JointPotentialDemo JointPotentialBridge

theorem outF_or {m1 m2 : SF Arg} {s : JSit} (hs : (Jor m1 m2).Potential s) :
    ∃ a, ∀ x, outF (Jor m1 m2) s qAttr x =
      open Classical in if x ("T1", [0]) ∨ x ("T2", [0]) then some a else none := by
  have h0 : s.ref 0 = some 0 := by
    have := (potential_frame _ hs).dom 0
    simpa [candOf, Jor] using this
  refine ⟨(Jor m1 m2).jAnsS s qAttr fun _ _ => True, fun x => ?_⟩
  have hc : (Jor m1 m2).ConsUnder s (cur x) ↔ x ("T1", [0]) ∨ x ("T2", [0]) := by
    simp [ConsUnder, Jor, T1, T2, jholdsS, h0, cur]
  by_cases h : x ("T1", [0]) ∨ x ("T2", [0])
  · rw [outF, if_pos (hc.2 h), if_pos h]; rfl
  · rw [outF, if_neg (hc.not.2 h), if_neg h]

end Examples.AlternativeSlots

end Cascade.Support.Relevance

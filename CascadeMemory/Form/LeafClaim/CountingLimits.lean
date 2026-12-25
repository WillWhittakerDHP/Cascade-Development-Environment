import CascadeMemory.Form.LeafClaim.PortionFormulas
import Form.LeafClaimWitness

/-!
# Counting portions

No claim of `QF`, with or without route and incidence atoms, says over the completions of the one-holder presentation
that at most one portion has a given feature (`allQF_cannot_count`).

The leaf claim `oneLeaf`, "the open holder of `OneHolder.P` has at most one leaf", compares two bound leaves and tells
one leaf from two (`native_counts_pair`) on a pair of completions without connections on which every claim of `QF`
agrees (`OneHolder.dup_invariant_edgeless`).  Its body is in neither of the classes of `Claim.bodyClass`.  It has no
negation; its denial, "at least two leaves", agrees on the completions with no negation-free claim, even with universal
quantifiers (`no_positive_two_leaves`).
-/

open Form Form.Pres Cascade.Form.LeafClaim.PortionFormulas Cascade.Form.LeafClaim.PortionFormulas.OneHolder
namespace Cascade.Form.LeafClaim.CountingLimits

theorem allQF_cannot_count :
    ¬ ∃ p : QF, ∀ G w, OneHolder.P.Completes G → (p.holds OneHolder.P G w ↔ AtMostOne OneHolder.P G w 2 30) := by
  rintro ⟨p, h⟩
  have one : AtMostOne OneHolder.P Gr wr2 2 30 := by
    intro l hl m hm _ _ _ _
    simp only [Gr, List.mem_singleton] at hl hm
    exact hl.trans hm.symm
  have two := (h _ _ Gr2_completes).1 ((dup_invariant_edgeless (by decide) (by decide) rfl p).2
    ((h _ _ Gr_completes).2 one))
  have eqn := two 101 (by decide) 100 (by decide)
    ⟨2, rfl, OneHolder.P.self_mem_ups _⟩ ⟨2, rfl, OneHolder.P.self_mem_ups _⟩ (by decide) (by decide)
  omega

open _root_.Form.LeafClaim

def oneLeaf : Claim := .all 0 2 (.all 1 2 (.same 0 1))

theorem native_counts_pair :
    Claim.eval OneHolder.P Gr Env.empty oneLeaf = true ∧
    Claim.eval OneHolder.P (dupC Gr 100 101) Env.empty oneLeaf = false ∧
    Claim.bodyClass oneLeaf = none := by decide

theorem no_positive_two_leaves : oneLeaf.Positive ∧
    ¬ ∃ p : Claim, p.Positive ∧ ∀ G, OneHolder.P.Completes G →
      (Claim.holds OneHolder.P G Env.empty p ↔ ¬ Claim.holds OneHolder.P G Env.empty oneLeaf) := by
  refine ⟨trivial, ?_⟩
  rintro ⟨p, hp, h⟩
  have two : ¬ Claim.holds OneHolder.P (dupC Gr 100 101) Env.empty oneLeaf := by
    rw [← Claim.eval_iff _ _ (by decide)]; decide
  have one : Claim.holds OneHolder.P Gr Env.empty oneLeaf := by
    rw [← Claim.eval_iff _ _ (by decide)]; decide
  have d (y : ℕ) : OneHolder.P.denB (dupC Gr 100 101) y 100 = OneHolder.P.denB Gr y 100 ∧
      OneHolder.P.denB (dupC Gr 100 101) y 101 = OneHolder.P.denB Gr y 100 := ⟨rfl, rfl⟩
  have hf : LeafMap OneHolder.P (dupC Gr 100 101) Gr fun _ => 100 := by
    refine ⟨by decide, by decide, fun a ha y hy => ?_⟩
    rw [← denB_iff] at hy ⊢
    rcases (by simpa [dupC_leaves, Gr] using ha : a = 101 ∨ a = 100) with rfl | rfl
    · rwa [(d y).2] at hy
    · rwa [(d y).1] at hy
  have ho : OntoLeaves OneHolder.P (dupC Gr 100 101) Gr fun _ => 100 := by
    intro b hb y hy
    obtain rfl : b = 100 := by simpa [Gr] using hb
    exact ⟨100, by decide, by rw [← denB_iff] at hy ⊢; rwa [(d y).1], rfl⟩
  exact (h _ Gr_completes).1 (holds_map_positive hf ho (by decide) (fun _ => id) p Env.empty hp
    ((h _ Gr2_completes).2 two)) one

end Cascade.Form.LeafClaim.CountingLimits

import CascadeMemory.Support.Relevance.QuestionRelevance
import Form.JointPotential

/-!
# Essential slot instances as the full-product case of the pair catalogue

The coordinates are slot instances `ι = String × List ℕ`, a reading is `x : ι → Prop`, and the contribution of a
reading at `s` to `q` is `outF J s q x`, `none` when the constraints fail and else `some` of the answer.  Its kernel is
`Form.Joint.JInput.SameOut` (`sameOut_iff`).  An instance that is `Form.Joint.JInput.Essential` at `s` is a flip of the
contribution over all readings, and so, the full product being graft-closed and the read list `readInsts` a finite
determining set, also an essential and a relevant premise of the pair catalogue (`essential_iff_support`).  The
essential instances at `s` are the least set that determines the contribution there (`essential_least`).

The two examples derive `Form.Joint.JInput.sameOut_of_agree_essential` and `Form.Joint.JInput.essential_mem` from
`graft_least` and `flip_mem_of_determines`.
-/

namespace Cascade.Support.Relevance.JointPotentialBridge
open Relevance Form.Joint

/-- Curry a reading of instances into a slot valuation. -/
def cur (x : String × List ℕ → Prop) : String → List ℕ → Prop := fun n a => x (n, a)

open Classical in
/-- The contribution of a reading at `s` to `q`: `none` if not admitted, else the answer. -/
noncomputable def outF (J : JInput) (s : JSit) (q : JQ) (x : String × List ℕ → Prop) :
    Option Cascade.Ans :=
  if J.ConsUnder s (cur x) then some (J.jAnsS s q (cur x)) else none

variable (J : JInput) (s : JSit) (q : JQ)

theorem sameOut_iff (x y : String × List ℕ → Prop) :
    J.SameOut s q (cur x) (cur y) ↔ outF J s q x = outF J s q y := by
  unfold JInput.SameOut outF
  by_cases h1 : J.ConsUnder s (cur x) <;> by_cases h2 : J.ConsUnder s (cur y) <;> simp [h1, h2]

theorem determines_read :
    Determines Set.univ (outF J s q) ↑(J.readInsts s.ref q).toFinset := by
  intro x _ y _ h
  refine (sameOut_iff J s q x y).1 (J.sameOut_of_read fun p hp => ?_)
  exact Iff.of_eq (h p (by simpa using hp))

theorem essential_iff_flip (p : String × List ℕ) :
    J.Essential s q p ↔ Flip Set.univ (outF J s q) p := by
  constructor
  · rintro ⟨σ, σ', hag, hn⟩
    refine ⟨fun r => σ r.1 r.2, trivial, fun r => σ' r.1 r.2, trivial, fun j hj => ?_, ?_⟩
    · exact propext (hag j.1 j.2 (by simpa using hj))
    · exact fun h => hn ((sameOut_iff J s q _ _).2 h)
  · rintro ⟨x, -, y, -, hag, hne⟩
    exact ⟨cur x, cur y, fun n a hna => Iff.of_eq (hag (n, a) hna),
      fun h => hne ((sameOut_iff J s q x y).1 h)⟩

theorem essential_iff_support (p : String × List ℕ) :
    (J.Essential s q p ↔ Flip Set.univ (outF J s q) p) ∧
    (J.Essential s q p ↔ PRelevant Set.univ (outF J s q) p) := by
  have hf := essential_iff_flip J s q p
  have hg := graft_relevant_iff_flip graftClosed_univ _ (determines_read J s q) p
  exact ⟨hf, hf.trans hg.symm⟩

/-- `Form.Joint.JInput.sameOut_of_agree_essential`, from `graft_least`. -/
example {σ σ' : String → List ℕ → Prop}
    (h : ∀ p, J.Essential s q p → (σ p.1 p.2 ↔ σ' p.1 p.2)) : J.SameOut s q σ σ' := by
  have hd := (graft_least graftClosed_univ _ (determines_read J s q)).1
  refine (sameOut_iff J s q (fun r => σ r.1 r.2) (fun r => σ' r.1 r.2)).2
    (hd _ trivial _ trivial fun p hp => ?_)
  exact propext (h p ((essential_iff_flip J s q p).2 hp))

/-- `Form.Joint.JInput.essential_mem`, from `flip_mem_of_determines`. -/
example {p : String × List ℕ} (h : J.Essential s q p) : p ∈ J.readInsts s.ref q := by
  have := flip_mem_of_determines (determines_read J s q) ((essential_iff_flip J s q p).1 h)
  simpa using this

theorem needed_iff_relevant (p : String × List ℕ) :
    J.Needed q p ↔ ∃ s, J.Potential s ∧ PRelevant Set.univ (outF J s q) p :=
  ⟨fun ⟨s, hs, he⟩ => ⟨s, hs, (essential_iff_support J s q p).2.1 he⟩,
   fun ⟨s, hs, hr⟩ => ⟨s, hs, (essential_iff_support J s q p).2.2 hr⟩⟩

theorem essential_least :
    Determines Set.univ (outF J s q) {p | J.Essential s q p} ∧
      ∀ E, Determines Set.univ (outF J s q) E → {p | J.Essential s q p} ⊆ E := by
  have e : {p | J.Essential s q p} = {p | Flip Set.univ (outF J s q) p} :=
    Set.ext fun p => essential_iff_flip J s q p
  rw [e]; exact graft_least graftClosed_univ _ (determines_read J s q)

end Cascade.Support.Relevance.JointPotentialBridge

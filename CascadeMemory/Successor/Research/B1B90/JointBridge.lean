import Research.B1B90.Relevance
import Form.JointPotential

/-!
# B1-B90 — Book I §14.3 instance essentiality is the full-product case of the pair-catalogue theory

Research Lean (not adopted).  The coordinates are slot instances `ι = String × List ℕ`, a reading is
`x : ι → Prop`, and the contribution of a reading at `s` to `q` is `outF J s q x` (`none` when the
constraints fail, else `some` of the answer); its kernel is the adopted `Form.Joint.JInput.SameOut`
(`sameOut_iff`).  The finite determining set is the adopted read list `readInsts`
(`Form.Joint.JInput.sameOut_of_read`).  Nothing here uses `Form.Joint.JInput.sameOut_of_agree_essential`
or `Form.Joint.JInput.essential_mem`; they are re-derived from the general theory.
(Imports `Research/B1B90/Relevance.lean`, module name `Relevance` under lean_check.)
-/

namespace B1B90.JointBridge
open B1B90.Relevance Form.Joint

/-- Curry a reading of instances into a slot valuation. -/
def cur (x : String × List ℕ → Prop) : String → List ℕ → Prop := fun n a => x (n, a)

open Classical in
/-- The contribution of a reading at `s` to `q`: `none` if not admitted, else the answer. -/
noncomputable def outF (J : JInput) (s : JSit) (q : JQ) (x : String × List ℕ → Prop) :
    Option Cascade.Ans :=
  if J.ConsUnder s (cur x) then some (J.jAnsS s q (cur x)) else none

variable (J : JInput) (s : JSit) (q : JQ)

/-- `SameOut` is the kernel of `outF`. -/
theorem sameOut_iff (x y : String × List ℕ → Prop) :
    J.SameOut s q (cur x) (cur y) ↔ outF J s q x = outF J s q y := by
  unfold JInput.SameOut outF
  by_cases h1 : J.ConsUnder s (cur x) <;> by_cases h2 : J.ConsUnder s (cur y) <;> simp [h1, h2]

/-- The read instances determine the contribution (from the adopted locality lemma). -/
theorem determines_read :
    Determines Set.univ (outF J s q) ↑(J.readInsts s.ref q).toFinset := by
  intro x _ y _ h
  refine (sameOut_iff J s q x y).1 (J.sameOut_of_read fun p hp => ?_)
  exact Iff.of_eq (h p (by simpa using hp))

/-- **§14.3 essential = single flip on the full product of readings.** -/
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

/-- **(b) §14.3 instance essentiality is the full-product case**: it is §9.4 essentiality and §9.4
relevance of the pair catalogue of the contribution over all readings. -/
theorem essential_iff_support (p : String × List ℕ) :
    (J.Essential s q p ↔ PEssential Set.univ (outF J s q) p) ∧
    (J.Essential s q p ↔ PRelevant Set.univ (outF J s q) p) := by
  have hf := essential_iff_flip J s q p
  have hg := graft_essential_iff_relevant graftClosed_univ _ (determines_read J s q) p
  exact ⟨hf.trans (pEssential_iff_flip p).symm, hf.trans hg.2.symm⟩

/-- Re-derivation of the adopted `sameOut_of_agree_essential` from the general theory
(`graft_least`). -/
theorem sameOut_of_agree_essential' {σ σ' : String → List ℕ → Prop}
    (h : ∀ p, J.Essential s q p → (σ p.1 p.2 ↔ σ' p.1 p.2)) : J.SameOut s q σ σ' := by
  have hd := (graft_least graftClosed_univ _ (determines_read J s q)).1
  refine (sameOut_iff J s q (fun r => σ r.1 r.2) (fun r => σ' r.1 r.2)).2
    (hd _ trivial _ trivial fun p hp => ?_)
  exact propext (h p ((essential_iff_flip J s q p).2 hp))

/-- Re-derivation of the adopted `essential_mem`: an essential instance is read. -/
theorem essential_mem' {p : String × List ℕ} (h : J.Essential s q p) : p ∈ J.readInsts s.ref q := by
  have := flip_mem_of_determines (determines_read J s q) ((essential_iff_flip J s q p).1 h)
  simpa using this

/-- §14.5 **needed** = §9.4-relevant in the pair catalogue at some member of the stratum. -/
theorem needed_iff_relevant (p : String × List ℕ) :
    J.Needed q p ↔ ∃ s, J.Potential s ∧ PRelevant Set.univ (outF J s q) p :=
  ⟨fun ⟨s, hs, he⟩ => ⟨s, hs, (essential_iff_support J s q p).2.1 he⟩,
   fun ⟨s, hs, hr⟩ => ⟨s, hs, (essential_iff_support J s q p).2.2 hr⟩⟩

/-- Record *single-flip-relevant-…*, application part (was argued): at each situation the essential
instances are the least set determining the contribution. -/
theorem essential_least :
    Determines Set.univ (outF J s q) {p | J.Essential s q p} ∧
      ∀ E, Determines Set.univ (outF J s q) E → {p | J.Essential s q p} ⊆ E := by
  have e : {p | J.Essential s q p} = {p | Flip Set.univ (outF J s q) p} :=
    Set.ext fun p => essential_iff_flip J s q p
  rw [e]; exact graft_least graftClosed_univ _ (determines_read J s q)

end B1B90.JointBridge

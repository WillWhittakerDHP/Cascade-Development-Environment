import Cascade.Standin

/-!
# Cascade.Standin.Handoff — from a route stand-in to the public request-level link relation

The request-level meaning of a supplied link is `Prep.LinkSem` (reference, descent at the two
ends, gated walks of `1 … ℓ` admitted supplied edges).  When the *supplied edges themselves* are
uncertain (a stand-in over the blobs of the input's organization), the possible answers of the
public relation over the whole completion family reduce to **two fixed supplies**: the upper
edge list for `yes`, the known edge list for `no` (`standin_linkSem_possYes`, `standin_linkSem_possNo`).

**This module is the semantic reduction.**  The public procedures do not accept the two fixed
lists *on the user's physical organization*: admission refuses a supplied edge that is not an
edge of the organization (`edgeNotInOrg`) and an empty link supply (`vacuousLink`), both reported
by `Supply.problems`.  The executable relationship is `Cascade.Standin.HandoffExec`: each fixed list is run
on the **hypothetical organization of its own completion** (organization edges exactly that list;
admitted, `compl_admitted`), an empty list or `ℓ = 0` is decided as a semantic *no* without
submission, and the combined public answers are proved equal to `ask`'s outcome class
(`handoffAsk_exact`) for the gate-free class.  For gated stand-ins only the semantic reduction is
proved.  `LinkSem` also reads the fixed organization of `I`: slots that are absent in a completion
still exist as blobs there, so the handoff is meaningful only for questions whose endpoints are
present (absent slots carry no edges in any completion, so they cannot carry a walk of positive
length).  Structure and world are independent here: a correlation between an unknown edge and a
gate is outside this handoff (it needs a union of stand-ins, `Cascade.Standin.askUngated`, or a joint
family).
-/

namespace Cascade.Standin.Handoff
open Cascade Prep Reduce Combined Cascade.Standin

theorem linkSem_mono {I : Input} {W : World} {ℓ : Nat} {dm : Descent} {x y : Nat}
    {es es' : List GEdge} (h : ∀ e ∈ es, e ∈ es') :
    LinkSem es ℓ dm I W x y → LinkSem es' ℓ dm I W x y := by
  rintro ⟨b, c, hb, hc, a, z, ha, hz, hca, hcz, k, h1, h2, w⟩
  refine ⟨b, c, hb, hc, a, z, ha, hz, hca, hcz, k, h1, h2, gwalk_mono (fun e he => ?_) w⟩
  simp only [Descent.edgesOf, List.mem_filter] at he ⊢
  exact ⟨h e he.1, he.2⟩

/-- **Handoff (possible yes).** -/
theorem standin_linkSem_possYes (I : Input) (p : Standin I.org.n) (hok : p.loOK = true)
    (ℓ : Nat) (dm : Descent) (x y : Nat) :
    (∃ c ∈ p.Γ, ∃ W, Admissible I W ∧ LinkSem c.2 ℓ dm I W x y) ↔
      ∃ W, Admissible I W ∧ LinkSem p.hiN ℓ dm I W x y := by
  constructor
  · rintro ⟨c, hc, W, hW, hq⟩
    obtain ⟨_, _, hhi⟩ := (edges_family p c.2).mp ⟨c.1, hc⟩
    exact ⟨W, hW, linkSem_mono hhi hq⟩
  · rintro ⟨W, hW, hq⟩
    obtain ⟨P, hP⟩ := (edges_family p p.hiN).mpr ⟨hok, known_sub_hiN p hok, fun e he => he⟩
    exact ⟨_, hP, W, hW, hq⟩

/-- **Handoff (possible no).** -/
theorem standin_linkSem_possNo (I : Input) (p : Standin I.org.n) (hok : p.loOK = true)
    (ℓ : Nat) (dm : Descent) (x y : Nat) :
    (∃ c ∈ p.Γ, ∃ W, Admissible I W ∧ ¬ LinkSem c.2 ℓ dm I W x y) ↔
      ∃ W, Admissible I W ∧ ¬ LinkSem p.known ℓ dm I W x y := by
  constructor
  · rintro ⟨c, hc, W, hW, hq⟩
    obtain ⟨_, hkn, _⟩ := (edges_family p c.2).mp ⟨c.1, hc⟩
    exact ⟨W, hW, fun h => hq (linkSem_mono hkn h)⟩
  · rintro ⟨W, hW, hq⟩
    obtain ⟨P, hP⟩ := (edges_family p p.known).mpr ⟨hok, fun e he => he, known_sub_hiN p hok⟩
    exact ⟨_, hP, W, hW, hq⟩

/-- An inconsistent stand-in hands nothing on: its family is empty (`noAdmissible`), and that
is reported before any fixed supply is formed. -/
theorem standin_inconsistent (I : Input) (p : Standin I.org.n) (h : p.loOK = false) :
    p.Γ = ∅ := (family_empty_iff p).mpr h

end Cascade.Standin.Handoff

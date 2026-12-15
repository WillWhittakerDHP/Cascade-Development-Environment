import ce22.Ce22Construction
import Form.JointPotentialDemo

/-!
# CE-22 — the two parameters are independent: a 2 × 2 grid

Varying the stratum alone does not separate the listed standard from Book I's, and neither does
varying the required instances alone.

* `idle_read_refused`: an idle conjunct `T ∨ ¬ T` (read, never essential) with `T` supplied
  against its contract.  Book I answers *determined yes*; the construction at
  (`Potential`, instances read) — the listed requirement moved to the potential stratum — finds the
  supplied meaning not relative.  The required-instance axis separates.
* `packaged_potential_relative`: the release's packaged list `cJoined`.  The listed standard
  (`Base`, read) finds the supplied meaning unfaithful (`Form.JointSlotsDemo.packaging_listed`);
  at (`Potential`, read) it is relative.  The stratum axis separates.
-/

namespace CE22
open Cascade Cascade.Answer.Readings Form Form.Joint Form.Joint.JInput
open Form.JointSlotsDemo Form.JointPotentialDemo

/-! The input is the release's own `Form.JointPotentialDemo.cIdle` (demo §3), whose computed
outcomes are `Form.JointPotentialDemo.idle_routes`.  What is new here is the intermediate cell. -/

/-- **The required-instance axis separates**: Book I answers, while the listed requirement (every
instance read) on the potential stratum refuses the supplied meaning. -/
theorem idle_read_refused :
    (JpackT cIdle).slotAdequacy qAttr = .adequate (.determined .yes) ∧
    (JpackT cIdle).SuppliedRelative qAttr ∧
    ¬ (spaceOn (JpackT cIdle) (JpackT cIdle).Potential (readR (JpackT cIdle) qAttr) qAttr).Relative
        (JpackT cIdle).slotSem := by
  refine ⟨idle_routes.2.1, ((JpackT cIdle).slotAdequacy_sound idle_routes.2.1).1, fun hrel => ?_⟩
  obtain ⟨hs, -, hadq, -⟩ := (JpackT cIdle).slotAdequacy_sound idle_routes.2.1
  have hv := hadq _ hs
  rw [Space.verdict_determined_iff] at hv
  have hy : Ans.yes ∈ ((JpackT cIdle).crSpace qAttr).field (JpackT cIdle).slotSem := by
    rw [hv]; rfl
  obtain ⟨s, hp, -, -⟩ := ((JpackT cIdle).crSpace qAttr).field_mem_iff.mp hy
  have hb := (JpackT cIdle).potential_base hp
  have hd := hb.dom 0
  simp only [candOf, JpackT, Jpack, List.getD, show 0 < 1 from Nat.one_pos, ite_true] at hd
  have hr : s.ref 0 = some 0 := by simpa using hd
  have hread : ("T", [0]) ∈ (JpackT cIdle).readInsts s.ref qAttr := by
    simp [readInsts, JpackT, Jpack, cIdle, qAttr, A, S, T, instsF, JF.slotOccs, hr]
  have hk : (JpackT cIdle).contractLf "T" [0] = some (.tt, .tt) := by decide
  have hT := (hrel s hp ("T", [0]) hread .tt .tt hk).1 trivial
  obtain ⟨φ, hφ, hh⟩ := hT
  have : (JpackT cIdle).slotLf "T" [0] = some .ff := by decide
  rw [this] at hφ
  cases hφ
  exact hh

/-- **The stratum axis separates**: on the packaged list, the listed standard refuses the supplied
meaning (release: `packaging_listed`), while the same instance requirement on the potential stratum
accepts it. -/
theorem packaged_potential_relative :
    ¬ (Jpack cJoined).ListedSuppliedRelative qAttr ∧
    (spaceOn (Jpack cJoined) (Jpack cJoined).Potential (readR (Jpack cJoined) qAttr) qAttr).Relative
        (Jpack cJoined).slotSem := by
  refine ⟨packaging_listed.2.2.1, fun s hs => ?_⟩
  have hl := packaging_listed.2.2.2
  obtain ⟨σ, hσ⟩ := hs
  have hA : (Jpack cJoined).jholdsS s σ A :=
    (hσ.cons (.and A S) (by simp [Jpack, cJoined, A, S])).1
  have hbS : (Jpack cSplit).Base s := by
    refine ⟨hσ.dom, hσ.exist, hσ.comp, hσ.rep, fun c hc => ?_, hσ.typ⟩
    simp [freeCons, Jpack, cSplit] at hc
    obtain ⟨rfl | rfl, h0⟩ := hc
    · simpa [jholdsS, A] using hA
    · simp [JF.slots] at h0
  have hri : (Jpack cJoined).readInsts s.ref qAttr = (Jpack cSplit).readInsts s.ref qAttr := by
    simp [readInsts, Jpack, cJoined, cSplit, qAttr, instsF, JF.slotOccs]
  intro p hp lo hi hk
  exact hl s hbS p (by simpa [readR, hri] using hp) lo hi hk

end CE22

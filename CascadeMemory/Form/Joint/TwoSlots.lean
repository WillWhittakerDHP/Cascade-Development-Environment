import Form.JointPotentialDemo

/-!
# Essential and idle slots, and the stratum taken alone

In the two-slot input `S ∨ T` the instance of `T` is essential at every potentially admitted situation, whatever `T` is
supplied as (`second_slot_essential`). When the constraint is written so that neither slot has an effect, every
well-formed supply of `T` gives the same adequate answer (`idle_slots_adequate`).

Putting the potential-admission stratum in place of the listed one does not turn the listed standard into the
completion-relative one: the listed standard also asks for the contract of a slot that is read to no effect. On another
input the change of stratum alone does remove the refusal (`stratum_alone_insufficient`).
-/

set_option autoImplicit false

namespace Cascade.Form.Joint
open _root_.Form _root_.Form.Joint _root_.Form.Joint.JInput Form.JointSlotsDemo Form.JointPotentialDemo
  Cascade.Answer.Readings

theorem second_slot_essential (m : SF Arg) {s : JSit} (hs : (J2 m).Potential s) :
    (J2 m).Essential s qAttr ("T", [0]) := by
  obtain ⟨σ, h⟩ := hs
  have hd := h.dom 0
  simp only [candOf, J2] at hd
  have hd : s.ref 0 = some 0 := by simpa using hd
  refine ⟨fun _ _ => False, fun n a => (n, a) = ("T", [0]), fun n a hn => by simp [hn], fun hc => ?_⟩
  simpa [ConsUnder, J2, S, T, jholdsS, hd] using hc.1

theorem idle_slots_adequate (m : SF Arg) (hm : (J2 m [.or S (.or T (.not T))]).wf = true) :
    (J2 m [.or S (.or T (.not T))]).slotAdequacy qAttr = .adequate (.underdetermined ⟨true, true, false⟩) := by
  let J := J2 .ff [.or S (.or T (.not T))]
  have none : ∀ p, ¬ J.Needed qAttr p := fun p hp => by
    have := (J.mem_neededInsts (by decide) qAttr p).2 hp
    rw [show J.neededInsts qAttr = [] by decide] at this
    cases this
  have h := J.slotAdequacy_supply_congr qAttr [⟨"S", mAttr⟩, ⟨"T", m⟩] J.contracts
    (hm.trans (show J.wf = true by decide).symm) (fun p hp => absurd hp (none p)) (fun p hp => absurd hp (none p))
    (fun p hp => absurd hp (none p))
  exact (h.adequate _).2 two_slots.2.2.2.1

/-- The listed reading space judged on the potential-admission stratum. -/
noncomputable def listedOnPotential (J : JInput) (q : JQ) : Space JSit (String → List ℕ → Prop) Ans :=
  { J.listedSpace q with base := J.Potential }

theorem stratum_alone_insufficient :
    ((JpackT cIdle).slotAdequacy qAttr = .adequate (.determined .yes) ∧
      ¬ (listedOnPotential (JpackT cIdle) qAttr).Relative (JpackT cIdle).slotSem) ∧
    (¬ (Jpack cJoined).ListedSuppliedRelative qAttr ∧
      (listedOnPotential (Jpack cJoined) qAttr).Relative (Jpack cJoined).slotSem) := by
  have ad := idle_routes.2.1
  refine ⟨⟨ad, fun h => ?_⟩, packaging_listed.2.2.1, fun s hs => ?_⟩
  · have hf : Ans.yes ∈ ((JpackT cIdle).crSpace qAttr).field (JpackT cIdle).slotSem := by
      rw [adequate_determined _ ad _ (slotAdequacy_sound _ ad).1]; rfl
    obtain ⟨s, ⟨hs, -⟩, -⟩ := hf
    have hd := hs.choose_spec.dom 0
    simp only [candOf, JpackT, Jpack] at hd
    have hd : s.ref 0 = some 0 := by simpa using hd
    have := (h s hs ("T", [0])
      (by simp [readInsts, JpackT, Jpack, cIdle, T, instsF, JF.slotOccs, hd]) .tt .tt rfl).1 trivial
    simp [slotSem, slotLf, JpackT, meaningOf, SF.inst, Lf.holds] at this
  · have adm := (pack_stratum_eq_family s).1 hs
    have hd := adm.dom 0
    simp only [candOf, Jpack] at hd
    have hd : s.ref 0 = some 0 := by simpa using hd
    have hc := adm.cons _ (List.mem_singleton_self _)
    simp only [jholds, jholdsS, hd] at hc
    intro p hp lo hi hk
    obtain rfl : p = ("S", [0]) := by
      simpa [readInsts, Jpack, cJoined, instsF, JF.slotOccs, qAttr, hd, eq_comm] using hp
    obtain ⟨rfl, rfl⟩ : lo = .tt ∧ hi = .tt := by
      simpa [contractLf, contractOf, Jpack, SF.inst, eq_comm] using hk
    exact ⟨fun _ => by simpa [hd] using hc.2, fun _ => trivial⟩

end Cascade.Form.Joint

import CascadeMemory.Withdrawal.Partners.BoundaryEdits
import Form.JointLimits

/-!
# Which references a completion admits

In the leaking-pipe input `Form.JointDemo.Jd` the strict report says that the leaking pipe, pipe A (`1`) or pipe B
(`2`), connects to the drain (`4`). If a situation is admissible when the report is only recorded, then with either pipe
as the leaking one it is admissible under the strict report exactly when that pipe connects to the drain
(`admissible_at_iff`). All four combinations of the two connections occur (`admitted_references`), so whether B drains
does not settle whether A is admitted, and an interface on the reference that is adequate for all completions keeps A
and B apart, whatever the question (`adequate_iff_injective`).

For the reach question less is needed. The realized values of the reference, of whether B drains and of whether B
reaches the furnace are those allowed by one condition on the first two and one on the last two (`realized_iff`): given
whether B drains, the other two vary independently. Dropping that value admits the pair of B leaking and B reaching the
furnace, which `Form.JointDemo.not_jointly` excludes. With the report only recorded, the
question is underdetermined (`reach_recorded`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Cascade.Form.Joint.AdmittedReferences

open _root_.Form _root_.Form.Joint _root_.Form.Joint.JInput _root_.Form.JointDemo Cascade.Withdrawal.Partners

/-- The pipes that may be leaking: A is referent `1`, B is referent `2`. -/
def pipe (b : Bool) : ℕ := if b then 2 else 1

/-- The situation `s` with the leaking pipe referring to `pipe b`. -/
def at_ (b : Bool) (s : JSit) : JSit := { s with ref := Function.update s.ref 0 (some (pipe b)) }

/-- Referent `x` connects to the drain. -/
def Drains (s : JSit) (x : ℕ) : Prop := Pl2.Ans s.G [x] [4] 1

theorem reach_recorded : (Jd .record).jVerdict qReach = .underdetermined ⟨true, true, false⟩ :=
  ((Jd .record).jointAsk_eq (by decide)).symm

theorem refs {p : Policy} {s : JSit} (hs : (Jd p).JAdm s) :
    s.ref 1 = some 4 ∧ s.ref 2 = some 3 ∧ s.ref 3 = some 2 :=
  ⟨by simpa [candOf, Jd] using hs.dom 1, by simpa [candOf, Jd] using hs.dom 2,
    by simpa [candOf, Jd] using hs.dom 3⟩

theorem admissible_at_iff {s : JSit} (hs : (Jd .record).JAdm s) (b : Bool) :
    (Jd .strict).JAdm (at_ b s) ↔ Drains s (pipe b) := by
  obtain ⟨h1, h2, h3⟩ := refs hs
  have rep : (Jd .strict).reportOK (at_ b s) ⟨0, .link 0 1 true⟩ ↔ Drains s (pipe b) := by
    show claimDen _ _ ∧ claimBody _ _ _ ↔ _
    simp [claimDen, claimBody, Claim.descs, at_, h1, Drains, Jd]
  refine ⟨fun h => rep.1 (h.rep _ (by simp [Jd])), fun h => ⟨fun d => ?_, fun d x hx => ?_, hs.comp, ?_, ?_, ?_⟩⟩
  · by_cases hd : d = 0
    · subst hd; cases b <;> simp [at_, candOf, Jd, pipe]
    · simpa [at_, hd, candOf, Jd] using hs.dom d
  · by_cases hd : d = 0
    · subst hd
      obtain rfl : pipe b = x := by simpa [at_] using hx
      cases b
      · exact hs.comp.pres 1 (by decide) (by decide)
      · exact hs.exist 3 2 h3
    · exact hs.exist d x (by simpa [at_, hd] using hx)
  · intro r hr
    obtain rfl : r = ⟨0, .link 0 1 true⟩ := by simpa [Jd] using hr
    exact rep.2 h
  · intro c hc
    have := hs.cons c hc
    obtain rfl : c = .not (.and (.route [3] [1] 1) (.route [3] [2] 2)) := by simpa [Jd] using hc
    simpa [jholds, jholdsS, at_, Jd, List.filterMap_cons] using this
  · exact hs.typ

theorem admitted_references (a b : Bool) : ∃ s, (Jd .record).JAdm s ∧
    ((Jd .strict).JAdm (at_ false s) ↔ a = true) ∧ ((Jd .strict).JAdm (at_ true s) ↔ b = true) := by
  let lit (c : Bool) (φ : JF) : JF := if c then φ else .not φ
  obtain ⟨s, hs, h⟩ := (Jd .record).exists_true_sound
    (φ := .and (.refIs 0 1) (.and (lit a (.route [0] [1] 1)) (lit b (.route [3] [1] 1))))
    (by revert a b; decide)
  obtain ⟨h1, h2, h3⟩ := refs hs
  refine ⟨s, hs, ?_⟩
  rw [admissible_at_iff hs, admissible_at_iff hs]
  have h0 : s.ref 0 = some 1 := h.1
  cases a <;> cases b <;> simpa [lit, jholds, jholdsS, Drains, pipe, Jd, h0, h1, h3] using h

theorem adequate_iff_injective {A T : Type} [Nonempty A] (q : Bool → JSit → A) (τ : Bool → T) :
    Adequate (fun b s => (Jd .strict).JAdm (at_ b s)) q τ ↔ Function.Injective τ := by
  obtain ⟨s, -, ha, hb⟩ := admitted_references true false
  refine ⟨fun h x y e => ?_, fun h => adequate_of_kerCond fun x y e => ?_⟩
  · have := (kerCond_of_adequate h x y e).1 s
    cases x <;> cases y <;> simp_all
  · obtain rfl := h e
    exact ⟨fun _ => .rfl, fun _ _ => rfl⟩

theorem realized_iff (r d h : Bool) :
    (∃ s, (Jd .strict).JAdm s ∧ s.ref 0 = some (pipe r) ∧ (Drains s 2 ↔ d = true) ∧
      (Pl2.Ans s.G [2] [3] 2 ↔ h = true)) ↔ (r = true → d = true) ∧ ¬ (d = true ∧ h = true) := by
  let lit (c : Bool) (φ : JF) : JF := if c then φ else .not φ
  let φ : JF := .and (.refIs 0 (pipe r)) (.and (lit d (.route [3] [1] 1)) (lit h (.route [3] [2] 2)))
  have key : ∀ s, (Jd .strict).JAdm s → ((Jd .strict).jholds s φ ↔ s.ref 0 = some (pipe r) ∧
      (Drains s 2 ↔ d = true) ∧ (Pl2.Ans s.G [2] [3] 2 ↔ h = true)) := fun s hs => by
    obtain ⟨h1, h2, h3⟩ := refs hs
    cases d <;> cases h <;> simp [φ, lit, jholds, jholdsS, Drains, Jd, h1, h2, h3]
  rw [← exists_congr fun s => and_congr_right (key s)]
  clear key
  by_cases c : (r = true → d = true) ∧ ¬ (d = true ∧ h = true)
  · exact iff_of_true ((Jd .strict).exists_true_sound (by revert r d h; decide)) c
  · exact iff_of_false ((Jd .strict).exists_false_sound (by revert r d h; decide)) c

end Cascade.Form.Joint.AdmittedReferences

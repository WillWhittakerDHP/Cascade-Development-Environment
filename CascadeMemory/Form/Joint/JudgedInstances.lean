import Form.JointPotential

/-!
# Which members and which instances the contracts are judged on

`spaceOn J q B R` asks a reading to lie within the contracts at the members `B` and, at each member `s`, at the slot
instances `R s`.  Completion-relative adequacy is adequacy in this space for every `B` from the potential-admission
stratum to the members meeting the other conditions, and every `R` that contains the essential instances at potentially
admitted members, provided some reading respects the contracts judged there (`crAdequate_iff_spaceOn`).  Without such a
reading every verdict is vacuously adequate in `spaceOn`.
-/

set_option autoImplicit false

namespace Cascade.Form.Joint
open _root_.Form.Joint _root_.Form.Joint.JInput Cascade.Answer.Readings

variable (J : JInput) (q : JQ) {B : JSit → Prop} {R : JSit → Set (String × List ℕ)}

/-- The reading space of a joint question with the contracts judged at the members `B` and the instances `R`. -/
noncomputable def spaceOn (B : JSit → Prop) (R : JSit → Set (String × List ℕ)) :
    Space JSit (String → List ℕ → Prop) Ans where
  base := B
  within s σ := ∀ p ∈ R s, ∀ lo hi, J.contractLf p.1 p.2 = some (lo, hi) →
    (lo.holds J.pres s.G s.v → σ p.1 p.2) ∧ (σ p.1 p.2 → hi.holds J.pres s.G s.v)
  cons := J.ConsUnder
  ans s σ := J.jAnsS s q σ

theorem crSpace_eq_spaceOn : J.crSpace q = spaceOn J q J.Potential fun s => {p | J.Essential s q p} := rfl

theorem listedSpace_agreeOn :
    (J.listedSpace q).AgreeOn (spaceOn J q J.Base fun s => {p | p ∈ J.readInsts s.ref q}) :=
  ⟨fun _ => .rfl, fun _ _ _ => .rfl, fun _ hs σ => (J.consUnder_iff_slotCons hs σ).symm, fun _ _ _ => rfl⟩

theorem crAdequate_iff_spaceOn (hB : ∀ s, J.Potential s → B s) (hF : ∀ s, B s → J.Frame s)
    (hR : ∀ s, J.Potential s → ∀ p, J.Essential s q p → p ∈ R s) {M₀ : JSit → String → List ℕ → Prop}
    (h₀ : (spaceOn J q B R).Relative M₀) (v : Verdict) :
    J.CRAdequate q v ↔ ∀ M, (spaceOn J q B R).Relative M → (spaceOn J q B R).verdict M = v := by
  classical
  have field M : (spaceOn J q B R).field M = (J.crSpace q).field M := (J.stratum_insensitive q hB hF M).2
  constructor
  · intro h M hM
    rw [← h M fun s hs p hp => hM s (hB s hs) p (hR s hs p hp)]
    unfold Space.verdict; rw [field]
  · intro h M hM
    let N : JSit → String → List ℕ → Prop := fun s n a =>
      if J.Potential s ∧ J.Essential s q (n, a) then M s n a else M₀ s n a
    have hN : (spaceOn J q B R).Relative N := fun s hs p hp lo hi hk => by
      by_cases he : J.Potential s ∧ J.Essential s q p
      · simpa [N, he] using hM s he.1 p he.2 lo hi hk
      · simpa [N, he] using h₀ s hs p hp lo hi hk
    rw [← h N hN]
    refine Space.verdict_congr (S := J.crSpace q) (M' := N) (J.field_congr_essential fun s hs p hp => ?_) |>.trans ?_
    · simp [N, hs, hp]
    · unfold Space.verdict; rw [field]

end Cascade.Form.Joint

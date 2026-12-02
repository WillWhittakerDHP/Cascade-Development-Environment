import ASIMath.MemberAssembly
import ASIInterp.FormedThermal
import ASIInterp.BearingContext

/-!
# ASIInterp.AssemblyConsumers — member histories of the two interpretations, assembled

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-05 interpreted consumer of
`ASIMath.MemberAssembly`.  Verification and review scope: the MathDev-05 account.  Premises are those of `ThermalR` and
`BearingR`; no actual-house warrant is claimed.

For each of the two interpretations: (i) the inherited run `segment ; admission ; segment` **is** the
chaining of member data on the explicit shape `[seg 0 2, evt 2, seg 2 3]` through the shared cut presents
(`*_run_members`; the first piece carries member histories for members `0,1` only — member `2` is absent
and has no condition — the last piece carries histories for all three); (ii) a segment is *determined* by
its bearer and its exogenous-reference trace (`*_seg_determined`, from unique completion); (iii) for the
thermal whole, formed presents at every instant do **not** give a segment
(`pointwise_not_segment`): a regular history is needed (completion is unique here; no choice is involved).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.ThermalR
open ASIMath ASIMath.Move
noncomputable section

/-- **The inherited thermal run, as member data chained on the shape `[seg 0 2, evt 2, seg 2 3]`, with the member
histories exposed.**  The first piece carries member histories for members `0,1` only (organization `false`:
member `2` is absent and has no condition); the last piece carries all three.  Along each segment piece every
member's law holds at the shared channel and the joint balance holds at every instant
(`orgDyn_seg_iff_assembly`); at the event member `2` is not a member before and is a member after, with an
installed datum meeting the admission premise.  The member histories are *some* histories that assemble to a run
over this shape between the same end presents; the theorem does not state that they agree with the segments
`seg1`, `seg2` (by `seg_ref_ext`, unique completion gives agreement when reference traces agree). -/
theorem thermal_run_members :
    ∃ (h₁ : SegHist ℝ spec.whole false) (h₂ : SegHist ℝ spec.whole true),
      AsmRun (spec.attachAllowed ini) (RBoundLaw (fun p : OPres spec.whole => p.σ) (2 : ℝ))
        (fun a p _ => rbound_unit _ _ a p)
        [MPiece.seg 0 2 false h₁, MPiece.evt 2 (seg1 2) (seg2 2), MPiece.seg 2 3 true h₂]
        (seg1 0) (seg2 3) ∧
      (∀ t, 0 ≤ t → t ≤ 2 → ∀ b (hb : spec.whole.mem false b),
        spec.whole.law b (h₁.m b hb t).1 (h₁.ch t).x (h₁.ch t).σ (h₁.m b hb t).2) ∧
      (∀ t, 0 ≤ t → t ≤ 2 → JointBal spec.whole false (h₁.ch t).x (fun b hb => h₁.m b hb t)) ∧
      (∀ t, 2 ≤ t → t ≤ 3 → ∀ b (hb : spec.whole.mem true b),
        spec.whole.law b (h₂.m b hb t).1 (h₂.ch t).x (h₂.ch t).σ (h₂.m b hb t).2) ∧
      (∀ t, 2 ≤ t → t ≤ 3 → JointBal spec.whole true (h₂.ch t).x (fun b hb => h₂.m b hb t)) ∧
      ¬ spec.whole.mem false 2 ∧
      ∃ h : spec.whole.mem true 2, ini ((seg2 2).a 2 h) := by
  obtain ⟨h₁, h₂, -, -, a₁, a₂, hasm⟩ := asm_seg_evt_seg (al := spec.attachAllowed ini)
    (Lreg := RBoundLaw (fun p : OPres spec.whole => p.σ) (2 : ℝ))
    (hunit := fun a p _ => rbound_unit _ _ a p) (p := seg1) (q := seg2) (a := 0) (b := 2) (c := 3)
    (by norm_num) (by norm_num) (seg1_adm (le_refl 0) (le_refl 2))
    (seg2_adm (by norm_num) (by norm_num)) event_12
  have m₁ := (orgDyn_seg_iff_assembly h₁).1 a₁
  have m₂ := (orgDyn_seg_iff_assembly h₂).1 a₂
  obtain ⟨hn, _, hini⟩ := event_admits
  exact ⟨h₁, h₂, hasm, fun t h1 h2 => m₁.1 t h1 h2, fun t h1 h2 => m₁.2.1 t h1 h2,
    fun t h1 h2 => m₂.1 t h1 h2, fun t h1 h2 => m₂.2.1 t h1 h2, hn, hini⟩

/-- **A thermal segment is determined by its bearer and its hot-end trace** (unique completion). -/
theorem thermal_seg_determined {p : ℝ → OPres spec.whole} (hp : thDyn.L.Adm 0 2 p)
    (hb : (p 0).bearer = (seg1 0).bearer) (hx : ∀ t, 0 ≤ t → t ≤ 2 → (p t).x = 4 + t ^ 2) :
    Agree 0 2 p seg1 :=
  seg_ref_ext thermal_completionUnique hp (seg1_adm (le_refl 0) (le_refl 2)) hb
    (fun t h1 h2 => by rw [hx t h1 h2]; rfl)

/-- The hot-end trace that jumps from `0` to `100` at `t = 1`. -/
def ξjump (t : ℝ) : ℝ := if t < 1 then 0 else 100

/-- **Formed presents at every instant do not give a segment.**  Along `[0,2]`, for every
instant there is a formed present with the bearer of family 1 and the hot end `ξjump t`; but no admissible
segment has that hot-end trace: the interface temperature is unique at each instant (`0` before `1`, `50` at
`1`), and the rate bound `2` forbids the jump. -/
theorem pointwise_not_segment :
    (∀ t : ℝ, 0 ≤ t → t ≤ 2 → ∃ q : OPres spec.whole,
        q.Valid ∧ q.bearer = (seg1 0).bearer ∧ q.x = ξjump t) ∧
    ¬ ∃ p : ℝ → OPres spec.whole, thDyn.L.Adm 0 2 p ∧ (p 0).bearer = (seg1 0).bearer ∧
        ∀ t, 0 ≤ t → t ≤ 2 → (p t).x = ξjump t := by
  refine ⟨?_, ?_⟩
  · intro t _ _
    by_cases h : t < 1
    · exact ⟨x0, x0_valid, rfl, by simp [ξjump, h, x0, Opt3Spec.pres]⟩
    · exact ⟨xHot, xHot_valid, rfl, by simp [ξjump, h, xHot, Opt3Spec.pres]⟩
  · rintro ⟨p, hp, hb, hx⟩
    have hb' : ∀ t, 0 ≤ t → t ≤ 2 → (p t).bearer = (seg1 0).bearer := fun t h1 h2 =>
      (hp.2.1 t h1 h2).trans hb
    have e1 : p 1 = xHot := thermal_completionUnique _ _ (hp.1 1 (by norm_num) (by norm_num))
      xHot_valid ((hb' 1 (by norm_num) (by norm_num)).trans rfl)
      (by rw [hx 1 (by norm_num) (by norm_num)]; simp [ξjump, xHot, Opt3Spec.pres])
    have e0 : p (1 / 2) = x0 := thermal_completionUnique _ _ (hp.1 (1 / 2) (by norm_num) (by norm_num))
      x0_valid ((hb' (1 / 2) (by norm_num) (by norm_num)).trans rfl)
      (by rw [hx (1 / 2) (by norm_num) (by norm_num)]; simp [ξjump, x0, Opt3Spec.pres]; norm_num)
    have := (hp.2.2 (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)).1
    simp only [e1, e0, xHot, x0, Opt3Spec.pres] at this
    norm_num at this

end
end ASIInterp.ThermalR

namespace ASIInterp.BearingR
open ASIMath ASIMath.Move
noncomputable section

/-- **The inherited bearing run, as member data chained on the shape `[seg 0 2, evt 2, seg 2 3]`, with the member
histories exposed** (some histories assembling to the run; agreement with `seg1`/`seg2` is not stated) (as `ASIInterp.ThermalR.thermal_run_members`): members `0,1` only before the event, all
three after; every member's law at the shared channel and the joint balance along each segment piece; member `2`
enters at the event with a datum meeting the admission premise. -/
theorem bearing_run_members :
    ∃ (h₁ : SegHist ℝ spec.whole false) (h₂ : SegHist ℝ spec.whole true),
      AsmRun (spec.attachAllowed ini) (RBoundLaw (fun p : OPres spec.whole => p.σ) (1 : ℝ))
        (fun a p _ => rbound_unit _ _ a p)
        [MPiece.seg 0 2 false h₁, MPiece.evt 2 (seg1 2) (seg2 2), MPiece.seg 2 3 true h₂]
        (seg1 0) (seg2 3) ∧
      (∀ t, 0 ≤ t → t ≤ 2 → ∀ b (hb : spec.whole.mem false b),
        spec.whole.law b (h₁.m b hb t).1 (h₁.ch t).x (h₁.ch t).σ (h₁.m b hb t).2) ∧
      (∀ t, 0 ≤ t → t ≤ 2 → JointBal spec.whole false (h₁.ch t).x (fun b hb => h₁.m b hb t)) ∧
      (∀ t, 2 ≤ t → t ≤ 3 → ∀ b (hb : spec.whole.mem true b),
        spec.whole.law b (h₂.m b hb t).1 (h₂.ch t).x (h₂.ch t).σ (h₂.m b hb t).2) ∧
      (∀ t, 2 ≤ t → t ≤ 3 → JointBal spec.whole true (h₂.ch t).x (fun b hb => h₂.m b hb t)) ∧
      ¬ spec.whole.mem false 2 ∧
      ∃ h : spec.whole.mem true 2, ini ((seg2 2).a 2 h) := by
  obtain ⟨h₁, h₂, -, -, a₁, a₂, hasm⟩ := asm_seg_evt_seg (al := spec.attachAllowed ini)
    (Lreg := RBoundLaw (fun p : OPres spec.whole => p.σ) (1 : ℝ))
    (hunit := fun a p _ => rbound_unit _ _ a p) (p := seg1) (q := seg2) (a := 0) (b := 2) (c := 3)
    (by norm_num) (by norm_num) (seg1_adm (le_refl 0)) (seg2_adm (le_refl 2)) event_2
  have m₁ := (orgDyn_seg_iff_assembly h₁).1 a₁
  have m₂ := (orgDyn_seg_iff_assembly h₂).1 a₂
  obtain ⟨hn, _, hini⟩ := event_admits
  exact ⟨h₁, h₂, hasm, fun t h1 h2 => m₁.1 t h1 h2, fun t h1 h2 => m₁.2.1 t h1 h2,
    fun t h1 h2 => m₂.1 t h1 h2, fun t h1 h2 => m₂.2.1 t h1 h2, hn, hini⟩

/-- **A bearing segment is determined by its bearer and its load trace** (unique completion). -/
theorem bearing_seg_determined {p : ℝ → OPres spec.whole} (hp : bDyn.L.Adm 0 2 p)
    (hb : (p 0).bearer = (seg1 0).bearer) (hx : ∀ t, 0 ≤ t → t ≤ 2 → (p t).x = t) :
    Agree 0 2 p seg1 :=
  seg_ref_ext bearing_completionUnique hp (seg1_adm (le_refl 0)) hb
    (fun t h1 h2 => by rw [hx t h1 h2]; rfl)

end
end ASIInterp.BearingR

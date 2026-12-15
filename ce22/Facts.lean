import Combined.Public
import Combined.PublicClass

/-! # CE-22 — small facts about `Combined.Public` (T) versus `Ops`

1. `rdT_*` / `rd_*`: the fields of the T-preparation that do not depend on the cone are
   definitionally those of the `Ops` preparation (question `ems42gcz`); `isoBH = isoB`.
2. `UT_sub_Uof`: the T variable set is contained in the `Ops` variable set.
3. `runC_runT_agree`: when both certified runs answer, their verdicts agree.
-/

namespace CE22
open Cascade Prep Reduce Ops Costed Inquiry Cascade.FinHigraph Combined Combined.Public

section Fields
variable (I : Input) (sh : Shape) (CT : Nat)

theorem K_eq : (rdTOf I sh CT).K = (rdOf I sh CT).K := rfl
theorem hgt_eq : (rdTOf I sh CT).hgt = (rdOf I sh CT).hgt := rfl
theorem es0_eq : (rdTOf I sh CT).es0 = (rdOf I sh CT).es0 := rfl
theorem es1_eq : (rdTOf I sh CT).es1 = (rdOf I sh CT).es1 := rfl
theorem cbx_eq : (rdTOf I sh CT).cbx = (rdOf I sh CT).cbx := rfl
theorem cby_eq : (rdTOf I sh CT).cby = (rdOf I sh CT).cby := rfl
theorem regs_eq : (rdTOf I sh CT).regs = (rdOf I sh CT).regs := rfl
theorem Sx_eq : (rdTOf I sh CT).Sx = (rdOf I sh CT).Sx := rfl
theorem Ty_eq : (rdTOf I sh CT).Ty = (rdOf I sh CT).Ty := rfl
theorem ld_eq : (rdTOf I sh CT).ld = (rdOf I sh CT).ld := rfl
theorem SL_eq : (rdTOf I sh CT).SL = (rdOf I sh CT).SL := rfl
theorem ax_eq : (rdTOf I sh CT).ax = (rdOf I sh CT).ax := rfl
theorem ay_eq : (rdTOf I sh CT).ay = (rdOf I sh CT).ay := rfl
theorem chs_eq : (rdTOf I sh CT).chs = (rdOf I sh CT).chs := rfl
theorem feas_eq : (rdTOf I sh CT).feas = (rdOf I sh CT).feas := rfl
theorem consOK_eq : (rdTOf I sh CT).consOK = (rdOf I sh CT).consOK := rfl
theorem rankOK_eq : (rdTOf I sh CT).rankOK = (rdOf I sh CT).rankOK := rfl

/-- The cone-dependent field, by contrast, is the combined cone (on the clamped bound). -/
theorem es2_T : (rdTOf I sh CT).es2 = es2T I sh := rdT_es2 I sh CT
theorem es2_O : (rdOf I sh CT).es2 = es2 I sh := rd_es2 I sh CT

end Fields

theorem isoBH_eq_isoB (I : Input) (T : Array (List (Option Nat))) (K : List Lit) (ld fbs : List Nat) :
    isoBH I T K ld fbs = isoB I T K ld fbs := rfl

/-- The variables of the T-view are among those of the `Ops` view (membership only: the
order, hence mask bit positions, differs in general). -/
theorem UT_sub_Uof {I : Input} {sh : Shape} : ∀ k ∈ UT I sh, k ∈ Uof I sh := by
  intro k hk
  unfold UT at hk; unfold Uof
  rw [mem_nub] at hk ⊢
  obtain ⟨e, he, hk⟩ := List.mem_flatMap.mp hk
  exact List.mem_flatMap.mpr ⟨e, es2T_sub_es2 I sh e he, hk⟩

/-- **When both certified routes answer, they give the same verdict** (for every slot
interpretation extending the catalogue; neither run's class or certificate is assumed). -/
theorem runC_runT_agree {S : Catalogue} {I : Input} {r : Request} {B B' : Nat}
    {v v' : Verdict} {pl pl' : DPlan} {C C' : Nat} {tr tr' : Option Trace}
    (h : (runC S I r B).val = (.answered v pl C, tr))
    (h' : (runT S I r B').val = (.answered v' pl' C', tr')) :
    ∀ σ, ExtendsAt σ S I → v = v' := fun σ hσ =>
  ((runC_answered h).1 σ hσ).trans ((runT_answered h').1 σ hσ).symm

end CE22

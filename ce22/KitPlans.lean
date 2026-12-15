import Kit

/-!
# CE-22 kit, plan layer: `evalPoss_correct` once, both released versions as instances

Continues `ce22/Kit.lean`.  The plan layer (two direct plans, unate extremes, exactness of the
direct evaluator) is written once over a retained edge list `es`, using only `possible_iffE`
and the view's `ViewBridge`.  `Ops.evalPoss_correct` and `Combined.Public.evalPossT_correct` are
recovered with their released statements.
-/

namespace CE22.Kit
open Cascade Prep Reduce Ops Costed Inquiry Cascade.FinHigraph Combined

/-! ## The plan layer, once -/

section Plans
variable (I : Input) (sh : Shape) (es : List GEdge)

def cesE : List (GEdge × CGate) := es.map (fun e => (e, cgE I es e.gate))
def occE : List (Nat × Bool) := (cesE I es).flatMap (fun p => cgOcc true p.2)

def yesTestE : DPlan → Option Nat × Option Nat → Bool
  | .valuation, c => anyNat (fun m => routeOptE I sh es c.1 c.2 m) (2 ^ (UE I es).length)
  | .extremes, c => routeOptE I sh es c.1 c.2 (maskTop (occE I es) (UE I es).length)

def noTestE : DPlan → Option Nat × Option Nat → Bool
  | .valuation, c => anyNat (fun m => !routeOptE I sh es c.1 c.2 m) (2 ^ (UE I es).length)
  | .extremes, c => !routeOptE I sh es c.1 c.2 (maskBot (occE I es) (UE I es).length)

def evalPossE (p : DPlan) (feas : Bool) : Poss :=
  if feas then
    ⟨(choices I sh).any (fun c => presupOK sh c.1 c.2 && yesTestE I sh es p c),
     (choices I sh).any (fun c => presupOK sh c.1 c.2 && noTestE I sh es p c),
     (choices I sh).any (fun c => !presupOK sh c.1 c.2)⟩
  else ⟨false, false, false⟩

def OKE : DPlan → Prop
  | .valuation => True
  | .extremes => Unate (occE I es)

end Plans

section Extremes
variable {I : Input} {sh : Shape} {es : List GEdge}

theorem occE_lt : ∀ o ∈ occE I es, o.1 < (UE I es).length := by
  intro o ho
  unfold occE at ho
  obtain ⟨p, hp, ho⟩ := List.mem_flatMap.mp ho
  unfold cesE at hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact compile_occ_lt _ _ _ e.gate (fun a d v hat b hb hst => mem_UE he hat hb hst) true o ho

theorem routeE_mono {m m' : Nat} (hle : MaskLE (occE I es) m m') {b c : Nat}
    (h : routeE I sh es b c m = true) : routeE I sh es b c m' = true := by
  unfold routeE routeGCap at h ⊢
  rw [bMeetC_val] at h ⊢
  obtain ⟨i, hi, hr, hc⟩ := h
  refine ⟨i, hi, ?_, hc⟩
  rw [reachWithinC_get] at hr ⊢
  obtain ⟨k, hk1, hk2, s, hs, hw⟩ := hr
  refine ⟨k, hk1, hk2, s, hs, CWalk.mono (fun a z hst => ?_) hw⟩
  obtain ⟨hz, p, hp, hon, h1, h2⟩ := hst
  refine ⟨hz, p, hp, ?_, h1, h2⟩
  simp only [onM, cgEvalC_val] at hon ⊢
  exact (cg_mono hle true p.2 (fun o ho => List.mem_flatMap.mpr ⟨p, hp, ho⟩)).1 rfl hon

theorem routeOptE_mono {m m' : Nat} (hle : MaskLE (occE I es) m m') {rx ry : Option Nat}
    (h : routeOptE I sh es rx ry m = true) : routeOptE I sh es rx ry m' = true := by
  unfold routeOptE at h ⊢
  cases rx <;> cases ry <;> simp_all [routeE_mono hle]

theorem extremesE_yes (hu : Unate (occE I es)) (rx ry : Option Nat) :
    (∃ m, m < 2 ^ (UE I es).length ∧ routeOptE I sh es rx ry m = true) ↔
      routeOptE I sh es rx ry (maskTop (occE I es) (UE I es).length) = true :=
  ⟨fun ⟨m, _, hm⟩ => routeOptE_mono (maskLE_top hu occE_lt m) hm,
   fun h => ⟨_, maskOfFn_lt _ _, h⟩⟩

theorem extremesE_no (hu : Unate (occE I es)) (rx ry : Option Nat) :
    (∃ m, m < 2 ^ (UE I es).length ∧ routeOptE I sh es rx ry m = false) ↔
      routeOptE I sh es rx ry (maskBot (occE I es) (UE I es).length) = false := by
  constructor
  · rintro ⟨m, _, hm⟩
    cases e : routeOptE I sh es rx ry (maskBot (occE I es) (UE I es).length)
    · rfl
    · have := routeOptE_mono (maskLE_bot hu occE_lt m) e; rw [hm] at this; cases this
  · intro h; exact ⟨_, maskOfFn_lt _ _, h⟩

end Extremes

open Classical in
/-- **Exactness of the direct evaluator, once for every view with a link bridge.** -/
theorem evalPossE_correct {S : Catalogue} {I : Input} {r : Request} {sh : Shape} {h : Array Nat}
    {es : List GEdge} (hc : ClassE S I r sh h es) (hB : ViewBridge I sh es) (p : DPlan)
    (hp : OKE I es p) (feas : Bool)
    (hfeas : feas = true ↔ Feasible I (known I)) (σ : SlotInterp) (hσ : ExtendsAt σ S I) :
    Verdict.ofPoss (evalPossE I sh es p feas) = rSemanticAnswer σ I r := by
  unfold rSemanticAnswer
  congr 1
  have key : ∀ a, RPossible σ I r a ↔ feas = true ∧ ∃ c ∈ choices I sh, ∃ m,
      m < 2 ^ (UE I es).length ∧ ansAtE I sh es c.1 c.2 m = a := by
    intro a
    rw [possible_iffE hc hB σ hσ a, hfeas]
    constructor
    · rintro ⟨hF, rx, hx, ry, hy, hxy, m, hm, ha⟩
      exact ⟨hF, (rx, ry), (mem_choices _).mpr ⟨hx, hy, hxy⟩, m, hm, ha⟩
    · rintro ⟨hF, c, hc', m, hm, ha⟩
      obtain ⟨hx, hy, hxy⟩ := (mem_choices c).mp hc'
      exact ⟨hF, c.1, hx, c.2, hy, hxy, m, hm, ha⟩
  have hyes : ∀ c : Option Nat × Option Nat, (yesTestE I sh es p c = true ↔
      ∃ m, m < 2 ^ (UE I es).length ∧ routeOptE I sh es c.1 c.2 m = true) := by
    intro c
    cases p with
    | valuation => simp only [yesTestE]; rw [anyNat_iff]
    | extremes => simp only [yesTestE]; exact (extremesE_yes hp c.1 c.2).symm
  have hno : ∀ c : Option Nat × Option Nat, (noTestE I sh es p c = true ↔
      ∃ m, m < 2 ^ (UE I es).length ∧ routeOptE I sh es c.1 c.2 m = false) := by
    intro c
    cases p with
    | valuation => simp only [noTestE]; rw [anyNat_iff]; simp
    | extremes => simp only [noTestE, Bool.not_eq_true']; exact (extremesE_no hp c.1 c.2).symm
  have hpos : 0 < 2 ^ (UE I es).length := Nat.two_pow_pos _
  unfold evalPossE
  cases hf : feas
  · have : ∀ a, ¬ RPossible σ I r a := fun a h' => by rw [key, hf] at h'; exact absurd h'.1 (by simp)
    simp [this]
  · simp only [ite_true]
    congr 1
    · apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff, key]
      simp only [hf, true_and, List.any_eq_true, Bool.and_eq_true]
      constructor
      · rintro ⟨c, hc', h1, h2⟩
        obtain ⟨m, hm, hr⟩ := (hyes c).mp h2
        exact ⟨c, hc', m, hm, by simp [ansAtE, h1, hr]⟩
      · rintro ⟨c, hc', m, hm, ha⟩
        unfold ansAtE at ha
        split at ha
        · rename_i h1
          split at ha
          · rename_i h2; exact ⟨c, hc', h1, (hyes c).mpr ⟨m, hm, h2⟩⟩
          · cases ha
        · cases ha
    · apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff, key]
      simp only [hf, true_and, List.any_eq_true, Bool.and_eq_true]
      constructor
      · rintro ⟨c, hc', h1, h2⟩
        obtain ⟨m, hm, hr⟩ := (hno c).mp h2
        exact ⟨c, hc', m, hm, by simp [ansAtE, h1, hr]⟩
      · rintro ⟨c, hc', m, hm, ha⟩
        unfold ansAtE at ha
        split at ha
        · rename_i h1
          split at ha
          · cases ha
          · rename_i h2
            exact ⟨c, hc', h1, (hno c).mpr ⟨m, hm, by simpa using h2⟩⟩
        · cases ha
    · apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff, key]
      simp only [hf, true_and, List.any_eq_true, Bool.not_eq_true']
      constructor
      · rintro ⟨c, hc', h1⟩
        exact ⟨c, hc', 0, hpos, by simp [ansAtE, h1]⟩
      · rintro ⟨c, hc', m, _, ha⟩
        unfold ansAtE at ha
        split at ha
        · split at ha <;> cases ha
        · rename_i h1; exact ⟨c, hc', by simpa using h1⟩

section Instances2
variable {S : Catalogue} {I : Input} {r : Request} {sh : Shape} {h : Array Nat}

/-! ### Plan layer instances -/

/-- `Combined.Public.evalPossT_correct`, re-derived from the kit (statement copied verbatim). -/
theorem evalPossT_correct_of_kit (hc : Combined.Public.ClassT S I r sh h) (p : DPlan)
    (hp : Combined.Public.DPlan.OKT I sh p) (feas : Bool)
    (hfeas : feas = true ↔ Feasible I (known I)) (σ : SlotInterp) (hσ : ExtendsAt σ S I) :
    Verdict.ofPoss (Combined.Public.evalPossT I sh p feas) = rSemanticAnswer σ I r :=
  evalPossE_correct (classE_of_classT hc) bridge_es2T p hp feas hfeas σ hσ

theorem routeOpt_eq_routeOptE (rx ry : Option Nat) (m : Nat) :
    routeOpt I sh rx ry m = routeOptE I sh (es2 I sh) rx ry m := by
  cases rx <;> cases ry
  · rfl
  · rfl
  · rfl
  · exact route_cap I sh _ _ m

theorem evalPoss_eq_evalPossE (p : DPlan) (feas : Bool) :
    evalPoss I sh p feas = evalPossE I sh (es2 I sh) p feas := by
  have hy : yesTest I sh p = yesTestE I sh (es2 I sh) p := by
    funext c; cases p <;> simp only [yesTest, yesTestE, routeOpt_eq_routeOptE] <;> rfl
  have hn : noTest I sh p = noTestE I sh (es2 I sh) p := by
    funext c; cases p <;> simp only [noTest, noTestE, routeOpt_eq_routeOptE] <;> rfl
  unfold evalPoss evalPossE
  rw [hy, hn]

/-- `Ops.evalPoss_correct`, re-derived from the kit (statement copied verbatim). -/
theorem evalPoss_correct_of_kit (hc : Ops.ClassOK S I r sh h) (p : DPlan) (hp : p.OK I sh)
    (feas : Bool) (hfeas : feas = true ↔ Feasible I (known I)) (σ : SlotInterp)
    (hσ : ExtendsAt σ S I) :
    Verdict.ofPoss (evalPoss I sh p feas) = rSemanticAnswer σ I r := by
  rw [evalPoss_eq_evalPossE]
  exact evalPossE_correct (classE_of_classOK hc) bridge_es2 p hp feas hfeas σ hσ

/-! ### On `ClassOK` both kits compute the same verdict (consequence, not a new fact) -/

theorem verdicts_agree_on_classOK (hc : Ops.ClassOK S I r sh h) (p q : DPlan) (hp : p.OK I sh)
    (hq : Combined.Public.DPlan.OKT I sh q) (feas : Bool)
    (hfeas : feas = true ↔ Feasible I (known I)) (σ : SlotInterp) (hσ : ExtendsAt σ S I) :
    Verdict.ofPoss (evalPoss I sh p feas) = Verdict.ofPoss (Combined.Public.evalPossT I sh q feas) := by
  rw [evalPoss_correct_of_kit hc p hp feas hfeas σ hσ,
    evalPossT_correct_of_kit (Combined.Public.classT_of_classOK hc) q hq feas hfeas σ hσ]

end Instances2

end CE22.Kit

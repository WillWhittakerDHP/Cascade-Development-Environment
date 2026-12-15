import Combined.Public

/-! # CE-22 — one view kit, parameterized by the retained edge list

`Ops.Direct` (§§ View … evalPoss_correct) and `Combined.Public` §1 are the same development
over two retained edge lists (`Ops.es2`, the route cone; `Combined.es2T`, the combined cone).
Here the development is written once over an arbitrary retained list `E`, under one hypothesis:

* `Faithful I sh E` — between candidate-region blobs and within the bound, gated walks of `E`
  are exactly those of the settled admitted edges `es1` (pointwise in endpoints and length).

Both released kits are then instances (`ops_possible_iff`, `ops_evalPoss_correct`,
`T_possible_iff`, `T_evalPoss_correct`), and the only view-specific proof obligation is the
pointwise walk lemma (`Reduce.gwalk_cone_iff`, `Combined.gwalk_tcone_iff`).
-/

namespace CE22.Kit
open Cascade Prep Reduce Ops Costed Inquiry Cascade.FinHigraph Combined

/-- **The one view-specific obligation**: pointwise walk preservation relative to `es1`. -/
def Faithful (I : Input) (sh : Shape) (E : List GEdge) : Prop :=
  ∀ (W : World) (k : Nat) (a z : Fin I.org.n), a ∈ regList I sh sh.x → z ∈ regList I sh sh.y →
    k ≤ sh.ℓ → (GWalk W I.org.n E k a z ↔ GWalk W I.org.n (es1 I sh) k a z)

theorem faithful_es2 (I : Input) (sh : Shape) : Faithful I sh (es2 I sh) :=
  fun _ _ _ _ ha hz hk => gwalk_cone_iff ha hz hk

theorem faithful_es2T (I : Input) (sh : Shape) : Faithful I sh (es2T I sh) :=
  fun _ _ _ _ ha hz hk => gwalk_tcone_iff ha hz hk

section View
variable (I : Input) (sh : Shape) (E : List GEdge)

def gdsV : List Nat := E.flatMap (fun e => e.gate.descs)
def UV : List (Nat × Nat) := nub (E.flatMap (fun e => gateVars I e.gate))
def cgV (g : Gate) : CGate := compile (fb I) (SLof I) (UV I E) g
def cesV : List (GEdge × CGate) := E.map (fun e => (e, cgV I E e.gate))
def routeV (b c m : Nat) : Bool := routeG I sh E (cgV I E) b c m
def routeOptV (rx ry : Option Nat) (m : Nat) : Bool :=
  match rx, ry with
  | some b, some c => routeV I sh E b c m
  | _, _ => false
def ansAtV (rx ry : Option Nat) (m : Nat) : Ans :=
  if presupOK sh rx ry then (if routeOptV I sh E rx ry m then .yes else .no) else .inapplicable
def occV : List (Nat × Bool) := (cesV I E).flatMap (fun p => cgOcc true p.2)

end View

/-- The class relative to a retained list `E`. -/
structure ClassV (S : Catalogue) (I : Input) (r : Request) (sh : Shape) (h : Array Nat)
    (E : List GEdge) : Prop where
  shape : shapeOf S r = some sh
  cons : ∀ c ∈ I.constraints, litConj c = true
  rank1 : ∀ p ∈ subPairs I.org, h.getD p.2 0 < h.getD p.1 0
  rank2 : ∀ a, a < I.org.n → h.getD a 0 ≤ I.org.n
  fixed : ∀ e ∈ E, ∀ d ∈ e.gate.descs, (fb I d).isSome = true
  iso : Isolated I (known I) (gdsV E)

section Transport
variable {I : Input} {sh : Shape} {E : List GEdge}

theorem mem_UV {e : GEdge} (he : e ∈ E) {a d : Nat} {v : Bool}
    (hat : (a, d, v) ∈ e.gate.atoms) {b : Nat} (hfb : fb I d = some b)
    (hst : stLookup (SLof I) (a, b) = none) : (a, b) ∈ UV I E := by
  unfold UV
  rw [mem_nub]
  refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
  unfold gateVars
  refine List.mem_filterMap.mpr ⟨(a, d, v), hat, ?_⟩
  simp [hfb, hst]

theorem UV_fbs : ∀ k ∈ UV I E, k.2 ∈ FBS I (known I) (gdsV E) := by
  intro k hk
  unfold UV at hk
  rw [mem_nub] at hk
  obtain ⟨e, he, hk⟩ := List.mem_flatMap.mp hk
  unfold gateVars at hk
  obtain ⟨⟨a, d, v⟩, hat, hk⟩ := List.mem_filterMap.mp hk
  simp only at hk
  split at hk
  · rename_i b hfb
    split at hk
    · simp only [Option.some.injEq] at hk
      subst hk
      refine List.mem_filterMap.mpr ⟨d, List.mem_append_right _ ?_, hfb⟩
      exact List.mem_flatMap.mpr ⟨e, he, Gate.mem_descs_of_atom hat⟩
    · cases hk
  · cases hk

theorem agree_worldV (hfix : ∀ e ∈ E, ∀ d ∈ e.gate.descs, (fb I d).isSome = true)
    {W : World} (hW : Admissible I W) :
    ∀ e ∈ E, (e.gate.Holds W ↔ cgEval (maskW (UV I E) W) (cgV I E e.gate) = true) := by
  intro e he
  apply Ops.compile_correct
  intro a d v hat
  obtain ⟨b, hfb⟩ := Option.isSome_iff_exists.mp (hfix e he d (Gate.mem_descs_of_atom hat))
  refine ⟨b, hfb, ref_of_fb hW hfb, fun w hw => stLookup_sound hW hw, fun hst => ?_⟩
  have hu := mem_UV he hat hfb hst
  exact ⟨hu, (maskW_bit _ W hu).symm⟩

theorem agree_mkV (hfix : ∀ e ∈ E, ∀ d ∈ e.gate.descs, (fb I d).isSome = true)
    (hF : Feasible I (known I)) {rx ry : Option Nat}
    (hx : rx ∈ allowed I (known I) sh.x) (hy : ry ∈ allowed I (known I) sh.y)
    (hxy : sh.x = sh.y → rx = ry) (m : Nat) :
    ∀ e ∈ E, (e.gate.Holds (mkWorld I (known I) (settledList I (known I)) (UV I E) sh.x sh.y rx ry m)
      ↔ cgEval m (cgV I E e.gate) = true) := by
  intro e he
  apply Ops.compile_correct
  intro a d v hat
  obtain ⟨b, hfb⟩ := Option.isSome_iff_exists.mp (hfix e he d (Gate.mem_descs_of_atom hat))
  refine ⟨b, hfb, mkWorld_ref_fixed hF hx hy hxy hfb, fun w hw => mkWorld_val_settled hw,
    fun hst => ?_⟩
  have hu := mem_UV he hat hfb hst
  exact ⟨hu, mkWorld_val_var hst hu⟩

/-- **The bridge, once**: for any faithful retained list and any agreeing compilation. -/
theorem linkSem_iff_routeG_of_faithful (hE : Faithful I sh E) {h : Array Nat} {W : World}
    (hW : Admissible I W)
    (hr1 : ∀ p ∈ subPairs I.org, h.getD p.2 0 < h.getD p.1 0)
    (hr2 : ∀ a, a < I.org.n → h.getD a 0 ≤ I.org.n) (m : Nat) (cg : Gate → CGate)
    (hg : ∀ e ∈ E, (e.gate.Holds W ↔ cgEval m (cg e.gate) = true)) :
    LinkSem sh.edges sh.ℓ sh.dm I W sh.x sh.y ↔
      ∃ b c, W.ref sh.x = some b ∧ W.ref sh.y = some c ∧ routeG I sh E cg b c m = true := by
  have hK := known_sound hW
  constructor
  · rintro ⟨b, c, hb, hc, a, z, ha, hz, hcb, hcc, k, hk1, hk2, hw⟩
    refine ⟨b, c, hb, hc, ?_⟩
    have hRa := (reg_iff (sh := sh) hr1 hr2 b a).mpr ⟨ha, hcb⟩
    have hRz := (reg_iff (sh := sh) hr1 hr2 c z).mpr ⟨hz, hcc⟩
    have haS : a ∈ regList I sh sh.x := (mem_regList _ a).mpr ⟨b, cb_of_ref hW hb, hRa⟩
    have hzT : z ∈ regList I sh sh.y := (mem_regList _ z).mpr ⟨c, cb_of_ref hW hc, hRz⟩
    have hw1 : GWalk W I.org.n (es1 I sh) k a z := (gwalk_ctx_iff hK).mpr hw
    have hw2 : GWalk W I.org.n E k a z := (hE W k a z haS hzT hk2).mpr hw1
    have hcw := gwalk_cwalk_ces (cg := fun e => cg e.gate) (m := m)
      (fun e he hh => (hg e he).mp hh) hw2
    unfold routeG
    rw [bMeetC_val]
    refine ⟨z.val, z.isLt, ?_, hRz⟩
    rw [reachWithinC_get]
    exact ⟨k, hk1, hk2, a.val, hRa, hcw⟩
  · rintro ⟨b, c, hb, hc, hroute⟩
    unfold routeG at hroute
    rw [bMeetC_val] at hroute
    obtain ⟨i, hi, hreach, hRi⟩ := hroute
    rw [reachWithinC_get] at hreach
    obtain ⟨k, hk1, hk2, s, hRs, hcw⟩ := hreach
    have hs : s < I.org.n := by
      have := bget_lt hRs; unfold Reg at this; rwa [regC_size] at this
    obtain ⟨_, hw2⟩ := cwalk_gwalk_ces (W := W) (cg := fun e => cg e.gate) (m := m)
      (fun e he hh => (hg e he).mpr hh) hcw hs
    have hRs' := (reg_iff (sh := sh) hr1 hr2 b ⟨s, hs⟩).mp hRs
    have hRi' := (reg_iff (sh := sh) hr1 hr2 c ⟨i, hi⟩).mp hRi
    have haS : (⟨s, hs⟩ : Fin I.org.n) ∈ regList I sh sh.x :=
      (mem_regList _ _).mpr ⟨b, cb_of_ref hW hb, hRs⟩
    have hzT : (⟨i, hi⟩ : Fin I.org.n) ∈ regList I sh sh.y :=
      (mem_regList _ _).mpr ⟨c, cb_of_ref hW hc, hRi⟩
    have hw1 := (hE W k ⟨s, hs⟩ ⟨i, hi⟩ haS hzT hk2).mp hw2
    have hw0 := (gwalk_ctx_iff hK).mp hw1
    exact ⟨b, c, hb, hc, ⟨s, hs⟩, ⟨i, hi⟩, hRs'.1, hRi'.1, hRs'.2, hRi'.2, k, hk1, hk2, hw0⟩

end Transport

section Answer
variable {S : Catalogue} {I : Input} {r : Request} {sh : Shape} {h : Array Nat} {E : List GEdge}

set_option linter.deprecated false in
theorem rAnswer_eq_ansAtV (hE : Faithful I sh E) (hc : ClassV S I r sh h E) (σ : SlotInterp)
    (hσ : ExtendsAt σ S I) {W : World} (hW : Admissible I W) (m : Nat)
    (hg : ∀ e ∈ E, (e.gate.Holds W ↔ cgEval m (cgV I E e.gate) = true)) :
    rAnswerOf σ I r W = ansAtV I sh E (W.ref sh.x) (W.ref sh.y) m := by
  obtain ⟨hp, ha, hds, hb, hl⟩ := shapeOf_spec hc.shape
  have hpre : rsem σ I W I.laws [] r.presup ↔ presupOK sh (W.ref sh.x) (W.ref sh.y) = true := by
    rw [hp, rsem, presupAtoms_sem I W I.laws [] sh.φ sh.ds ha]
    exact presupOK_iff hds
  have hbody : rsem σ I W I.laws [] r.body ↔ routeOptV I sh E (W.ref sh.x) (W.ref sh.y) m = true := by
    rw [hb, rsem]
    simp only [List.map_cons, List.map_nil, Tm.eval]
    rw [hσ _ _ hl W]
    show LinkSem sh.edges sh.ℓ sh.dm I W sh.x sh.y ↔ _
    rw [linkSem_iff_routeG_of_faithful hE hW hc.rank1 hc.rank2 m (cgV I E) hg]
    unfold routeOptV routeV
    cases hx : W.ref sh.x <;> cases hy : W.ref sh.y <;> simp
  unfold rAnswerOf ansAtV
  by_cases h1 : presupOK sh (W.ref sh.x) (W.ref sh.y) = true
  · rw [if_pos (hpre.mpr h1), if_pos h1]
    by_cases h2 : routeOptV I sh E (W.ref sh.x) (W.ref sh.y) m = true
    · rw [if_pos (hbody.mpr h2), if_pos h2]
    · rw [if_neg (fun h' => h2 (hbody.mp h')), if_neg h2]
  · rw [if_neg (fun h' => h1 (hpre.mp h')), if_neg h1]

/-- **The possible answers, once, for every faithful view.** -/
theorem possible_iffV (hE : Faithful I sh E) (hc : ClassV S I r sh h E) (σ : SlotInterp)
    (hσ : ExtendsAt σ S I) (a : Ans) :
    RPossible σ I r a ↔
      Feasible I (known I) ∧ ∃ rx ∈ allowed I (known I) sh.x, ∃ ry ∈ allowed I (known I) sh.y,
        (sh.x = sh.y → rx = ry) ∧ ∃ m, m < 2 ^ (UV I E).length ∧ ansAtV I sh E rx ry m = a := by
  constructor
  · rintro ⟨W, hW, hans⟩
    refine ⟨feasible_of_world hW, W.ref sh.x, ref_mem_allowed hW _, W.ref sh.y,
      ref_mem_allowed hW _, fun e => by rw [e], maskW (UV I E) W, maskW_lt _ _, ?_⟩
    rw [← rAnswer_eq_ansAtV hE hc σ hσ hW _ (agree_worldV hc.fixed hW), hans]
  · rintro ⟨hF, rx, hx, ry, hy, hxy, m, _, hans⟩
    set W := mkWorld I (known I) (settledList I (known I)) (UV I E) sh.x sh.y rx ry m
    have hW : Admissible I W := mkWorld_admissible hc.cons hF hc.iso UV_fbs hx hy hxy
    refine ⟨W, hW, ?_⟩
    rw [rAnswer_eq_ansAtV hE hc σ hσ hW m (agree_mkV hc.fixed hF hx hy hxy m)]
    rw [mkWorld_ref_x, mkWorld_ref_y hxy]
    exact hans

end Answer

/-! ## The two plans, once -/

section Plans
variable (I : Input) (sh : Shape) (E : List GEdge)

def yesTestV : DPlan → Option Nat × Option Nat → Bool
  | .valuation, c => anyNat (fun m => routeOptV I sh E c.1 c.2 m) (2 ^ (UV I E).length)
  | .extremes, c => routeOptV I sh E c.1 c.2 (maskTop (occV I E) (UV I E).length)

def noTestV : DPlan → Option Nat × Option Nat → Bool
  | .valuation, c => anyNat (fun m => !routeOptV I sh E c.1 c.2 m) (2 ^ (UV I E).length)
  | .extremes, c => !routeOptV I sh E c.1 c.2 (maskBot (occV I E) (UV I E).length)

def evalPossV (p : DPlan) (feas : Bool) : Poss :=
  if feas then
    ⟨(choices I sh).any (fun c => presupOK sh c.1 c.2 && yesTestV I sh E p c),
     (choices I sh).any (fun c => presupOK sh c.1 c.2 && noTestV I sh E p c),
     (choices I sh).any (fun c => !presupOK sh c.1 c.2)⟩
  else ⟨false, false, false⟩

def OKV : DPlan → Prop
  | .valuation => True
  | .extremes => Unate (occV I E)

end Plans

section Extremes
variable {I : Input} {sh : Shape} {E : List GEdge}

theorem occV_lt : ∀ o ∈ occV I E, o.1 < (UV I E).length := by
  intro o ho
  unfold occV at ho
  obtain ⟨p, hp, ho⟩ := List.mem_flatMap.mp ho
  unfold cesV at hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact compile_occ_lt _ _ _ e.gate (fun a d v hat b hb hst => mem_UV he hat hb hst) true o ho

theorem routeV_mono {m m' : Nat} (hle : MaskLE (occV I E) m m') {b c : Nat}
    (h : routeV I sh E b c m = true) : routeV I sh E b c m' = true := by
  unfold routeV routeG at h ⊢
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

theorem routeOptV_mono {m m' : Nat} (hle : MaskLE (occV I E) m m') {rx ry : Option Nat}
    (h : routeOptV I sh E rx ry m = true) : routeOptV I sh E rx ry m' = true := by
  unfold routeOptV at h ⊢
  cases rx <;> cases ry <;> simp_all [routeV_mono hle]

theorem extremesV_yes (hu : Unate (occV I E)) (rx ry : Option Nat) :
    (∃ m, m < 2 ^ (UV I E).length ∧ routeOptV I sh E rx ry m = true) ↔
      routeOptV I sh E rx ry (maskTop (occV I E) (UV I E).length) = true :=
  ⟨fun ⟨m, _, hm⟩ => routeOptV_mono (maskLE_top hu occV_lt m) hm,
   fun h => ⟨_, maskOfFn_lt _ _, h⟩⟩

theorem extremesV_no (hu : Unate (occV I E)) (rx ry : Option Nat) :
    (∃ m, m < 2 ^ (UV I E).length ∧ routeOptV I sh E rx ry m = false) ↔
      routeOptV I sh E rx ry (maskBot (occV I E) (UV I E).length) = false := by
  constructor
  · rintro ⟨m, _, hm⟩
    cases e : routeOptV I sh E rx ry (maskBot (occV I E) (UV I E).length)
    · rfl
    · have := routeOptV_mono (maskLE_bot hu occV_lt m) e; rw [hm] at this; cases this
  · intro h; exact ⟨_, maskOfFn_lt _ _, h⟩

end Extremes

open Classical in
/-- **Exactness of the direct evaluator, once, for every faithful view.** -/
theorem evalPossV_correct {S : Catalogue} {I : Input} {r : Request} {sh : Shape} {h : Array Nat}
    {E : List GEdge} (hE : Faithful I sh E)
    (hc : ClassV S I r sh h E) (p : DPlan) (hp : OKV I E p) (feas : Bool)
    (hfeas : feas = true ↔ Feasible I (known I)) (σ : SlotInterp) (hσ : ExtendsAt σ S I) :
    Verdict.ofPoss (evalPossV I sh E p feas) = rSemanticAnswer σ I r := by
  unfold rSemanticAnswer
  congr 1
  have key : ∀ a, RPossible σ I r a ↔ feas = true ∧ ∃ c ∈ choices I sh, ∃ m,
      m < 2 ^ (UV I E).length ∧ ansAtV I sh E c.1 c.2 m = a := by
    intro a
    rw [possible_iffV hE hc σ hσ a, hfeas]
    constructor
    · rintro ⟨hF, rx, hx, ry, hy, hxy, m, hm, ha⟩
      exact ⟨hF, (rx, ry), (mem_choices _).mpr ⟨hx, hy, hxy⟩, m, hm, ha⟩
    · rintro ⟨hF, c, hc', m, hm, ha⟩
      obtain ⟨hx, hy, hxy⟩ := (mem_choices c).mp hc'
      exact ⟨hF, c.1, hx, c.2, hy, hxy, m, hm, ha⟩
  have hyes : ∀ c : Option Nat × Option Nat, (yesTestV I sh E p c = true ↔
      ∃ m, m < 2 ^ (UV I E).length ∧ routeOptV I sh E c.1 c.2 m = true) := by
    intro c
    cases p with
    | valuation => simp only [yesTestV]; rw [anyNat_iff]
    | extremes => simp only [yesTestV]; exact (extremesV_yes hp c.1 c.2).symm
  have hno : ∀ c : Option Nat × Option Nat, (noTestV I sh E p c = true ↔
      ∃ m, m < 2 ^ (UV I E).length ∧ routeOptV I sh E c.1 c.2 m = false) := by
    intro c
    cases p with
    | valuation => simp only [noTestV]; rw [anyNat_iff]; simp
    | extremes => simp only [noTestV, Bool.not_eq_true']; exact (extremesV_no hp c.1 c.2).symm
  have hpos : 0 < 2 ^ (UV I E).length := Nat.two_pow_pos _
  unfold evalPossV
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
        exact ⟨c, hc', m, hm, by simp [ansAtV, h1, hr]⟩
      · rintro ⟨c, hc', m, hm, ha⟩
        unfold ansAtV at ha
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
        exact ⟨c, hc', m, hm, by simp [ansAtV, h1, hr]⟩
      · rintro ⟨c, hc', m, hm, ha⟩
        unfold ansAtV at ha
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
        exact ⟨c, hc', 0, hpos, by simp [ansAtV, h1]⟩
      · rintro ⟨c, hc', m, _, ha⟩
        unfold ansAtV at ha
        split at ha
        · split at ha <;> cases ha
        · rename_i h1; exact ⟨c, hc', by simpa using h1⟩

/-! ## Both released kits are instances -/

section Instances
variable {S : Catalogue} {I : Input} {r : Request} {sh : Shape} {h : Array Nat}

theorem classV_es2_iff : ClassV S I r sh h (es2 I sh) ↔ ClassOK S I r sh h :=
  ⟨fun c => ⟨c.shape, c.cons, c.rank1, c.rank2, c.fixed, c.iso⟩,
   fun c => ⟨c.shape, c.cons, c.rank1, c.rank2, c.fixed, c.iso⟩⟩

theorem classV_es2T_iff : ClassV S I r sh h (es2T I sh) ↔ Combined.Public.ClassT S I r sh h :=
  ⟨fun c => ⟨c.shape, c.cons, c.rank1, c.rank2, c.fixed, c.iso⟩,
   fun c => ⟨c.shape, c.cons, c.rank1, c.rank2, c.fixed, c.iso⟩⟩

/-- The `Ops` view is the instance at `es2`, definitionally. -/
theorem UV_es2 : UV I (es2 I sh) = Uof I sh := rfl
theorem ansAtV_es2 : ansAtV I sh (es2 I sh) = ansAt I sh := rfl
theorem evalPossV_es2 : evalPossV I sh (es2 I sh) = evalPoss I sh := rfl
theorem OKV_es2 : OKV I (es2 I sh) = DPlan.OK I sh := rfl

/-- The T view is the instance at `es2T`: definitionally on everything but the reach bound,
which the release's `routeG_cap` handles. -/
theorem UV_es2T : UV I (es2T I sh) = Combined.Public.UT I sh := rfl
theorem occV_es2T : occV I (es2T I sh) = Combined.Public.occT I sh := rfl
theorem OKV_es2T : OKV I (es2T I sh) = Combined.Public.DPlan.OKT I sh := rfl
theorem routeOptV_es2T : routeOptV I sh (es2T I sh) = Combined.Public.routeOptT I sh := by
  funext rx ry m
  cases rx <;> cases ry <;> simp [routeOptV, Combined.Public.routeOptT, routeV,
    Combined.Public.routeT, routeG_cap] <;> rfl
theorem ansAtV_es2T : ansAtV I sh (es2T I sh) = Combined.Public.ansAtT I sh := by
  funext rx ry m
  simp only [ansAtV, Combined.Public.ansAtT, routeOptV_es2T]
theorem evalPossV_es2T : evalPossV I sh (es2T I sh) = Combined.Public.evalPossT I sh := by
  funext p feas
  cases p <;> simp only [evalPossV, Combined.Public.evalPossT, yesTestV, noTestV,
    Combined.Public.yesTestT, Combined.Public.noTestT, routeOptV_es2T, UV_es2T, occV_es2T]

/-- `Ops.possible_iff`, recovered from the kit. -/
theorem ops_possible_iff (hc : ClassOK S I r sh h) (σ : SlotInterp) (hσ : ExtendsAt σ S I) (a : Ans) :
    RPossible σ I r a ↔
      Feasible I (known I) ∧ ∃ rx ∈ allowed I (known I) sh.x, ∃ ry ∈ allowed I (known I) sh.y,
        (sh.x = sh.y → rx = ry) ∧ ∃ m, m < 2 ^ (Uof I sh).length ∧ ansAt I sh rx ry m = a :=
  possible_iffV (faithful_es2 I sh) (classV_es2_iff.mpr hc) σ hσ a

/-- `Combined.Public.possible_iffT`, recovered from the kit. -/
theorem T_possible_iff (hc : Combined.Public.ClassT S I r sh h) (σ : SlotInterp) (hσ : ExtendsAt σ S I)
    (a : Ans) :
    RPossible σ I r a ↔
      Feasible I (known I) ∧ ∃ rx ∈ allowed I (known I) sh.x, ∃ ry ∈ allowed I (known I) sh.y,
        (sh.x = sh.y → rx = ry) ∧ ∃ m, m < 2 ^ (Combined.Public.UT I sh).length ∧
          Combined.Public.ansAtT I sh rx ry m = a := by
  rw [← ansAtV_es2T, ← UV_es2T]
  exact possible_iffV (faithful_es2T I sh) (classV_es2T_iff.mpr hc) σ hσ a

/-- `Ops.evalPoss_correct`, recovered from the kit. -/
theorem ops_evalPoss_correct (hc : ClassOK S I r sh h) (p : DPlan) (hp : p.OK I sh) (feas : Bool)
    (hfeas : feas = true ↔ Feasible I (known I)) (σ : SlotInterp) (hσ : ExtendsAt σ S I) :
    Verdict.ofPoss (evalPoss I sh p feas) = rSemanticAnswer σ I r :=
  evalPossV_correct (faithful_es2 I sh) (classV_es2_iff.mpr hc) p hp feas hfeas σ hσ

/-- `Combined.Public.evalPossT_correct`, recovered from the kit. -/
theorem T_evalPoss_correct (hc : Combined.Public.ClassT S I r sh h) (p : DPlan)
    (hp : Combined.Public.DPlan.OKT I sh p) (feas : Bool)
    (hfeas : feas = true ↔ Feasible I (known I)) (σ : SlotInterp) (hσ : ExtendsAt σ S I) :
    Verdict.ofPoss (Combined.Public.evalPossT I sh p feas) = rSemanticAnswer σ I r := by
  rw [← evalPossV_es2T]
  exact evalPossV_correct (faithful_es2T I sh) (classV_es2T_iff.mpr hc) p hp feas hfeas σ hσ

end Instances

end CE22.Kit

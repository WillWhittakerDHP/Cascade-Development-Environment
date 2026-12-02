import Mathlib.Algebra.BigOperators.Ring.List
import Ops.Certified
import Combined.Admission
import Combined.Counted
import Combined.CostP

/-!
# Combined.Public — the combined-cone direct route on the public path

This file builds `runT`, a direct-route procedure alongside `Ops.prepC` / `Ops.runC`, and proves
its contracts.  Section map:

1. **The T-view kit** — the reduced view `es2T = T(settle(admitted edges))`, its *explicit*
   variable set `UT` (the unsettled bearer-level variables of the gates `T` retains; a smaller
   edge view may shrink it, and the mask space is `2 ^ |UT|`), the view-relative class
   `ClassT`, and the exact answer field of the original request (`possible_iffT`,
   `evalPossT_correct`).  Reach is the **capped** reach `routeGCap` (`min ℓ n` rounds).
2. §§2–18: the clamped route bound, the counted preparation `prepT`, organization and
   request-level admission, the guarded certificate arithmetic, `runT` and its theorems;
   §19 clamp invariance at `runT` level (`runTFrom_clamp`, `runT_clamp`); §20 the public
   resource contract (`publicT`, allowance-bounded, and the separate general route `generalT`).

Representation equality, semantic equivalence and resource statements are kept separate.

**Cost meaning.**  Organization and formula admission (`wfC`) and the combined cone (`tconeP`)
are written in the explicit primitive model P of `Combined.CostP`: their counts are derived, not
annotated, except the input-reading charges of `Ops.tabC` and `compTabC`.  The remaining charges
of the path, those of the `Ops` stages, are annotations, listed in `Combined.CostAudit`; the
whole-run inequality of `runT_answered` is a model-P statement only for the derived stages.
-/

set_option linter.unusedSimpArgs false

namespace Combined.Public
open Cascade Prep Reduce Ops Costed Inquiry Cascade.FinHigraph Combined Combined.CostP

/-! ## 1. The T-view kit -/

section View
variable (I : Input) (sh : Shape)

/-- Descriptions mentioned by the gates that `T` retains. -/
def gdsT : List Nat := (es2T I sh).flatMap (fun e => e.gate.descs)

/-- **The variable set of the T-view** (explicit): the unsettled bearer-level variables of the
retained gates, without duplicates. -/
def UT : List (Nat × Nat) := nub ((es2T I sh).flatMap (fun e => gateVars I e.gate))

/-- Gate compilation over the explicit variable set `UT`. -/
def cgT (g : Gate) : CGate := compile (fb I) (SLof I) (UT I sh) g

def cesT : List (GEdge × CGate) := (es2T I sh).map (fun e => (e, cgT I sh e.gate))

/-- The route on the T-view with capped reach (`min ℓ n` rounds). -/
def routeT (b c m : Nat) : Bool := routeGCap I sh (es2T I sh) (cgT I sh) b c m

def routeOptT (rx ry : Option Nat) (m : Nat) : Bool :=
  match rx, ry with
  | some b, some c => routeT I sh b c m
  | _, _ => false

/-- The answer of one choice on the T-view. -/
def ansAtT (rx ry : Option Nat) (m : Nat) : Ans :=
  if presupOK sh rx ry then (if routeOptT I sh rx ry m then .yes else .no) else .inapplicable

/-- Variable occurrences of the retained compiled gates. -/
def occT : List (Nat × Bool) := (cesT I sh).flatMap (fun p => cgOcc true p.2)

end View

/-- **The view-relative class.**  Identical to `Ops.ClassOK` except that the `fixed` and `iso`
conditions are required only for the gates `T` retains (fixedness is a compilation obligation of
the view; well-formedness of every supplied gate is checked separately, on the original
supply). -/
structure ClassT (S : Catalogue) (I : Input) (r : Request) (sh : Shape) (h : Array Nat) : Prop where
  shape : shapeOf S r = some sh
  cons : ∀ c ∈ I.constraints, litConj c = true
  rank1 : ∀ p ∈ subPairs I.org, h.getD p.2 0 < h.getD p.1 0
  rank2 : ∀ a, a < I.org.n → h.getD a 0 ≤ I.org.n
  fixed : ∀ e ∈ es2T I sh, ∀ d ∈ e.gate.descs, (fb I d).isSome = true
  iso : Isolated I (known I) (gdsT I sh)

section Transport
variable {I : Input} {sh : Shape}

theorem mem_UT {e : GEdge} (he : e ∈ es2T I sh) {a d : Nat} {v : Bool}
    (hat : (a, d, v) ∈ e.gate.atoms) {b : Nat} (hfb : fb I d = some b)
    (hst : stLookup (SLof I) (a, b) = none) : (a, b) ∈ UT I sh := by
  unfold UT
  rw [mem_nub]
  refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
  unfold gateVars
  refine List.mem_filterMap.mpr ⟨(a, d, v), hat, ?_⟩
  simp [hfb, hst]

theorem UT_fbs : ∀ k ∈ UT I sh, k.2 ∈ FBS I (known I) (gdsT I sh) := by
  intro k hk
  unfold UT at hk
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

/-- Gate agreement for an admissible world and its own mask over `UT`. -/
theorem agree_worldT (hfix : ∀ e ∈ es2T I sh, ∀ d ∈ e.gate.descs, (fb I d).isSome = true)
    {W : World} (hW : Admissible I W) :
    ∀ e ∈ es2T I sh, (e.gate.Holds W ↔ cgEval (maskW (UT I sh) W) (cgT I sh e.gate) = true) := by
  intro e he
  apply Ops.compile_correct
  intro a d v hat
  obtain ⟨b, hfb⟩ := Option.isSome_iff_exists.mp (hfix e he d (Gate.mem_descs_of_atom hat))
  refine ⟨b, hfb, ref_of_fb hW hfb, fun w hw => stLookup_sound hW hw, fun hst => ?_⟩
  have hu := mem_UT he hat hfb hst
  exact ⟨hu, (maskW_bit _ W hu).symm⟩

/-- Gate agreement for a witness world. -/
theorem agree_mkT (hfix : ∀ e ∈ es2T I sh, ∀ d ∈ e.gate.descs, (fb I d).isSome = true)
    (hF : Feasible I (known I)) {rx ry : Option Nat}
    (hx : rx ∈ allowed I (known I) sh.x) (hy : ry ∈ allowed I (known I) sh.y)
    (hxy : sh.x = sh.y → rx = ry) (m : Nat) :
    ∀ e ∈ es2T I sh, (e.gate.Holds (mkWorld I (known I) (settledList I (known I)) (UT I sh) sh.x sh.y rx ry m)
      ↔ cgEval m (cgT I sh e.gate) = true) := by
  intro e he
  apply Ops.compile_correct
  intro a d v hat
  obtain ⟨b, hfb⟩ := Option.isSome_iff_exists.mp (hfix e he d (Gate.mem_descs_of_atom hat))
  refine ⟨b, hfb, mkWorld_ref_fixed hF hx hy hxy hfb, fun w hw => mkWorld_val_settled hw,
    fun hst => ?_⟩
  have hu := mem_UT he hat hfb hst
  exact ⟨hu, mkWorld_val_var hst hu⟩

end Transport

section Answer
variable {S : Catalogue} {I : Input} {r : Request} {sh : Shape} {h : Array Nat}

set_option linter.deprecated false in
/-- **One admissible world's answer to the original request is its own choice's answer on the
T-view** (capped reach, explicit variable set). -/
theorem rAnswer_eq_ansAtT (hc : ClassT S I r sh h) (σ : SlotInterp) (hσ : ExtendsAt σ S I)
    {W : World} (hW : Admissible I W) (m : Nat)
    (hg : ∀ e ∈ es2T I sh, (e.gate.Holds W ↔ cgEval m (cgT I sh e.gate) = true)) :
    rAnswerOf σ I r W = ansAtT I sh (W.ref sh.x) (W.ref sh.y) m := by
  obtain ⟨hp, ha, hds, hb, hl⟩ := shapeOf_spec hc.shape
  have hpre : rsem σ I W I.laws [] r.presup ↔ presupOK sh (W.ref sh.x) (W.ref sh.y) = true := by
    rw [hp, rsem, presupAtoms_sem I W I.laws [] sh.φ sh.ds ha]
    exact presupOK_iff hds
  have hbody : rsem σ I W I.laws [] r.body ↔ routeOptT I sh (W.ref sh.x) (W.ref sh.y) m = true := by
    rw [hb, rsem]
    simp only [List.map_cons, List.map_nil, Tm.eval]
    rw [hσ _ _ hl W]
    show LinkSem sh.edges sh.ℓ sh.dm I W sh.x sh.y ↔ _
    rw [linkSem_iff_routeG_cap hW hc.rank1 hc.rank2 m (cgT I sh) hg]
    unfold routeOptT routeT
    cases hx : W.ref sh.x <;> cases hy : W.ref sh.y <;> simp
  unfold rAnswerOf ansAtT
  by_cases h1 : presupOK sh (W.ref sh.x) (W.ref sh.y) = true
  · rw [if_pos (hpre.mpr h1), if_pos h1]
    by_cases h2 : routeOptT I sh (W.ref sh.x) (W.ref sh.y) m = true
    · rw [if_pos (hbody.mpr h2), if_pos h2]
    · rw [if_neg (fun h' => h2 (hbody.mp h')), if_neg h2]
  · rw [if_neg (fun h' => h1 (hpre.mp h')), if_neg h1]

/-- **The possible answers of the original request**, as finite choices over the T-view. -/
theorem possible_iffT (hc : ClassT S I r sh h) (σ : SlotInterp) (hσ : ExtendsAt σ S I) (a : Ans) :
    RPossible σ I r a ↔
      Feasible I (known I) ∧ ∃ rx ∈ allowed I (known I) sh.x, ∃ ry ∈ allowed I (known I) sh.y,
        (sh.x = sh.y → rx = ry) ∧ ∃ m, m < 2 ^ (UT I sh).length ∧ ansAtT I sh rx ry m = a := by
  constructor
  · rintro ⟨W, hW, hans⟩
    refine ⟨feasible_of_world hW, W.ref sh.x, ref_mem_allowed hW _, W.ref sh.y,
      ref_mem_allowed hW _, fun e => by rw [e], maskW (UT I sh) W, maskW_lt _ _, ?_⟩
    rw [← rAnswer_eq_ansAtT hc σ hσ hW _ (agree_worldT hc.fixed hW), hans]
  · rintro ⟨hF, rx, hx, ry, hy, hxy, m, _, hans⟩
    set W := mkWorld I (known I) (settledList I (known I)) (UT I sh) sh.x sh.y rx ry m
    have hW : Admissible I W := mkWorld_admissible hc.cons hF hc.iso UT_fbs hx hy hxy
    refine ⟨W, hW, ?_⟩
    rw [rAnswer_eq_ansAtT hc σ hσ hW m (agree_mkT hc.fixed hF hx hy hxy m)]
    rw [mkWorld_ref_x, mkWorld_ref_y hxy]
    exact hans

end Answer

/-! ### The two direct plans on the T-view -/

section Plans
variable (I : Input) (sh : Shape)

def yesTestT : DPlan → Option Nat × Option Nat → Bool
  | .valuation, c => anyNat (fun m => routeOptT I sh c.1 c.2 m) (2 ^ (UT I sh).length)
  | .extremes, c => routeOptT I sh c.1 c.2 (maskTop (occT I sh) (UT I sh).length)

def noTestT : DPlan → Option Nat × Option Nat → Bool
  | .valuation, c => anyNat (fun m => !routeOptT I sh c.1 c.2 m) (2 ^ (UT I sh).length)
  | .extremes, c => !routeOptT I sh c.1 c.2 (maskBot (occT I sh) (UT I sh).length)

/-- **The direct evaluator on the T-view.** -/
def evalPossT (p : DPlan) (feas : Bool) : Poss :=
  if feas then
    ⟨(choices I sh).any (fun c => presupOK sh c.1 c.2 && yesTestT I sh p c),
     (choices I sh).any (fun c => presupOK sh c.1 c.2 && noTestT I sh p c),
     (choices I sh).any (fun c => !presupOK sh c.1 c.2)⟩
  else ⟨false, false, false⟩

/-- Applicability of a plan on the T-view. -/
def DPlan.OKT : DPlan → Prop
  | .valuation => True
  | .extremes => Unate (occT I sh)

end Plans

section Extremes
variable {I : Input} {sh : Shape}

theorem occT_lt : ∀ o ∈ occT I sh, o.1 < (UT I sh).length := by
  intro o ho
  unfold occT at ho
  obtain ⟨p, hp, ho⟩ := List.mem_flatMap.mp ho
  unfold cesT at hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact compile_occ_lt _ _ _ e.gate (fun a d v hat b hb hst => mem_UT he hat hb hst) true o ho

theorem routeT_mono {m m' : Nat} (hle : MaskLE (occT I sh) m m') {b c : Nat}
    (h : routeT I sh b c m = true) : routeT I sh b c m' = true := by
  unfold routeT routeGCap at h ⊢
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

theorem routeOptT_mono {m m' : Nat} (hle : MaskLE (occT I sh) m m') {rx ry : Option Nat}
    (h : routeOptT I sh rx ry m = true) : routeOptT I sh rx ry m' = true := by
  unfold routeOptT at h ⊢
  cases rx <;> cases ry <;> simp_all [routeT_mono hle]

theorem extremesT_yes (hu : Unate (occT I sh)) (rx ry : Option Nat) :
    (∃ m, m < 2 ^ (UT I sh).length ∧ routeOptT I sh rx ry m = true) ↔
      routeOptT I sh rx ry (maskTop (occT I sh) (UT I sh).length) = true :=
  ⟨fun ⟨m, _, hm⟩ => routeOptT_mono (maskLE_top hu occT_lt m) hm,
   fun h => ⟨_, maskOfFn_lt _ _, h⟩⟩

theorem extremesT_no (hu : Unate (occT I sh)) (rx ry : Option Nat) :
    (∃ m, m < 2 ^ (UT I sh).length ∧ routeOptT I sh rx ry m = false) ↔
      routeOptT I sh rx ry (maskBot (occT I sh) (UT I sh).length) = false := by
  constructor
  · rintro ⟨m, _, hm⟩
    cases e : routeOptT I sh rx ry (maskBot (occT I sh) (UT I sh).length)
    · rfl
    · have := routeOptT_mono (maskLE_bot hu occT_lt m) e; rw [hm] at this; cases this
  · intro h; exact ⟨_, maskOfFn_lt _ _, h⟩

end Extremes

open Classical in
/-- **Exactness of the direct evaluator on the T-view**: for every applicable plan, the verdict
is the semantic answer of the original request. -/
theorem evalPossT_correct {S : Catalogue} {I : Input} {r : Request} {sh : Shape} {h : Array Nat}
    (hc : ClassT S I r sh h) (p : DPlan) (hp : DPlan.OKT I sh p) (feas : Bool)
    (hfeas : feas = true ↔ Feasible I (known I)) (σ : SlotInterp) (hσ : ExtendsAt σ S I) :
    Verdict.ofPoss (evalPossT I sh p feas) = rSemanticAnswer σ I r := by
  unfold rSemanticAnswer
  congr 1
  have key : ∀ a, RPossible σ I r a ↔ feas = true ∧ ∃ c ∈ choices I sh, ∃ m,
      m < 2 ^ (UT I sh).length ∧ ansAtT I sh c.1 c.2 m = a := by
    intro a
    rw [possible_iffT hc σ hσ a, hfeas]
    constructor
    · rintro ⟨hF, rx, hx, ry, hy, hxy, m, hm, ha⟩
      exact ⟨hF, (rx, ry), (mem_choices _).mpr ⟨hx, hy, hxy⟩, m, hm, ha⟩
    · rintro ⟨hF, c, hc', m, hm, ha⟩
      obtain ⟨hx, hy, hxy⟩ := (mem_choices c).mp hc'
      exact ⟨hF, c.1, hx, c.2, hy, hxy, m, hm, ha⟩
  have hyes : ∀ c : Option Nat × Option Nat, (yesTestT I sh p c = true ↔
      ∃ m, m < 2 ^ (UT I sh).length ∧ routeOptT I sh c.1 c.2 m = true) := by
    intro c
    cases p with
    | valuation => simp only [yesTestT]; rw [anyNat_iff]
    | extremes => simp only [yesTestT]; exact (extremesT_yes hp c.1 c.2).symm
  have hno : ∀ c : Option Nat × Option Nat, (noTestT I sh p c = true ↔
      ∃ m, m < 2 ^ (UT I sh).length ∧ routeOptT I sh c.1 c.2 m = false) := by
    intro c
    cases p with
    | valuation => simp only [noTestT]; rw [anyNat_iff]; simp
    | extremes => simp only [noTestT, Bool.not_eq_true']; exact (extremesT_no hp c.1 c.2).symm
  have hpos : 0 < 2 ^ (UT I sh).length := Nat.two_pow_pos _
  unfold evalPossT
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
        exact ⟨c, hc', m, hm, by simp [ansAtT, h1, hr]⟩
      · rintro ⟨c, hc', m, hm, ha⟩
        unfold ansAtT at ha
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
        exact ⟨c, hc', m, hm, by simp [ansAtT, h1, hr]⟩
      · rintro ⟨c, hc', m, hm, ha⟩
        unfold ansAtT at ha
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
        exact ⟨c, hc', 0, hpos, by simp [ansAtT, h1]⟩
      · rintro ⟨c, hc', m, _, ha⟩
        unfold ansAtT at ha
        split at ha
        · split at ha <;> cases ha
        · rename_i h1; exact ⟨c, hc', by simpa using h1⟩

/-! ## 2. The route bound, clamped

`T` depends on `ℓ` only through comparisons of distance sums `a + 1 + b` with `a, b ≤ n`, and
capped reach depends on `ℓ` only through `min ℓ n`.  Clamping `ℓ` to `2n + 1` therefore changes
neither the view nor the route.  After the clamp, every arithmetic operation on the bound acts on
a value `≤ 2n + 1` (word range): the raw numeral is only compared once with `2n + 1`. -/

/-- The clamped route bound. -/
def clampL (n ℓ : Nat) : Nat := min ℓ (2 * n + 1)

theorem min_clampL (n ℓ : Nat) : min (clampL n ℓ) n = min ℓ n := by unfold clampL; omega

theorem okDist_clamp (ℓ n : Nat) (x y : Option Nat) (hx : ∀ a, x = some a → a ≤ n)
    (hy : ∀ b, y = some b → b ≤ n) : okDist (clampL n ℓ) x y = okDist ℓ x y := by
  cases x with
  | none => simp [okDist_none_left]
  | some a =>
    cases y with
    | none => simp [okDist_none_right]
    | some b =>
      have ha := hx a rfl
      have hb := hy b rfl
      apply Bool.eq_iff_iff.mpr
      rw [okDist_iff, okDist_iff]
      unfold clampL
      omega

/-- **Clamping is representation-preserving for `T`** (list equality). -/
theorem tcone_clamp (n : Nat) (es : List GEdge) (S T : List (Fin n)) (ℓ : Nat) :
    tcone n es S T (clampL n ℓ) = tcone n es S T ℓ := by
  unfold tcone
  apply List.filter_congr
  intro e _
  unfold tPred
  rcases hu : toFin? n e.src with _ | u <;> rcases hv : toFin? n e.dst with _ | v
  · rfl
  · rfl
  · rfl
  · exact okDist_clamp ℓ n _ _ (fun a h => dFwd_le_n h) (fun b h => dBack_le_n h)

theorem es2T_clamp (I : Input) (sh : Shape) :
    tcone I.org.n (es1 I sh) (regList I sh sh.x) (regList I sh sh.y) (clampL I.org.n sh.ℓ) =
      es2T I sh :=
  tcone_clamp _ _ _ _ _

/-! ## 3. The counted preparation on the T-view

`prepT` is `Ops.prepC` with three differences:

* the cone stage is the combined cone in model P, `tconeP` (same list as `tconeC`, `tconeP_val`;
  derived count, `tconeP_work_le`), on the clamped bound (one comparison
  charged for the clamp);
* the `Isolated` test binds the candidate list of the second description **outside** the inner
  scan (`isoBH`, value-identical to `isoB`); under call-by-value without that binding the
  inner list is rebuilt per candidate and the charge `isoW` of `Ops` would not cover it
  (by inspection);
* the feasibility test also charges the `nDesc + 1` cells of the materialised `List.range`.

Everything else is the code of `Ops.prepC` with its charges. -/

section PrepTDefs
variable (I : Input) (T : Array (List (Option Nat)))

/-- The `Isolated` test with the inner candidate list bound once per pair (value-identical to
`Ops.isoB`). -/
def isoBH (K : List Lit) (ld fbs : List Nat) : Bool :=
  K.all (fun l => !isFreeLitT I T ld l.d ||
    (let c := cbT I T l.d
     c.all (fun b => !fbs.contains b) &&
     K.all (fun l' => !isFreeLitT I T ld l'.d || l'.d == l.d ||
       (let c' := cbT I T l'.d
        c.all (fun b => !c'.contains b)))))

end PrepTDefs

/-- **The counted preparation on the T-view.** -/
def prepT (I : Input) (sh : Shape) (CT : Nat) (t : Tab) (ps : List (Nat × Nat))
    (T : Array (List (Option Nat))) : Costed Ready :=
  let n := I.org.n
  let lc0 : Costed Nat := ⟨clampL n sh.ℓ, 1⟩
  let hg := rankC n ps
  let rk := rankOKC n ps hg.val
  let lc := anyC (fun c => let r := litConjC c; ⟨!r.val, r.work⟩) I.constraints
  let K := knownC I
  let e0 := edgesOfC n t sh.dm sh.edges
  let e1 := ctxEdgesC K.val e0.val
  let cbx : Costed (List Nat) := ⟨cbT I T sh.x, (candOfT I T sh.x).length + 2⟩
  let cby : Costed (List Nat) := ⟨cbT I T sh.y, (candOfT I T sh.y).length + 2⟩
  let rx := mapC (regEntryC n t ps sh.dm) cbx.val
  let ry := mapC (regEntryC n t ps sh.dm) cby.val
  let Sx := unionC n (rx.val.map Prod.snd)
  let Ty := unionC n (ry.val.map Prod.snd)
  let e2 := tconeP n e1.val Sx.val Ty.val lc0.val
  let gW := (e2.val.map (fun e => e.gate.gsize * e.gate.gsize + e.gate.gsize + 1)).sum + 1
  let fx : Costed Bool := ⟨e2.val.all (fun e => e.gate.descs.all (fun d => (fbT I T d).isSome)), gW⟩
  let gd : Costed (List Nat) := ⟨e2.val.flatMap (fun e => e.gate.descs), gW⟩
  let ld : Costed (List Nat) := ⟨K.val.map Lit.d, K.val.length + 1⟩
  let sl : Costed (List ((Nat × Nat) × Bool)) := ⟨settledT I T K.val, K.val.length + 1⟩
  let slok : Costed Bool := ⟨slOKB sl.val, sl.val.length * (sl.val.length + 1) + 1⟩
  let fbs : Costed (List Nat) := ⟨(ld.val ++ gd.val).filterMap (fbT I T), ld.val.length + gd.val.length + 2⟩
  let isoW := K.val.length * ((ld.val.length + 3) + (CT + 3) * (fbs.val.length + 2) +
    K.val.length * ((ld.val.length + 3) + (CT + 3) * (CT + 4))) + 1
  let iso : Costed Bool := ⟨isoBH I T K.val ld.val fbs.val, isoW⟩
  let alW := (ld.val.length + 3) + (CT + 3) * (K.val.length * (K.val.length + 1) + 2)
  let ax : Costed (List (Option Nat)) := ⟨allowedT I T K.val ld.val sh.x, alW⟩
  let ay : Costed (List (Option Nat)) := ⟨allowedT I T K.val ld.val sh.y, alW⟩
  let fe : Costed Bool := ⟨feasB I T K.val ld.val slok.val,
    (I.nDesc + ld.val.length) * (alW + 2) + 2 + (I.nDesc + 1)⟩
  let vs : Costed (List (Nat × Nat)) := ⟨e2.val.flatMap (fun e => gateVarsT I T sl.val e.gate),
    (e2.val.map (fun e => e.gate.gsize * (sl.val.length + 3) + e.gate.gsize * e.gate.gsize + 1)).sum + 1⟩
  let U : Costed (List (Nat × Nat)) := ⟨nub vs.val, vs.val.length * (2 * vs.val.length + 2) + 1⟩
  let cs := mapC (fun e => let c := compileC (fbT I T) sl.val U.val e.gate; ⟨(e, c.val), c.work⟩) e2.val
  let oc : Costed (List (Nat × Bool)) := ⟨cs.val.flatMap (fun p => cgOcc true p.2),
    (cs.val.map (fun p => p.2.size * p.2.size + p.2.size + 1)).sum + 1⟩
  let un := unateC oc.val
  let cm : Costed Nat := ⟨(maxC (fun p => p.2.size) cs.val).val, (cs.val.map (fun p => p.2.size)).sum + cs.val.length + 1⟩
  let ch : Costed (List (Option Nat × Option Nat)) :=
    ⟨choicesT sh ax.val ay.val, ax.val.length * (ay.val.length + 1) + 1⟩
  ⟨{ hgt := hg.val, K := K.val, es0 := e0.val, es1 := e1.val, cbx := cbx.val, cby := cby.val,
     regs := rx.val ++ ry.val, Sx := Sx.val, Ty := Ty.val, es2 := e2.val, gds := gd.val,
     ld := ld.val, SL := sl.val, fbs := fbs.val, U := U.val, ces := cs.val, occ := oc.val,
     cgM := cm.val, ax := ax.val, ay := ay.val, chs := ch.val, consOK := !lc.val, rankOK := rk.val,
     fixOK := fx.val, isoOK := iso.val, feas := fe.val, unate := un.val },
   lc0.work + hg.work + rk.work + lc.work + K.work + e0.work + e1.work + cbx.work + cby.work + rx.work +
     ry.work + Sx.work + Ty.work + e2.work + fx.work + gd.work + ld.work + sl.work + slok.work +
     fbs.work + iso.work + ax.work + ay.work + fe.work + vs.work + U.work + cs.work + oc.work +
     un.work + cm.work + ch.work +
     ((rx.val.length + 1) + (ry.val.length + 1) + (rx.val.length + 1) + (ld.val.length + 1) +
       (ax.val.length * ay.val.length + 1))⟩

section PrepTVal
variable (I : Input) (sh : Shape) (CT : Nat)

/-- The T-preparation on the tabulated input. -/
abbrev rdTOf : Ready := (prepT I sh CT (tabC I.org).val (subPairs I.org) I.cands.toArray).val

theorem rdT_K : (rdTOf I sh CT).K = known I := by simp [rdTOf, prepT, knownC_val]

theorem rdT_es1 : (rdTOf I sh CT).es1 = es1 I sh := by
  simp only [rdTOf, prepT, ctxEdgesC_val, edgesOfC_val, knownC_val, es1]

theorem rdT_regs : (rdTOf I sh CT).regs =
    (Cascade.Input.bearers I sh.x).map (fun b => (b, Reg I sh b)) ++ (Cascade.Input.bearers I sh.y).map (fun b => (b, Reg I sh b)) := by
  simp only [rdTOf, prepT, mapC_val, cbT_eq, regEntry_val]

theorem rdT_Sx_get (s : Nat) : bget (rdTOf I sh CT).Sx s = true ↔ ∃ a ∈ regList I sh sh.x, a.val = s := by
  have h := union_regs_get I sh sh.x s
  have e : (rdTOf I sh CT).Sx = (unionC I.org.n
      (((Cascade.Input.bearers I sh.x).map (fun b => (b, Reg I sh b))).map Prod.snd)).val := by
    show (unionC I.org.n ((mapC (regEntryC I.org.n (tabC I.org).val (subPairs I.org) sh.dm)
      (cbT I I.cands.toArray sh.x)).val.map Prod.snd)).val = _
    rw [mapC_val, cbT_eq]; rfl
  rw [e]; exact h

theorem rdT_Ty_get (s : Nat) : bget (rdTOf I sh CT).Ty s = true ↔ ∃ a ∈ regList I sh sh.y, a.val = s := by
  have h := union_regs_get I sh sh.y s
  have e : (rdTOf I sh CT).Ty = (unionC I.org.n
      (((Cascade.Input.bearers I sh.y).map (fun b => (b, Reg I sh b))).map Prod.snd)).val := by
    show (unionC I.org.n ((mapC (regEntryC I.org.n (tabC I.org).val (subPairs I.org) sh.dm)
      (cbT I I.cands.toArray sh.y)).val.map Prod.snd)).val = _
    rw [mapC_val, cbT_eq]; rfl
  rw [e]; exact h

theorem rdT_Sx_size : (rdTOf I sh CT).Sx.size = I.org.n := unionC_size _ _
theorem rdT_Ty_size : (rdTOf I sh CT).Ty.size = I.org.n := unionC_size _ _

theorem rdT_es2_def : (rdTOf I sh CT).es2 =
    (tconeC I.org.n (rdTOf I sh CT).es1 (rdTOf I sh CT).Sx (rdTOf I sh CT).Ty
      (clampL I.org.n sh.ℓ)).val := tconeP_val _ _ _ _ _

/-- **The counted T-preparation computes the semantic T-view** (list equality, through
`tconeP_val`, the bridge `tconeC_eq` and the clamp). -/
theorem rdT_es2 : (rdTOf I sh CT).es2 = es2T I sh := by
  rw [rdT_es2_def, tconeC_eq _ (regList I sh sh.x) (regList I sh sh.y) _ _ _
    ⟨rdT_Sx_size I sh CT, rdT_Sx_get I sh CT⟩ ⟨rdT_Ty_size I sh CT, rdT_Ty_get I sh CT⟩, rdT_es1]
  exact es2T_clamp I sh

theorem rdT_gds : (rdTOf I sh CT).gds = gdsT I sh := by
  show (rdTOf I sh CT).es2.flatMap (fun e => e.gate.descs) = _
  rw [rdT_es2]; rfl

theorem rdT_ld : (rdTOf I sh CT).ld = litDs (known I) := by
  show (knownC I).val.map Lit.d = _; rw [knownC_val]; rfl

theorem rdT_SL : (rdTOf I sh CT).SL = SLof I := by
  show settledT I I.cands.toArray (knownC I).val = _; rw [knownC_val, settledT_eq]; rfl

theorem rdT_U : (rdTOf I sh CT).U = UT I sh := by
  show nub ((rdTOf I sh CT).es2.flatMap (fun e => gateVarsT I I.cands.toArray (rdTOf I sh CT).SL e.gate)) = _
  rw [rdT_es2, rdT_SL]
  unfold UT
  congr 1
  apply List.flatMap_congr
  intro e _
  exact gateVarsT_eq I e.gate

theorem rdT_ces : (rdTOf I sh CT).ces = cesT I sh := by
  have e : (rdTOf I sh CT).ces = (rdTOf I sh CT).es2.map
      (fun e => (e, compile (fbT I I.cands.toArray) (rdTOf I sh CT).SL (rdTOf I sh CT).U e.gate)) := by
    show (mapC _ _).val = _
    rw [mapC_val]; rfl
  rw [e, rdT_es2, rdT_SL, rdT_U, fbT_fun]; rfl

theorem rdT_occ : (rdTOf I sh CT).occ = occT I sh := by
  show (rdTOf I sh CT).ces.flatMap (fun p => cgOcc true p.2) = _
  rw [rdT_ces]; rfl

theorem rdT_ax : (rdTOf I sh CT).ax = allowed I (known I) sh.x := by
  show allowedT I I.cands.toArray (knownC I).val ((knownC I).val.map Lit.d) sh.x = _
  rw [knownC_val, allowedT_eq]

theorem rdT_ay : (rdTOf I sh CT).ay = allowed I (known I) sh.y := by
  show allowedT I I.cands.toArray (knownC I).val ((knownC I).val.map Lit.d) sh.y = _
  rw [knownC_val, allowedT_eq]

theorem rdT_chs : (rdTOf I sh CT).chs = choices I sh := by
  show choicesT sh (rdTOf I sh CT).ax (rdTOf I sh CT).ay = _
  rw [rdT_ax, rdT_ay]; rfl

theorem rdT_fbs : (rdTOf I sh CT).fbs = FBS I (known I) (gdsT I sh) := by
  show ((rdTOf I sh CT).ld ++ (rdTOf I sh CT).gds).filterMap (fbT I I.cands.toArray) = _
  rw [rdT_ld, rdT_gds, fbT_fun]; rfl

theorem rdT_feas : (rdTOf I sh CT).feas = true ↔ Feasible I (known I) := by
  show feasB I I.cands.toArray (knownC I).val ((knownC I).val.map Lit.d)
    (slOKB (settledT I I.cands.toArray (knownC I).val)) = true ↔ _
  rw [knownC_val, settledT_eq]
  simp only [feasB, allowedT_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, slOKB_iff, Ops.Feasible, litDs]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem rdT_unate (h : (rdTOf I sh CT).unate = true) : Unate (occT I sh) := by
  rw [← rdT_occ I sh CT]
  exact unateC_sound h

theorem rdT_consOK : (rdTOf I sh CT).consOK = true → ∀ c ∈ I.constraints, litConj c = true := by
  intro h c hc
  change (!(anyC (fun c => (⟨!(litConjC c).val, (litConjC c).work⟩ : Costed Bool)) I.constraints).val) = true at h
  simp only [Bool.not_eq_true', anyC_val, List.any_eq_false, Bool.not_eq_true] at h
  have := h c hc
  simpa [litConjC_val] using this

theorem rdT_fixOK : (rdTOf I sh CT).fixOK = true →
    ∀ e ∈ es2T I sh, ∀ d ∈ e.gate.descs, (fb I d).isSome = true := by
  intro h
  change (rdTOf I sh CT).es2.all (fun e => e.gate.descs.all (fun d => (fbT I I.cands.toArray d).isSome)) = true at h
  rw [rdT_es2, fbT_fun] at h
  simp only [List.all_eq_true] at h
  exact h

theorem rdT_isoOK : (rdTOf I sh CT).isoOK = true → Isolated I (known I) (gdsT I sh) := by
  intro hi
  change isoB I I.cands.toArray (rdTOf I sh CT).K (rdTOf I sh CT).ld (rdTOf I sh CT).fbs = true at hi
  rw [rdT_K, rdT_ld, rdT_fbs] at hi
  simp only [isoB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    beq_iff_eq] at hi
  intro d hd
  have hdm : d ∈ litDs (known I) := by
    simp only [isFreeLit, Bool.and_eq_true, List.contains_iff_mem] at hd; exact hd.2
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hdm
  have hfl : isFreeLitT I I.cands.toArray (litDs (known I)) l.d = true := by
    unfold litDs; rw [isFreeLitT_eq]; exact hd
  rcases hi l hl with h0 | ⟨hA, hB⟩
  · rw [hfl] at h0; cases h0
  · refine ⟨fun b hb hbF => ?_, fun d' hd' hne b hb hb' => ?_⟩
    · have := hA b (by rw [cbT_eq]; exact hb)
      exact absurd hbF (by simpa [List.contains_iff_mem] using this)
    · have hdm' : d' ∈ litDs (known I) := by
        simp only [isFreeLit, Bool.and_eq_true, List.contains_iff_mem] at hd'; exact hd'.2
      obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hdm'
      have hfl' : isFreeLitT I I.cands.toArray (litDs (known I)) l'.d = true := by
        unfold litDs; rw [isFreeLitT_eq]; exact hd'
      rcases hB l' hl' with (h0 | h0) | h0
      · rw [hfl'] at h0; cases h0
      · exact hne h0
      · have := h0 b (by rw [cbT_eq]; exact hb)
        exact absurd hb' (by simpa [List.contains_iff_mem, cbT_eq] using this)

theorem rdT_rankOK : (rdTOf I sh CT).rankOK = true →
    (∀ p ∈ subPairs I.org, (rdTOf I sh CT).hgt.getD p.2 0 < (rdTOf I sh CT).hgt.getD p.1 0) ∧
    (∀ a, a < I.org.n → (rdTOf I sh CT).hgt.getD a 0 ≤ I.org.n) := rankOKC_sound

/-- **Class soundness on the T-view.** -/
theorem classBT_sound {S : Catalogue} {r : Request} (hsh : shapeOf S r = some sh)
    (h : classB (rdTOf I sh CT) = true) : ClassT S I r sh (rdTOf I sh CT).hgt := by
  simp only [classB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hc, hr⟩, hf⟩, hi⟩ := h
  exact ⟨hsh, rdT_consOK I sh CT hc, (rdT_rankOK I sh CT hr).1, (rdT_rankOK I sh CT hr).2,
    rdT_fixOK I sh CT hf, rdT_isoOK I sh CT hi⟩

end PrepTVal

/-! ## 4. Solving with capped reach

The solver `Ops.solveC` runs `routeC` with the bound of the shape it is given.  It is applied
unchanged to the shape whose bound is `min (clampL n ℓ) n = min ℓ n` (`shR`): each route
evaluation then runs at most `n` reach rounds. -/

/-- The shape handed to the solver: reach bound `min (clampL n ℓ) n`. -/
def shR (n : Nat) (sh : Shape) : Shape := { sh with ℓ := min (clampL n sh.ℓ) n }

section SolveTVal
variable (I : Input) (sh : Shape) (CT : Nat)

theorem regOfT_val {b : Nat} (hb : b ∈ Cascade.Input.bearers I sh.x ∨ b ∈ Cascade.Input.bearers I sh.y) :
    (regOfC (rdTOf I sh CT).regs b).val = Reg I sh b := by
  rw [rdT_regs]
  simp only [regOfC, findC_val, val_mk]
  set L := (Cascade.Input.bearers I sh.x).map (fun b => (b, Reg I sh b)) ++ (Cascade.Input.bearers I sh.y).map (fun b => (b, Reg I sh b))
  cases hf : L.find? (fun p => p.1 == b) with
  | none =>
    rw [List.find?_eq_none] at hf
    exfalso
    have hm : (b, Reg I sh b) ∈ L := by
      rcases hb with hb | hb
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
    exact absurd (by simp) (hf _ hm)
  | some p =>
    simp only [Option.map_some, Option.getD_some]
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp only [beq_iff_eq] at h2
    simp only [L, List.mem_append, List.mem_map] at h1
    rcases h1 with ⟨b', _, rfl⟩ | ⟨b', _, rfl⟩ <;> simp only at h2 <;> subst h2 <;> rfl

theorem routeCT_val {b c : Nat} (hb : b ∈ Cascade.Input.bearers I sh.x ∨ b ∈ Cascade.Input.bearers I sh.y) (hc : c ∈ Cascade.Input.bearers I sh.x ∨ c ∈ Cascade.Input.bearers I sh.y)
    (m : Nat) : (routeC I.org.n (shR I.org.n sh).ℓ (rdTOf I sh CT).ces (rdTOf I sh CT).regs b c m).val =
      routeT I sh b c m := by
  simp only [routeC, val_mk, regOfT_val I sh CT hb, regOfT_val I sh CT hc, rdT_ces, shR, min_clampL]
  rfl

theorem routeOptCT_val {rx ry : Option Nat} (hx : rx ∈ allowed I (known I) sh.x)
    (hy : ry ∈ allowed I (known I) sh.y) (m : Nat) :
    (routeOptC I.org.n (shR I.org.n sh).ℓ (rdTOf I sh CT).ces (rdTOf I sh CT).regs rx ry m).val =
      routeOptT I sh rx ry m := by
  cases rx with
  | none => cases ry <;> rfl
  | some b =>
    cases ry with
    | none => rfl
    | some c =>
      have hb : b ∈ Cascade.Input.bearers I sh.x := by
        simp only [Cascade.Input.bearers, List.mem_filterMap, id_eq]; exact ⟨some b, allowed_sub hx, rfl⟩
      have hc : c ∈ Cascade.Input.bearers I sh.y := by
        simp only [Cascade.Input.bearers, List.mem_filterMap, id_eq]; exact ⟨some c, allowed_sub hy, rfl⟩
      exact routeCT_val I sh CT (Or.inl hb) (Or.inr hc) m

/-- **The counted solver `Ops.solveC` on the T-preparation computes the T-evaluator.** -/
theorem solveCT_val (p : DPlan) :
    (solveC (shR I.org.n sh) (rdTOf I sh CT) I.org.n p (maskTop (occT I sh) (UT I sh).length)
      (maskBot (occT I sh) (UT I sh).length)).val = evalPossT I sh p (rdTOf I sh CT).feas := by
  unfold solveC evalPossT
  split
  · rename_i hf
    simp only [hf, ite_true, val_mk]
    rw [rdT_chs, rdT_U]
    have hmem : ∀ c ∈ choices I sh, c.1 ∈ allowed I (known I) sh.x ∧ c.2 ∈ allowed I (known I) sh.y :=
      fun c hc => ⟨((mem_choices c).mp hc).1, ((mem_choices c).mp hc).2.1⟩
    have hds : (shR I.org.n sh).ds = sh.ds := rfl
    congr 1
    · refine anyC_congr _ _ _ (fun c hc => ?_)
      obtain ⟨hx, hy⟩ := hmem c hc
      simp only [presupC, val_mk]
      by_cases hp : presupOK sh c.1 c.2 = true
      · have hp' : presupOK (shR I.org.n sh) c.1 c.2 = true := hp
        simp only [hp, hp', ↓reduceIte, val_mk, Bool.true_and]
        cases p with
        | valuation =>
          simp only [yesC, yesTestT, anyNat]
          exact anyNatC_congr _ _ (fun m => by simp [routeOptCT_val I sh CT hx hy m]) _
        | extremes => exact routeOptCT_val I sh CT hx hy _
      · have hp0 : presupOK sh c.1 c.2 = false := by simpa using hp
        have hp' : presupOK (shR I.org.n sh) c.1 c.2 = false := hp0
        simp [hp0, hp']
    · refine anyC_congr _ _ _ (fun c hc => ?_)
      obtain ⟨hx, hy⟩ := hmem c hc
      simp only [presupC, val_mk]
      by_cases hp : presupOK sh c.1 c.2 = true
      · have hp' : presupOK (shR I.org.n sh) c.1 c.2 = true := hp
        simp only [hp, hp', ↓reduceIte, val_mk, Bool.true_and]
        cases p with
        | valuation =>
          simp only [noC, noTestT, anyNat]
          exact anyNatC_congr _ _ (fun m => by simp [routeOptCT_val I sh CT hx hy m]) _
        | extremes => simp [noC, noTestT, routeOptCT_val I sh CT hx hy]
      · have hp0 : presupOK sh c.1 c.2 = false := by simpa using hp
        have hp' : presupOK (shR I.org.n sh) c.1 c.2 = false := hp0
        simp [hp0, hp']
    · refine anyC_congr _ _ _ (fun c _ => ?_)
      simp only [presupC, val_mk]
      rfl
  · rename_i hf
    simp only [Bool.not_eq_true] at hf
    simp [hf]

end SolveTVal

/-! ## 5. Organization admission

The organization validity check of the preparation route is `Input.checkWF`, whose organization
part `Org.wellFormed` is `acyclicCheck && disjointSource && atomic disjointness`.  As *defined*, both
`acyclicCheck` (`rankF`) and `disjointSource` (`desc = descF n`) unroll the containment DAG
without sharing, so evaluating the definition can take time exponential in the depth of a DAG
with shared subblobs.

Here the **same Booleans** are computed by polynomial dynamic programmes over the tabulated
organization (`heightsC`: `rankF` round by round; `descC`: descendant bitmaps round by round),
and the remaining conjuncts are computed directly.  `wfC_val` proves the counted check **equal**
to `Input.checkWF`.

**Counts.**  Every loop of this section is written in the primitive model P of `Combined.CostP`
(list steps, loop steps, array reads and writes, word operations, allocation), so its `work` is a
*derived* count and each `*_work_le` is a theorem about it.  The inputs are the tables, not the
closures: atomic flags and member lists from `Ops.tabC` (the value reference `atomB` reads
`O.μ y` once per member of `x`; `atomC` reads `x`'s list once per `x` and `y`'s once per pair),
component labels from `compTabC` (the value reference `disjB` calls `H.sub` and `H.comp` inside
the triple loop; `disjC` reads the label table).  Reading the closures into those two tables is
the only annotated charge (input reading, I1). -/

section OrgAdm
open Combined.CostP

/-- Total number of tabulated children. -/
def subTOf (n : Nat) (t : Tab) : Nat := ((List.range n).map (fun a => (t.sub.getD a []).length)).sum

theorem subTOf_eq (n : Nat) (t : Tab) :
    subTOf n t = ((List.range n).map (fun a => (t.sub[a]?.getD []).length)).sum := by
  simp only [subTOf, Array.getD_eq_getD_getElem?]

/-- One round of the height recurrence `rankF` on the tabulated children. -/
def rankRound (n : Nat) (t : Tab) (prev : Array Nat) : Array Nat :=
  Array.ofFn (n := n) (fun x => (t.sub.getD x.val []).foldr (fun y m => max m (prev.getD y 0 + 1)) 0)

/-- Model P, one blob: a read of its children; per child a list step, a read of the child's
height from the preceding round (`prev`), `+ 1` and `max`; the end of the list. -/
def rankCell (t : Tab) (prev : Array Nat) (x : Nat) : Costed Nat :=
  rdP t.sub x [] >>= fun ch =>
    foldrP (fun y m => rdP prev y 0 >>= fun hy => opP (hy + 1) >>= fun h1 => opP (max m h1)) 0 ch

/-- One round in model P (derived count; allocation `n + 1` plus the cells). -/
def rankRoundC (n : Nat) (t : Tab) (prev : Array Nat) : Costed (Array Nat) :=
  ofFnP n (rankCell t prev)

theorem rankRoundC_val (n : Nat) (t : Tab) (prev : Array Nat) :
    (rankRoundC n t prev).val = rankRound n t prev := by
  simp only [rankRoundC, rankCell, rankRound, ofFnP_val, val_bind, rdP_val, foldrP_val, opP_val,
    Array.getD_eq_getD_getElem?]

theorem rankCell_work_le (t : Tab) (prev : Array Nat) (x : Nat) :
    (rankCell t prev x).work ≤ 4 * (t.sub[x]?.getD []).length + 2 := by
  simp only [rankCell, work_bind, rdP_work, rdP_val]
  have := foldrP_work_le (fun y m => rdP prev y 0 >>= fun hy => opP (hy + 1) >>= fun h1 => opP (max m h1)) 0 3
    (fun a s => by simp) (t.sub[x]?.getD [])
  omega

theorem rankRoundC_work_le (n : Nat) (t : Tab) (prev : Array Nat) :
    (rankRoundC n t prev).work ≤ 3 * n + 1 + 4 * subTOf n t := by
  rw [rankRoundC, ofFnP_work]
  have h1 := sum_range_mono n (fun i => (rankCell t prev i).work)
    (fun i => 4 * (t.sub[i]?.getD []).length + 2) (fun i _ => rankCell_work_le t prev i)
  rw [sum_range_affine] at h1
  rw [subTOf_eq]
  omega

/-- Heights after `n` rounds (allocation of the initial array: `n + 1`, constant initialiser). -/
def heightsC (n : Nat) (t : Tab) : Costed (Array Nat) :=
  let r := iterC (rankRoundC n t) n (Array.replicate n 0)
  ⟨r.val, n + 1 + r.work⟩

theorem getD_ofFn_nat {n : Nat} (f : Fin n → Nat) (x : Fin n) : (Array.ofFn f).getD x.val 0 = f x := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, x.isLt]

theorem rankRound_get (O : Org) (prev : Array Nat) (j : Nat)
    (hp : ∀ y : Fin O.n, prev.getD y.val 0 = O.H.rankF j y) (x : Fin O.n) :
    (rankRound O.n (tabC O).val prev).getD x.val 0 = O.H.rankF (j + 1) x := by
  unfold rankRound
  rw [getD_ofFn_nat, tab_sub, List.foldr_map]
  simp only [FinHigraph.rankF]
  congr 1
  funext y m
  rw [hp y]

theorem iter_rank_get (O : Org) :
    ∀ (k j : Nat) (prev : Array Nat), (∀ y : Fin O.n, prev.getD y.val 0 = O.H.rankF j y) →
      ∀ x : Fin O.n, (iterC (rankRoundC O.n (tabC O).val) k prev).val.getD x.val 0 = O.H.rankF (j + k) x
  | 0, j, prev, hp, x => by rw [iterC_val_zero]; exact hp x
  | k + 1, j, prev, hp, x => by
    rw [iterC_val_succ, rankRoundC_val]
    have := iter_rank_get O k (j + 1) (rankRound O.n (tabC O).val prev)
      (fun y => rankRound_get O prev j hp y) x
    rw [show j + (k + 1) = j + 1 + k by omega]
    exact this

/-- **The counted heights are `rankF n`.** -/
theorem heightsC_get (O : Org) (x : Fin O.n) :
    (heightsC O.n (tabC O).val).val.getD x.val 0 = O.H.rankF O.n x := by
  have := iter_rank_get O O.n 0 (Array.replicate O.n 0)
    (fun y => by simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, y.isLt, FinHigraph.rankF]) x
  show (iterC (rankRoundC O.n (tabC O).val) O.n (Array.replicate O.n 0)).val.getD x.val 0 = _
  simpa using this

theorem heightsC_work_le (n : Nat) (t : Tab) :
    (heightsC n t).work ≤ n + 1 + (n * (3 * n + 1 + 4 * subTOf n t + 1) + 1) := by
  have := iterC_work_le (rankRoundC n t) (3 * n + 1 + 4 * subTOf n t)
    (fun b => rankRoundC_work_le n t b) n (Array.replicate n 0)
  simp only [heightsC, work_mk]
  omega

/-- The rank-certificate test on the tabulated children. -/
def acycB (n : Nat) (t : Tab) (h : Array Nat) : Bool :=
  (List.range n).all (fun x => (t.sub.getD x []).all (fun y => decide (h.getD y 0 < h.getD x 0)))

/-- Model P, one blob: reads of its children and of its height; per child a list step, a read and
a comparison; the end of the list. -/
def acycCell (t : Tab) (h : Array Nat) (x : Nat) : Costed Bool :=
  rdP t.sub x [] >>= fun ch => rdP h x 0 >>= fun hx =>
    allP (fun y => rdP h y 0 >>= fun hy => opP (decide (hy < hx))) ch

/-- The rank-certificate test in model P (an index loop over the blobs). -/
def acycC (n : Nat) (t : Tab) (h : Array Nat) : Costed Bool := natAllP (acycCell t h) n

theorem acycC_val (n : Nat) (t : Tab) (h : Array Nat) : (acycC n t h).val = acycB n t h := by
  simp only [acycC, acycCell, acycB, natAllP_val, val_bind, rdP_val, allP_val, opP_val,
    Array.getD_eq_getD_getElem?]
  rfl

theorem acycCell_work_le (t : Tab) (h : Array Nat) (x : Nat) :
    (acycCell t h x).work ≤ 3 * (t.sub[x]?.getD []).length + 3 := by
  have := allP_work_le (fun y => rdP h y 0 >>= fun hy => opP (decide (hy < h[x]?.getD 0))) 2
    (t.sub[x]?.getD []) (fun a _ => by simp)
  show 1 + (1 + (allP (fun y => rdP h y 0 >>= fun hy => opP (decide (hy < h[x]?.getD 0)))
    (t.sub[x]?.getD [])).work) ≤ _
  omega

theorem acycC_work_le (n : Nat) (t : Tab) (h : Array Nat) :
    (acycC n t h).work ≤ 4 * n + 1 + 3 * subTOf n t := by
  have hc : ∀ i, (acycCell t h i).work ≤ 3 * (t.sub[i]?.getD []).length + 3 := acycCell_work_le t h
  have h1 := natAllP_work_le_sum (acycCell t h) n
  have h2 := sum_range_mono n (fun i => (acycCell t h i).work)
    (fun i => 3 * (t.sub[i]?.getD []).length + 3) (fun i _ => hc i)
  rw [sum_range_affine] at h2
  simp only [acycC]
  rw [subTOf_eq]
  omega

/-- **Equal to `acyclicCheck`.** -/
theorem acycB_eq (O : Org) : acycB O.n (tabC O).val (heightsC O.n (tabC O).val).val = O.H.acyclicCheck := by
  unfold acycB FinHigraph.acyclicCheck
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h x y hy
    have := h x.val x.isLt y.val (by rw [tab_sub]; exact List.mem_map.mpr ⟨y, hy, rfl⟩)
    rwa [heightsC_get O y, heightsC_get O x] at this
  · intro h x hx y hy
    rw [show x = (⟨x, hx⟩ : Fin O.n).val from rfl, tab_sub] at hy
    obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
    rw [heightsC_get O y', heightsC_get O ⟨x, hx⟩]
    exact h ⟨x, hx⟩ y' hy'

/-- One round of the descendant recurrence `descF` on bitmaps. -/
def descStep (n : Nat) (prev : Array BM) (acc : BM) (y : Nat) : BM :=
  (bOrC n (acc.setIfInBounds y true) (prev.getD y #[])).val

def descRound (n : Nat) (t : Tab) (prev : Array BM) : Array BM :=
  Array.ofFn (n := n) (fun x => (t.sub.getD x.val []).foldl (descStep n prev) (Array.replicate n false))

/-- Model P, one blob: a read of its children, an empty bitmap (`n + 1`); per child a list step,
a write, a read of the child's bitmap and a union (`4n + 1`); the end of the list. -/
def descCell (n : Nat) (t : Tab) (prev : Array BM) (x : Nat) : Costed BM :=
  rdP t.sub x [] >>= fun ch => allocP (Array.replicate n false) n >>= fun z =>
    foldlC (fun acc y => wrP acc y >>= fun acc' => rdP prev y #[] >>= fun py => bOrP n acc' py) z ch

def descRoundC (n : Nat) (t : Tab) (prev : Array BM) : Costed (Array BM) := ofFnP n (descCell n t prev)

theorem descRoundC_val (n : Nat) (t : Tab) (prev : Array BM) :
    (descRoundC n t prev).val = descRound n t prev := by
  simp only [descRoundC, descCell, descRound, ofFnP_val, val_bind, rdP_val, allocP_val, foldlC_val,
    wrP_val, bOrP_val, Array.getD_eq_getD_getElem?]
  congr 1
  funext x
  congr 1
  funext s a
  simp only [descStep, Array.getD_eq_getD_getElem?]

theorem descCell_work_le (n : Nat) (t : Tab) (prev : Array BM) (x : Nat) :
    (descCell n t prev x).work ≤ n + 3 + (t.sub[x]?.getD []).length * (4 * n + 4) := by
  have := foldlC_work_le (fun acc y => wrP acc y >>= fun acc' => rdP prev y #[] >>= fun py => bOrP n acc' py)
    (4 * n + 3) (fun b a => by simp only [work_bind, wrP_work, rdP_work, bOrP_work]; omega)
    (Array.replicate n false) (t.sub[x]?.getD [])
  have e : (t.sub[x]?.getD []).length * (4 * n + 3 + 1) = (t.sub[x]?.getD []).length * (4 * n + 4) := rfl
  show 1 + (n + 1 + (foldlC (fun acc y => wrP acc y >>= fun acc' => rdP prev y #[] >>= fun py => bOrP n acc' py)
    (Array.replicate n false) (t.sub[x]?.getD [])).work) ≤ _
  omega

theorem descRoundC_work_le (n : Nat) (t : Tab) (prev : Array BM) :
    (descRoundC n t prev).work ≤ n * (n + 3) + subTOf n t * (4 * n + 4) + n + 1 := by
  rw [descRoundC, ofFnP_work]
  have h1 := sum_range_mono n (fun i => (descCell n t prev i).work)
    (fun i => (4 * n + 4) * (t.sub[i]?.getD []).length + (n + 3)) (fun i _ => by
      have := descCell_work_le n t prev i; rw [Nat.mul_comm] at this; omega)
  rw [sum_range_affine] at h1
  rw [subTOf_eq]
  have : (4 * n + 4) * ((List.range n).map (fun a => (t.sub[a]?.getD []).length)).sum =
      ((List.range n).map (fun a => (t.sub[a]?.getD []).length)).sum * (4 * n + 4) := Nat.mul_comm _ _
  have : (n + 3) * n = n * (n + 3) := Nat.mul_comm _ _
  omega

/-- Descendant bitmaps after `n` rounds (the initial `n × n` array shares one empty row:
allocation `2(n + 1)`). -/
def descC (n : Nat) (t : Tab) : Costed (Array BM) :=
  let r := iterC (descRoundC n t) n (Array.replicate n (Array.replicate n false))
  ⟨r.val, 2 * (n + 1) + r.work⟩

theorem descC_work_le (n : Nat) (t : Tab) :
    (descC n t).work ≤ 2 * (n + 1) + (n * (n * (n + 3) + subTOf n t * (4 * n + 4) + n + 1 + 1) + 1) := by
  have := iterC_work_le (descRoundC n t) (n * (n + 3) + subTOf n t * (4 * n + 4) + n + 1)
    (fun b => descRoundC_work_le n t b) n (Array.replicate n (Array.replicate n false))
  simp only [descC, work_mk]
  omega

theorem descStep_fold (n : Nat) (prev : Array BM) (a : Nat) :
    ∀ (ys : List Nat) (acc : BM), acc.size = n →
      (bget (ys.foldl (descStep n prev) acc) a = true ↔
        a < n ∧ (bget acc a = true ∨ ∃ y ∈ ys, y = a ∨ bget (prev.getD y #[]) a = true)) ∧
      (ys.foldl (descStep n prev) acc).size = n
  | [], acc, hs => by
    simp only [List.foldl_nil, List.not_mem_nil, false_and, exists_false, or_false]
    exact ⟨⟨fun h => ⟨hs ▸ bget_lt h, h⟩, fun h => h.2⟩, hs⟩
  | y :: ys, acc, hs => by
    simp only [List.foldl_cons]
    have hs' : (descStep n prev acc y).size = n := bOrC_size _ _ _
    have ih := descStep_fold n prev a ys (descStep n prev acc y) hs'
    refine ⟨?_, ih.2⟩
    rw [ih.1]
    unfold descStep
    rw [bOrC_get, bget_set]
    simp only [List.mem_cons]
    constructor
    · rintro ⟨ha, ⟨_, (⟨rfl, _⟩ | h) | h⟩ | ⟨y', hy', h⟩⟩
      · exact ⟨ha, Or.inr ⟨y, Or.inl rfl, Or.inl rfl⟩⟩
      · exact ⟨ha, Or.inl h⟩
      · exact ⟨ha, Or.inr ⟨y, Or.inl rfl, Or.inr h⟩⟩
      · exact ⟨ha, Or.inr ⟨y', Or.inr hy', h⟩⟩
    · rintro ⟨ha, h | ⟨y', rfl | hy', h⟩⟩
      · exact ⟨ha, Or.inl ⟨ha, Or.inl (Or.inr h)⟩⟩
      · rcases h with rfl | h
        · exact ⟨ha, Or.inl ⟨ha, Or.inl (Or.inl ⟨rfl, by omega⟩)⟩⟩
        · exact ⟨ha, Or.inl ⟨ha, Or.inr h⟩⟩
      · exact ⟨ha, Or.inr ⟨y', hy', h⟩⟩

theorem getD_ofFn_bm {n : Nat} (f : Fin n → BM) (x : Fin n) : (Array.ofFn f).getD x.val #[] = f x := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, x.isLt]

theorem descRound_get (O : Org) (prev : Array BM) (j : Nat)
    (hp : ∀ y : Fin O.n, ∀ a, bget (prev.getD y.val #[]) a = true ↔ ∃ b ∈ O.H.descF j y, b.val = a)
    (x : Fin O.n) (a : Nat) :
    bget ((descRound O.n (tabC O).val prev).getD x.val #[]) a = true ↔
      ∃ b ∈ O.H.descF (j + 1) x, b.val = a := by
  unfold descRound
  rw [getD_ofFn_bm, tab_sub, (descStep_fold O.n prev a _ _ (by simp)).1, bget_replicate]
  simp only [FinHigraph.descF, Bool.false_eq_true, false_or, List.mem_map, List.mem_append,
    List.mem_flatMap]
  constructor
  · rintro ⟨ha, y, ⟨y', hy', rfl⟩, h⟩
    rcases h with rfl | h
    · exact ⟨y', Or.inl hy', rfl⟩
    · obtain ⟨b, hb, rfl⟩ := (hp y' a).mp h
      exact ⟨b, Or.inr ⟨y', hy', hb⟩, rfl⟩
  · rintro ⟨b, hb | ⟨y', hy', hb⟩, rfl⟩
    · exact ⟨b.isLt, b.val, ⟨b, hb, rfl⟩, Or.inl rfl⟩
    · exact ⟨b.isLt, y'.val, ⟨y', hy', rfl⟩, Or.inr ((hp y' b.val).mpr ⟨b, hb, rfl⟩)⟩

theorem iter_desc_get (O : Org) :
    ∀ (k j : Nat) (prev : Array BM),
      (∀ y : Fin O.n, ∀ a, bget (prev.getD y.val #[]) a = true ↔ ∃ b ∈ O.H.descF j y, b.val = a) →
      ∀ (x : Fin O.n) (a : Nat), bget ((iterC (descRoundC O.n (tabC O).val) k prev).val.getD x.val #[]) a = true ↔
        ∃ b ∈ O.H.descF (j + k) x, b.val = a
  | 0, j, prev, hp, x, a => by rw [iterC_val_zero]; exact hp x a
  | k + 1, j, prev, hp, x, a => by
    rw [iterC_val_succ, descRoundC_val]
    have := iter_desc_get O k (j + 1) (descRound O.n (tabC O).val prev)
      (fun y a => descRound_get O prev j hp y a) x a
    rw [show j + (k + 1) = j + 1 + k by omega]
    exact this

/-- **The counted descendant bitmaps are `σ⁺` as computed by `desc = descF n`.** -/
theorem descC_get (O : Org) (x : Fin O.n) (a : Nat) :
    bget ((descC O.n (tabC O).val).val.getD x.val #[]) a = true ↔ ∃ b ∈ O.H.desc x, b.val = a := by
  have := iter_desc_get O O.n 0 (Array.replicate O.n (Array.replicate O.n false))
    (fun y a => by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, y.isLt, bget_replicate,
        FinHigraph.descF]) x a
  show bget ((iterC (descRoundC O.n (tabC O).val) O.n
    (Array.replicate O.n (Array.replicate O.n false))).val.getD x.val #[]) a = true ↔ _
  simpa [FinHigraph.desc] using this

/-- The orthogonal-disjointness test with descendant bitmaps (value reference, reading the
organization's closures). -/
def disjB (n : Nat) (H : FinHigraph n) (D : Array BM) : Bool :=
  (List.finRange n).all (fun x => (H.sub x).all (fun y => (H.sub x).all (fun z =>
    H.comp x y == H.comp x z ||
      !(List.range n).any (fun i => bget (D.getD y.val #[]) i && bget (D.getD z.val #[]) i))))

/-- **Input reading (I1)** of the component labels: per blob, its children paired with their
labels, read once per containment pair.  The charge is an annotation of input reading (like
`Ops.tabC`): allocation `n + 1`; per blob a read of its children and an end step; per child a
cell and a label read.  (The value reference `disjB` calls the closures `H.sub` and `H.comp`
inside the triple loop; `disjC` reads this table instead.) -/
def compTabC (O : Org) (t : Tab) : Costed (Array (List (Nat × Nat))) :=
  ⟨Array.ofFn (fun x : Fin O.n => (O.H.sub x).map (fun y => (y.val, O.H.comp x y))),
   3 * O.n + 1 + 2 * subTOf O.n t⟩

theorem compTab_get (O : Org) (t : Tab) (x : Fin O.n) :
    (compTabC O t).val[x.val]?.getD [] = (O.H.sub x).map (fun y => (y.val, O.H.comp x y)) := by
  simp [compTabC, Array.getElem?_ofFn, x.isLt]

theorem compTab_len (O : Org) (t : Tab) (i : Nat) :
    ((compTabC O t).val[i]?.getD []).length = ((tabC O).val.sub[i]?.getD []).length := by
  by_cases hi : i < O.n
  · have h1 := compTab_get O t ⟨i, hi⟩
    have h2 := tab_sub O ⟨i, hi⟩
    rw [Array.getD_eq_getD_getElem?] at h2
    simp only at h1 h2
    rw [h1, h2, List.length_map, List.length_map]
  · simp [compTabC, tabC, Array.getElem?_ofFn, hi]

/-- Model P, one pair of children of one blob: compare the labels; if different, read the two
bitmaps once and scan their intersection (two reads and an `&&` per index), then negate. -/
def disjPair (n : Nat) (D : Array BM) (p q : Nat × Nat) : Costed Bool :=
  opP (p.2 == q.2) >>= fun same => if same then pure true else
    rdP D p.1 #[] >>= fun Dy => rdP D q.1 #[] >>= fun Dz =>
      anyNatC (fun i => rdP Dy i false >>= fun a => rdP Dz i false >>= fun b => opP (a && b)) n >>=
        fun hit => opP (!hit)

def disjCell (n : Nat) (ct : Array (List (Nat × Nat))) (D : Array BM) (x : Nat) : Costed Bool :=
  rdP ct x [] >>= fun cx => allP (fun p => allP (fun q => disjPair n D p q) cx) cx

/-- The orthogonal-disjointness test in model P, over the tabulated labels. -/
def disjC (n : Nat) (ct : Array (List (Nat × Nat))) (D : Array BM) : Costed Bool :=
  natAllP (disjCell n ct D) n

theorem anyNatC_val_eq (p : Nat → Costed Bool) (N : Nat) :
    (anyNatC p N).val = (List.range N).any (fun i => (p i).val) := by
  apply Bool.eq_iff_iff.mpr
  rw [anyNatC_val, List.any_eq_true]
  simp only [List.mem_range]

theorem range_all_fin (n : Nat) (f : Nat → Bool) :
    (List.range n).all f = (List.finRange n).all (fun x => f x.val) := by
  rw [← List.map_coe_finRange_eq_range, List.all_map]
  rfl

theorem disjPair_val (n : Nat) (D : Array BM) (p q : Nat × Nat) :
    (disjPair n D p q).val = (p.2 == q.2 ||
      !(List.range n).any (fun i => bget (D.getD p.1 #[]) i && bget (D.getD q.1 #[]) i)) := by
  unfold disjPair
  cases h : p.2 == q.2
  · simp only [val_bind, opP_val, h, Bool.false_eq_true, ite_false, rdP_val, Bool.false_or,
      anyNatC_val_eq, Array.getD_eq_getD_getElem?]
    rfl
  · simp [h]

theorem disjC_val (O : Org) (t : Tab) (D : Array BM) :
    (disjC O.n (compTabC O t).val D).val = disjB O.n O.H D := by
  simp only [disjC, natAllP_val, disjB]
  rw [range_all_fin]
  congr 1
  funext x
  simp only [disjCell, val_bind, rdP_val, compTab_get, allP_val, List.all_map, Function.comp_def,
    disjPair_val]

theorem disjPair_work_le (n : Nat) (D : Array BM) (p q : Nat × Nat) : (disjPair n D p q).work ≤ 4 * n + 5 := by
  have := anyNatC_work_le (fun i => rdP (D[p.1]?.getD #[]) i false >>= fun a =>
    rdP (D[q.1]?.getD #[]) i false >>= fun b => opP (a && b)) 3 (fun i => by simp) n
  unfold disjPair
  cases h : p.2 == q.2
  · show 1 + (1 + (1 + ((anyNatC (fun i => rdP (D[p.1]?.getD #[]) i false >>= fun a =>
      rdP (D[q.1]?.getD #[]) i false >>= fun b => opP (a && b)) n).work + 1))) ≤ _
    omega
  · simp [h]

/-- Total length of a label table over the first `n` blobs. -/
def ctT (n : Nat) (ct : Array (List (Nat × Nat))) : Nat := ((List.range n).map (fun a => (ct[a]?.getD []).length)).sum

theorem disjC_work_le (n : Nat) (ct : Array (List (Nat × Nat))) (D : Array BM) :
    (disjC n ct D).work ≤ ctT n ct * (ctT n ct * (4 * n + 6) + 2) + 3 * n + 1 := by
  set s := ctT n ct with hs
  have hc : ∀ i, (disjCell n ct D i).work ≤
      (ct[i]?.getD []).length * ((ct[i]?.getD []).length * (4 * n + 6) + 2) + 2 := by
    intro i
    simp only [disjCell, work_bind, rdP_work, rdP_val]
    have hin : ∀ p, (allP (fun q => disjPair n D p q) (ct[i]?.getD [])).work ≤
        (ct[i]?.getD []).length * (4 * n + 6) + 1 := fun p => by
      have := allP_work_le (fun q => disjPair n D p q) (4 * n + 5) (ct[i]?.getD [])
        (fun q _ => disjPair_work_le n D p q)
      have e : (ct[i]?.getD []).length * (4 * n + 5 + 1) = (ct[i]?.getD []).length * (4 * n + 6) := rfl
      omega
    have := allP_work_le (fun p => allP (fun q => disjPair n D p q) (ct[i]?.getD []))
      ((ct[i]?.getD []).length * (4 * n + 6) + 1) (ct[i]?.getD []) (fun p _ => hin p)
    have e : (ct[i]?.getD []).length * ((ct[i]?.getD []).length * (4 * n + 6) + 1 + 1) =
      (ct[i]?.getD []).length * ((ct[i]?.getD []).length * (4 * n + 6) + 2) := rfl
    omega
  have h1 := natAllP_work_le_sum (disjCell n ct D) n
  have h2 := sum_range_mono n (fun i => (disjCell n ct D i).work)
    (fun i => (ct[i]?.getD []).length * ((ct[i]?.getD []).length * (4 * n + 6) + 2) + 2)
    (fun i _ => hc i)
  have h3 := sum_range_mul_le n (s * (4 * n + 6) + 2) (fun i => (ct[i]?.getD []).length)
    (fun i => (ct[i]?.getD []).length * (4 * n + 6) + 2) (fun i hi => by
      have := le_sum_range n (fun a => (ct[a]?.getD []).length) i hi
      have : (ct[i]?.getD []).length * (4 * n + 6) ≤ s * (4 * n + 6) := Nat.mul_le_mul_right _ this
      omega)
  have h4 : ((List.range n).map (fun i =>
      (ct[i]?.getD []).length * ((ct[i]?.getD []).length * (4 * n + 6) + 2) + 2)).sum =
      ((List.range n).map (fun i => (ct[i]?.getD []).length * ((ct[i]?.getD []).length * (4 * n + 6) + 2))).sum
        + 2 * n := by
    have := sum_range_affine n 1 2 (fun i => (ct[i]?.getD []).length * ((ct[i]?.getD []).length * (4 * n + 6) + 2))
    simpa using this
  simp only [disjC]
  rw [h4] at h2
  have : ((List.range n).map (fun i => (ct[i]?.getD []).length)).sum = s := rfl
  rw [this] at h3
  omega

theorem ctT_compTab (O : Org) (t : Tab) : ctT O.n (compTabC O t).val = subTOf O.n (tabC O).val := by
  rw [ctT, subTOf_eq]
  congr 1
  apply List.map_congr_left
  intro i _
  exact compTab_len O t i

/-- **Equal to `disjointSource`.** -/
theorem disjB_eq (O : Org) : disjB O.n O.H (descC O.n (tabC O).val).val = O.H.disjointSource := by
  unfold disjB FinHigraph.disjointSource
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, not_and, List.mem_range]
  constructor
  · intro h x y hy z hz hne a ha haz
    rcases h x y hy z hz with h1 | h1
    · exact hne h1
    · exact h1 a.val a.isLt ((descC_get O y a.val).mpr ⟨a, ha, rfl⟩)
        ((descC_get O z a.val).mpr ⟨a, haz, rfl⟩)
  · intro h x y hy z hz
    by_cases hc : O.H.comp x y = O.H.comp x z
    · exact Or.inl hc
    · right
      intro i hi hyi
      cases hzi : bget ((descC O.n (tabC O).val).val.getD z.val #[]) i
      · simp
      · exfalso
        obtain ⟨b, hb, rfl⟩ := (descC_get O y i).mp hyi
        obtain ⟨b', hb', hbb⟩ := (descC_get O z b.val).mp hzi
        have : b' = b := Fin.ext hbb
        subst this
        exact h x y hy z hz hc b' hb hb'

/-- The atomic-disjointness conjunct of `Org.wellFormed`, restated literally (value reference). -/
def atomB (O : Org) : Bool :=
  (List.finRange O.n).all (fun x => (List.finRange O.n).all (fun y =>
    x == y || !(O.H.sub x).isEmpty || !(O.H.sub y).isEmpty ||
      (O.μ x).all (fun b => !(O.μ y).contains b)))

/-- The maximum tabulated member-list length (as in `Ops.paramsC`). -/
def muMOf (n : Nat) (t : Tab) : Nat := (maxC (fun a => (t.mu.getD a []).length) (List.range n)).val

/-- Model P, one ordered pair `(x, y)` with `x` atomic (its member list `mx` already read):
compare the indices; read `y`'s atomic flag and negate it; read `y`'s member list **once**; per
member of `x` a list step, a membership scan of `y`'s list (a step and a comparison per cell, and
its end) and a negation; the end of `x`'s list. -/
def atomPair (t : Tab) (x : Nat) (mx : List Nat) (y : Nat) : Costed Bool :=
  opP (x == y) >>= fun e => if e then pure true else
    rdP t.atomic y false >>= fun ay => opP (!ay) >>= fun nay => if nay then pure true else
      rdP t.mu y [] >>= fun my => allP (fun b => anyC (fun c => opP (b == c)) my >>= fun hit => opP (!hit)) mx

/-- Model P, one blob `x`: read its atomic flag and negate it; if atomic, read its member list
**once** and scan every `y`. -/
def atomCell (n : Nat) (t : Tab) (x : Nat) : Costed Bool :=
  rdP t.atomic x false >>= fun ax => opP (!ax) >>= fun nax => if nax then pure true else
    rdP t.mu x [] >>= fun mx => natAllP (atomPair t x mx) n

/-- **Atomic disjointness in model P** over the tabulated organization (member lists and atomic
flags come from the table; `x`'s list is hoisted out of the `y` loop and `y`'s
list out of the member scan; the count is derived, `atomC_work_le`). -/
def atomC (n : Nat) (t : Tab) : Costed Bool := natAllP (atomCell n t) n

theorem fin_beq_val {n : Nat} (x y : Fin n) : (x == y) = (x.val == y.val) := by
  by_cases h : x = y
  · subst h; simp
  · have : x.val ≠ y.val := fun e => h (Fin.ext e)
    simp [h, this]

theorem atomPair_val (t : Tab) (x : Nat) (mx : List Nat) (y : Nat) :
    (atomPair t x mx y).val = (x == y || !(t.atomic[y]?.getD false) ||
      mx.all (fun b => !(t.mu[y]?.getD []).contains b)) := by
  unfold atomPair
  cases h1 : x == y
  · cases h2 : t.atomic[y]?.getD false
    · simp [h1, h2]
    · simp only [val_bind, opP_val, h1, h2, Bool.false_eq_true, ite_false, Bool.not_true, rdP_val,
        allP_val, anyC_val, Bool.false_or, List.contains_eq_any_beq]
  · simp [h1]

theorem atomCell_val (n : Nat) (t : Tab) (x : Nat) :
    (atomCell n t x).val = (!(t.atomic[x]?.getD false) ||
      (List.range n).all (fun y => (atomPair t x (t.mu[x]?.getD []) y).val)) := by
  unfold atomCell
  cases h : t.atomic[x]?.getD false
  · simp [h]
  · simp only [val_bind, opP_val, rdP_val, h, Bool.not_true, Bool.false_eq_true, ite_false,
      natAllP_val, Bool.false_or]

theorem atomC_val (O : Org) : (atomC O.n (tabC O).val).val = atomB O := by
  simp only [atomC, natAllP_val, atomB, atomCell_val, atomPair_val]
  rw [range_all_fin]
  congr 1
  funext x
  rw [range_all_fin]
  have hax : (tabC O).val.atomic[x.val]?.getD false = (O.H.sub x).isEmpty := by
    have := tab_atomic O x; rwa [Array.getD_eq_getD_getElem?] at this
  have hmx : (tabC O).val.mu[x.val]?.getD [] = O.μ x := by
    have := tab_mu O x; rwa [Array.getD_eq_getD_getElem?] at this
  have hay : ∀ y : Fin O.n, (tabC O).val.atomic[y.val]?.getD false = (O.H.sub y).isEmpty := fun y => by
    have := tab_atomic O y; rwa [Array.getD_eq_getD_getElem?] at this
  have hmy : ∀ y : Fin O.n, (tabC O).val.mu[y.val]?.getD [] = O.μ y := fun y => by
    have := tab_mu O y; rwa [Array.getD_eq_getD_getElem?] at this
  simp only [hax, hmx, hay, hmy, ← fin_beq_val]
  cases (O.H.sub x).isEmpty
  · simp
  · simp

theorem atomPair_work_le (t : Tab) (x : Nat) (mx : List Nat) (y M : Nat) (hmx : mx.length ≤ M)
    (hmy : (t.mu[y]?.getD []).length ≤ M) : (atomPair t x mx y).work ≤ M * (2 * M + 3) + 5 := by
  have hb : ∀ b ∈ mx, (anyC (fun c => opP (b == c)) (t.mu[y]?.getD []) >>= fun hit => opP (!hit)).work ≤
      2 * M + 2 := fun b _ => by
    simp only [work_bind, opP_work]
    have := anyC_work_le (fun c => opP (b == c)) 1 (t.mu[y]?.getD []) (fun c _ => by simp)
    omega
  have h1 := allP_work_le (fun b => anyC (fun c => opP (b == c)) (rdP t.mu y []).val >>= fun hit => opP (!hit))
    (2 * M + 2) mx hb
  have h2 : mx.length * (2 * M + 2 + 1) ≤ M * (2 * M + 3) := Nat.mul_le_mul_right _ hmx
  unfold atomPair
  simp only [work_bind, opP_work, rdP_work]
  split
  · simp
  · simp only [work_bind, opP_work, rdP_work]
    split
    · simp
    · simp only [work_bind, rdP_work]
      omega

theorem atomC_work_le (n : Nat) (t : Tab) :
    (atomC n t).work ≤ n * (n * (muMOf n t * (2 * muMOf n t + 3) + 6) + 5) + 1 := by
  set M := muMOf n t with hM
  have hmu : ∀ a, a < n → (t.mu[a]?.getD []).length ≤ M := fun a ha => by
    have := le_maxC (fun a => (t.mu.getD a []).length) (List.range n) a (List.mem_range.mpr ha)
    rw [Array.getD_eq_getD_getElem?] at this
    exact this
  have hcell : ∀ x, x < n → (atomCell n t x).work ≤ n * (M * (2 * M + 3) + 6) + 4 := by
    intro x hx
    have := natAllP_work_le (atomPair t x (rdP t.mu x []).val) (M * (2 * M + 3) + 5) n
      (fun y hy => atomPair_work_le t x _ y M (hmu x hx) (hmu y hy))
    rw [show M * (2 * M + 3) + 5 + 1 = M * (2 * M + 3) + 6 from rfl] at this
    unfold atomCell
    simp only [work_bind, opP_work, rdP_work]
    split
    · simp
    · simp only [work_bind, rdP_work]
      omega
  have := natAllP_work_le (atomCell n t) (n * (M * (2 * M + 3) + 6) + 4) n hcell
  simp only [atomC]
  omega

theorem wellFormed_eq (O : Org) :
    (acycB O.n (tabC O).val (heightsC O.n (tabC O).val).val &&
      disjB O.n O.H (descC O.n (tabC O).val).val && atomB O) = O.wellFormed := by
  rw [acycB_eq, disjB_eq]
  rfl

/-! ### The formula-scope conjuncts in model P -/

/-- Model P term check: a dispatch and a comparison. -/
def tmOKP (I : Input) (dep : Nat) : Tm → Costed Bool
  | .d i => opP () >>= fun _ => opP (decide (i < I.nDesc))
  | .v k => opP () >>= fun _ => opP (decide (k < dep))

theorem tmOKP_val (I : Input) (dep : Nat) (t : Tm) : (tmOKP I dep t).val = I.tmOK dep t := by
  cases t <;> rfl

theorem tmOKP_work (I : Input) (dep : Nat) (t : Tm) : (tmOKP I dep t).work = 2 := by
  cases t <;> rfl

/-- List indexing `l[i]?` in model P: one step per cell passed, at most `i + 1`.  The index is
traversal control (it only selects the cell), so its count-down is part of each P1 step, as declared
in `Combined.CostP` (model P, "traversal control"). -/
def getP {α : Type} : List α → Nat → Costed (Option α)
  | [], _ => ⟨none, 1⟩
  | a :: _, 0 => ⟨some a, 1⟩
  | _ :: l, i + 1 => let r := getP l i; ⟨r.val, r.work + 1⟩

theorem getP_val {α : Type} : ∀ (l : List α) (i : Nat), (getP l i).val = l[i]?
  | [], _ => rfl
  | a :: _, 0 => rfl
  | _ :: l, i + 1 => by simp [getP, getP_val l i]

theorem getP_work_le {α : Type} : ∀ (l : List α) (i : Nat), (getP l i).work ≤ i + 1
  | [], _ => by simp [getP]
  | a :: _, 0 => by simp [getP]
  | _ :: l, i + 1 => by have := getP_work_le l i; simp only [getP]; omega

/-- **The scope check `fmlOK` in model P**: a dispatch per node, the connective's operation,
the term checks, and for a law call the arity comparison after indexing the law list and
measuring the argument list. -/
def fmlOKP (I : Input) (nL : Nat) : Nat → Fml → Costed Bool
  | _, .tt => opP true
  | _, .ff => opP true
  | dep, .not p => opP () >>= fun _ => fmlOKP I nL dep p
  | dep, .and p q => opP () >>= fun _ => fmlOKP I nL dep p >>= fun a => fmlOKP I nL dep q >>= fun b => opP (a && b)
  | dep, .or p q => opP () >>= fun _ => fmlOKP I nL dep p >>= fun a => fmlOKP I nL dep q >>= fun b => opP (a && b)
  | dep, .denotes t => opP () >>= fun _ => tmOKP I dep t
  | _, .exists_ _ => opP true
  | dep, .refIs t _ => opP () >>= fun _ => tmOKP I dep t
  | dep, .coref t u => opP () >>= fun _ => tmOKP I dep t >>= fun a => tmOKP I dep u >>= fun b => opP (a && b)
  | dep, .attrIs _ t _ => opP () >>= fun _ => tmOKP I dep t
  | dep, .constituent X t => opP () >>= fun _ => opP (decide (X < I.org.n)) >>= fun a =>
      tmOKP I dep t >>= fun b => opP (a && b)
  | dep, .member X t => opP () >>= fun _ => opP (decide (X < I.org.n)) >>= fun a =>
      tmOKP I dep t >>= fun b => opP (a && b)
  | dep, .inComponent X _ t => opP () >>= fun _ => opP (decide (X < I.org.n)) >>= fun a =>
      tmOKP I dep t >>= fun b => opP (a && b)
  | dep, .reaches t Y _ => opP () >>= fun _ => opP (decide (Y < I.org.n)) >>= fun a =>
      tmOKP I dep t >>= fun b => opP (a && b)
  | dep, .law i args => opP () >>= fun _ => opP (decide (i < nL)) >>= fun c1 =>
      if c1 then
        allP (tmOKP I dep) args >>= fun c2 => getP I.laws i >>= fun o =>
        (match o with
          | some lw => opP () >>= fun _ => Ops.lengthC args >>= fun k => opP (k == lw.arity)
          | none => opP false) >>= fun c3 => opP (c2 && c3)
      else pure false
  | dep, .allQ κ p => opP () >>= fun _ => opP (dep + 1) >>= fun d1 => fmlOKP I nL d1 κ >>= fun a =>
      fmlOKP I nL d1 p >>= fun b => opP (a && b)
  | dep, .someQ κ p => opP () >>= fun _ => opP (dep + 1) >>= fun d1 => fmlOKP I nL d1 κ >>= fun a =>
      fmlOKP I nL d1 p >>= fun b => opP (a && b)

theorem fmlOKP_val (I : Input) (nL : Nat) : ∀ (dep : Nat) (φ : Fml),
    (fmlOKP I nL dep φ).val = I.fmlOK nL dep φ
  | _, .tt => rfl
  | _, .ff => rfl
  | dep, .not p => by simp only [fmlOKP, val_bind, fmlOKP_val I nL dep p, Input.fmlOK]
  | dep, .and p q => by
    simp only [fmlOKP, val_bind, opP_val, fmlOKP_val I nL dep p, fmlOKP_val I nL dep q, Input.fmlOK]
  | dep, .or p q => by
    simp only [fmlOKP, val_bind, opP_val, fmlOKP_val I nL dep p, fmlOKP_val I nL dep q, Input.fmlOK]
  | dep, .denotes t => by simp only [fmlOKP, val_bind, tmOKP_val, Input.fmlOK]
  | _, .exists_ _ => rfl
  | dep, .refIs t _ => by simp only [fmlOKP, val_bind, tmOKP_val, Input.fmlOK]
  | dep, .coref t u => by simp only [fmlOKP, val_bind, opP_val, tmOKP_val, Input.fmlOK]
  | dep, .attrIs _ t _ => by simp only [fmlOKP, val_bind, tmOKP_val, Input.fmlOK]
  | dep, .constituent X t => by simp only [fmlOKP, val_bind, opP_val, tmOKP_val, Input.fmlOK]
  | dep, .member X t => by simp only [fmlOKP, val_bind, opP_val, tmOKP_val, Input.fmlOK]
  | dep, .inComponent X _ t => by simp only [fmlOKP, val_bind, opP_val, tmOKP_val, Input.fmlOK]
  | dep, .reaches t Y _ => by simp only [fmlOKP, val_bind, opP_val, tmOKP_val, Input.fmlOK]
  | dep, .law i args => by
    simp only [fmlOKP, val_bind, opP_val, Input.fmlOK]
    by_cases hi : i < nL
    · simp only [hi, decide_true, ite_true, val_bind, allP_val, tmOKP_val, getP_val, Bool.true_and]
      cases I.laws[i]? <;> rfl
    · simp [hi]
  | dep, .allQ κ p => by
    simp only [fmlOKP, val_bind, opP_val, fmlOKP_val I nL (dep + 1) κ, fmlOKP_val I nL (dep + 1) p,
      Input.fmlOK]
  | dep, .someQ κ p => by
    simp only [fmlOKP, val_bind, opP_val, fmlOKP_val I nL (dep + 1) κ, fmlOKP_val I nL (dep + 1) p,
      Input.fmlOK]

theorem fmlOKP_work_le (I : Input) (nL : Nat) : ∀ (dep : Nat) (φ : Fml),
    (fmlOKP I nL dep φ).work ≤ φ.size * (nL + 8)
  | _, .tt => by simp [fmlOKP, Fml.size]
  | _, .ff => by simp [fmlOKP, Fml.size]
  | dep, .not p => by
    have := fmlOKP_work_le I nL dep p
    simp only [fmlOKP, work_bind, opP_work, Fml.size]; rw [Nat.add_mul]; omega
  | dep, .and p q => by
    have := fmlOKP_work_le I nL dep p; have := fmlOKP_work_le I nL dep q
    simp only [fmlOKP, work_bind, opP_work, Fml.size]; rw [Nat.add_mul, Nat.add_mul]; omega
  | dep, .or p q => by
    have := fmlOKP_work_le I nL dep p; have := fmlOKP_work_le I nL dep q
    simp only [fmlOKP, work_bind, opP_work, Fml.size]; rw [Nat.add_mul, Nat.add_mul]; omega
  | dep, .denotes t => by simp only [fmlOKP, work_bind, opP_work, tmOKP_work, Fml.size]; omega
  | _, .exists_ _ => by simp [fmlOKP, Fml.size]
  | dep, .refIs t _ => by simp only [fmlOKP, work_bind, opP_work, tmOKP_work, Fml.size]; omega
  | dep, .coref t u => by simp only [fmlOKP, work_bind, opP_work, tmOKP_work, Fml.size]; omega
  | dep, .attrIs _ t _ => by simp only [fmlOKP, work_bind, opP_work, tmOKP_work, Fml.size]; omega
  | dep, .constituent X t => by simp only [fmlOKP, work_bind, opP_work, tmOKP_work, Fml.size]; omega
  | dep, .member X t => by simp only [fmlOKP, work_bind, opP_work, tmOKP_work, Fml.size]; omega
  | dep, .inComponent X _ t => by simp only [fmlOKP, work_bind, opP_work, tmOKP_work, Fml.size]; omega
  | dep, .reaches t Y _ => by simp only [fmlOKP, work_bind, opP_work, tmOKP_work, Fml.size]; omega
  | dep, .law i args => by
    simp only [fmlOKP, work_bind, opP_work, opP_val, Fml.size]
    by_cases hi : i < nL
    · simp only [hi, decide_true, ite_true, work_bind, opP_work]
      have h1 := allP_work_le (tmOKP I dep) 2 args (fun a _ => by rw [tmOKP_work])
      have hg := getP_work_le I.laws i
      have hm : ∀ o : Option Law, ((match o with
          | some lw => opP () >>= fun _ => Ops.lengthC args >>= fun k => opP (k == lw.arity)
          | none => opP false) : Costed Bool).work ≤ args.length + 3 := by
        intro o; cases o <;> simp [Ops.lengthC] <;> omega
      have hm' := hm (getP I.laws i).val
      rw [Nat.add_mul, Nat.one_mul]
      have : args.length * 4 ≤ args.length * (nL + 8) := Nat.mul_le_mul_left _ (by omega)
      omega
    · simp only [hi, decide_false, Bool.false_eq_true, ite_false, work_pure]
      rw [Nat.add_mul]; omega
  | dep, .allQ κ p => by
    have := fmlOKP_work_le I nL (dep + 1) κ; have := fmlOKP_work_le I nL (dep + 1) p
    simp only [fmlOKP, work_bind, opP_work, opP_val, Fml.size]; rw [Nat.add_mul, Nat.add_mul]; omega
  | dep, .someQ κ p => by
    have := fmlOKP_work_le I nL (dep + 1) κ; have := fmlOKP_work_le I nL (dep + 1) p
    simp only [fmlOKP, work_bind, opP_work, opP_val, Fml.size]; rw [Nat.add_mul, Nat.add_mul]; omega

theorem fmlOKP_work_le_list (I : Input) (nL : Nat) (l : List Fml) :
    (allP (fmlOKP I nL 0) l).work ≤ (l.map Fml.size).sum * (nL + 8) + l.length + 1 := by
  have h1 := allP_work_le_sum (fmlOKP I nL 0) l
  have h2 : (l.map (fun φ => (fmlOKP I nL 0 φ).work)).sum ≤ (l.map (fun φ => φ.size * (nL + 8))).sum :=
    List.sum_le_sum (fun φ _ => fmlOKP_work_le I nL 0 φ)
  rw [List.sum_map_mul_right] at h2
  omega

/-- The law-scope conjunct of `checkWF` in model P: an index loop over the laws, indexing the law
list (at most `i + 1` steps for law `i`), a dispatch, and the body's scope check.  The law count
`nL` is **received** (computed once, by a counted traversal, in `wfC`); it is not re-read here. -/
def lawsP (I : Input) (nL : Nat) : Costed Bool :=
  natAllP (fun i => getP I.laws i >>= fun o => match o with
    | some lw => opP () >>= fun _ => fmlOKP I i lw.arity lw.body
    | none => opP true) nL

theorem lawsP_val (I : Input) : (lawsP I I.laws.length).val = (List.range I.laws.length).all (fun i => match I.laws[i]? with
    | some lw => I.fmlOK i lw.arity lw.body
    | none => true) := by
  simp only [lawsP, natAllP_val]
  congr 1
  funext i
  simp only [val_bind, getP_val]
  cases I.laws[i]? with
  | none => rfl
  | some lw => simp only [val_bind, fmlOKP_val]

theorem sum_range_getElem? {α : Type} (g : α → Nat) :
    ∀ l : List α, ((List.range l.length).map (fun i => (l[i]?.map g).getD 0)).sum = (l.map g).sum
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    have := sum_range_getElem? g l
    simp only [Function.comp_def, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some, List.map_cons, List.sum_cons] at this ⊢
    omega

theorem lawsP_work_le (I : Input) :
    (lawsP I I.laws.length).work ≤ I.laws.length * (I.laws.length + 1) +
      (I.laws.map (fun lw => lw.body.size)).sum * (I.laws.length + 8) + I.laws.length + 1 := by
  set nL := I.laws.length with hnL
  have hc : ∀ i, i < nL → (getP I.laws i >>= fun o => match o with
      | some lw => opP () >>= fun _ => fmlOKP I i lw.arity lw.body
      | none => opP true).work ≤ (nL + 8) * ((I.laws[i]?.map (fun lw => lw.body.size)).getD 0) + (nL + 1) := by
    intro i hi
    simp only [work_bind, getP_val]
    have hg := getP_work_le I.laws i
    cases h : I.laws[i]? with
    | none => simp only [opP_work, Option.map_none, Option.getD_none]; omega
    | some lw =>
      simp only [work_bind, opP_work, Option.map_some, Option.getD_some]
      have := fmlOKP_work_le I i lw.arity lw.body
      have : lw.body.size * (i + 8) ≤ (nL + 8) * lw.body.size := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
      omega
  have h1 := natAllP_work_le_sum (fun i => getP I.laws i >>= fun o => match o with
      | some lw => opP () >>= fun _ => fmlOKP I i lw.arity lw.body
      | none => opP true) nL
  have h2 := sum_range_mono nL _ _ hc
  rw [sum_range_affine, hnL, sum_range_getElem?] at h2
  simp only [lawsP]
  try rw [← hnL] at h2
  have : (nL + 8) * (I.laws.map (fun lw => lw.body.size)).sum =
      (I.laws.map (fun lw => lw.body.size)).sum * (nL + 8) := Nat.mul_comm _ _
  have : (nL + 1) * nL = nL * (nL + 1) := Nat.mul_comm _ _
  omega

/-- **The counted input-validity check (model P).**  Every conjunct is a derived count except
the input-reading charges of the label tables (I1: `tabC` outside, `compTabC` here).  The law
count is computed **once** by a counted traversal (`Ops.lengthC`) and passed to the constraint and law
scope checks; it is not re-read. -/
def wfC (I : Input) (t : Tab) : Costed Bool :=
  let hs := heightsC I.org.n t
  let a := acycC I.org.n t hs.val
  let D := descC I.org.n t
  let ct := compTabC I.org t
  let d := disjC I.org.n ct.val D.val
  let m := atomC I.org.n t
  let c : Costed Bool := Ops.lengthC I.cands >>= fun k => opP (k == I.nDesc)
  let rp : Costed Bool := allP (fun r => opP (decide (r.desc < I.nDesc))) I.reports
  let nL := Ops.lengthC I.laws
  let cs : Costed Bool := allP (fmlOKP I nL.val 0) I.constraints
  let lw : Costed Bool := lawsP I nL.val
  -- six conjunctions (P5)
  ⟨a.val && d.val && m.val && c.val && rp.val && cs.val && lw.val,
   hs.work + a.work + D.work + ct.work + d.work + m.work + c.work + rp.work + nL.work + cs.work +
     lw.work + 6⟩

/-- **The counted check equals `Input.checkWF`** (Boolean equality, malformed and cyclic inputs
included). -/
theorem wfC_val (I : Input) : (wfC I (tabC I.org).val).val = I.checkWF := by
  have e := wellFormed_eq I.org
  simp only [wfC, Input.checkWF, val_mk, acycC_val, disjC_val, atomC_val, val_bind, Ops.lengthC, opP_val,
    allP_val, fmlOKP_val, lawsP_val]
  rw [← e]
  simp only [Bool.and_assoc]
  rfl

end OrgAdm

/-! ## 6. Request-level admission without constructing the link formula

For a request of the supported shape, the preparation `Prep.prepare` decides in this order:
`checkWF` (→ `inputMalformed`), then `allNeeds` (→ that list), then the evaluator's scope check
`checkQ` on the constructed question.  `allNeeds_shape` computes `allNeeds` exactly from the
supply and the two argument descriptions, and `checkQ_shape` shows the third check **cannot
fail** once the first two pass — so the direct route decides admission without building the
link formula (which is exponential in `ℓ` for gated edges). -/

section ReqAdm

/-- Scope needs of the two slot arguments. -/
def needsXY (I : Input) (sh : Shape) : List PNeed :=
  (needsT I 0 (.d sh.x) ++ needsT I 0 (.d sh.y)).map PNeed.syn

theorem allNeeds_shape {S : Catalogue} {I : Input} {r : Request} {sh : Shape}
    (hs : shapeOf S r = some sh) :
    allNeeds S I r = Supply.problems I sh.name (.link sh.edges sh.ℓ sh.dm) ++ needsXY I sh := by
  obtain ⟨hp, _, _, hb, hl⟩ := shapeOf_spec hs
  unfold allNeeds needsXY
  rw [hp, hb]
  simp [rNeeds, slotNeed, hl, Supply.arity, argNeeds]

theorem fmlOK_orFold (I : Input) (nL dep : Nat) :
    ∀ l : List Fml, I.fmlOK nL dep (l.foldr Fml.or .ff) = l.all (I.fmlOK nL dep)
  | [] => rfl
  | φ :: l => by simp only [List.foldr_cons, Input.fmlOK, List.all_cons, fmlOK_orFold I nL dep l]

theorem fmlOK_gate (I : Input) (nL dep : Nat) :
    ∀ g : Gate, (∀ d ∈ g.descs, d < I.nDesc) → I.fmlOK nL dep g.toFml = true
  | .always, _ => rfl
  | .attr a d v, h => by
    simp only [Gate.toFml, Input.fmlOK, Input.tmOK, decide_eq_true_eq]
    exact h d (by simp [Gate.descs])
  | .not g, h => by simp only [Gate.toFml, Input.fmlOK]; exact fmlOK_gate I nL dep g h
  | .and g k, h => by
    simp only [Gate.toFml, Input.fmlOK, Bool.and_eq_true]
    exact ⟨fmlOK_gate I nL dep g (fun d hd => h d (by simp [Gate.descs, hd])),
      fmlOK_gate I nL dep k (fun d hd => h d (by simp [Gate.descs, hd]))⟩
  | .or g k, h => by
    simp only [Gate.toFml, Input.fmlOK, Bool.and_eq_true]
    exact ⟨fmlOK_gate I nL dep g (fun d hd => h d (by simp [Gate.descs, hd])),
      fmlOK_gate I nL dep k (fun d hd => h d (by simp [Gate.descs, hd]))⟩

theorem fmlOK_gReach (I : Input) (nL dep n : Nat) (es : List GEdge) (z : Fin n)
    (hg : ∀ e ∈ es, ∀ d ∈ e.gate.descs, d < I.nDesc) :
    ∀ (k : Nat) (a : Fin n), I.fmlOK nL dep (gReach n es z k a) = true
  | 0, a => by simp only [gReach]; split <;> rfl
  | k + 1, a => by
    simp only [gReach]
    split
    · rfl
    · rw [fmlOK_orFold, List.all_eq_true]
      intro φ hφ
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hφ
      obtain ⟨e, he, _, _, hge⟩ := mem_stepsFrom.mp hp
      simp only [Input.fmlOK, Bool.and_eq_true]
      exact ⟨fmlOK_gate I nL dep p.1 (fun d hd => hg e he d (hge ▸ hd)),
        fmlOK_gReach I nL dep n es z hg k p.2⟩

theorem fmlOK_gReach1 (I : Input) (nL dep n : Nat) (es : List GEdge) (z : Fin n) (ℓ : Nat)
    (hg : ∀ e ∈ es, ∀ d ∈ e.gate.descs, d < I.nDesc) (a : Fin n) :
    I.fmlOK nL dep (gReach1 n es z ℓ a) = true := by
  cases ℓ with
  | zero => rfl
  | succ k =>
    simp only [gReach1]
    rw [fmlOK_orFold, List.all_eq_true]
    intro φ hφ
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hφ
    obtain ⟨e, he, _, _, hge⟩ := mem_stepsFrom.mp hp
    simp only [Input.fmlOK, Bool.and_eq_true]
    exact ⟨fmlOK_gate I nL dep p.1 (fun d hd => hg e he d (hge ▸ hd)),
      fmlOK_gReach I nL dep n es z hg k p.2⟩

theorem fmlOK_linkFml (I : Input) (nL dep : Nat) (edges : List GEdge) (ℓ : Nat) (dm : Descent)
    (x y : Nat) (hx : x < I.nDesc) (hy : y < I.nDesc)
    (hg : ∀ e ∈ edges, ∀ d ∈ e.gate.descs, d < I.nDesc) :
    I.fmlOK nL dep (linkFml I.org edges ℓ dm (.d x) (.d y)) = true := by
  unfold linkFml
  rw [fmlOK_orFold, List.all_eq_true]
  intro φ hφ
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hφ
  have hg' : ∀ e ∈ dm.edgesOf I.org edges, ∀ d ∈ e.gate.descs, d < I.nDesc :=
    fun e he => hg e (List.mem_filter.mp he).1
  unfold linkTest
  split
  · simp [Input.fmlOK, Input.tmOK, hx, hy, p.1.isLt, p.2.isLt]
  · simp only [Input.fmlOK, Bool.and_eq_true, Input.tmOK, decide_eq_true_eq]
    exact ⟨⟨⟨p.1.isLt, hx⟩, ⟨p.2.isLt, hy⟩⟩, fmlOK_gReach1 I nL dep _ _ _ _ hg' _⟩

theorem fmlOK_presup (I : Input) (nL dep : Nat) :
    ∀ (φ : Fml) (ds : List Nat), presupAtoms φ = some ds → (∀ i ∈ ds, i < I.nDesc) →
      I.fmlOK nL dep φ = true := by
  intro φ
  induction φ with
  | tt => intro _ _ _; rfl
  | denotes t =>
    intro ds h hds
    cases t with
    | d i =>
      simp only [presupAtoms, Option.some.injEq] at h; subst h
      simp [Input.fmlOK, Input.tmOK, hds i (by simp)]
    | v k => simp [presupAtoms] at h
  | and p q ihp ihq =>
    intro ds h hds
    simp only [presupAtoms] at h
    split at h
    · rename_i a b ha hb
      simp only [Option.some.injEq] at h; subst h
      simp only [Input.fmlOK, Bool.and_eq_true]
      exact ⟨ihp a ha (fun i hi => hds i (by simp [hi])), ihq b hb (fun i hi => hds i (by simp [hi]))⟩
    · cases h
  | _ => intro ds h; simp [presupAtoms] at h

/-- **The evaluator's scope check cannot fail on an admitted request of the supported shape**:
the direct route need not construct the link formula to decide admission. -/
theorem checkQ_shape {S : Catalogue} {I : Input} {r : Request} {sh : Shape}
    (hs : shapeOf S r = some sh) (hn : allNeeds S I r = []) : I.checkQ (elabQ S I r) = true := by
  obtain ⟨hp, ha, hds, hb, hl⟩ := shapeOf_spec hs
  rw [allNeeds_shape hs, List.append_eq_nil_iff] at hn
  obtain ⟨hsp, hxy⟩ := hn
  have hx : sh.x < I.nDesc := by
    by_contra h'
    have : PNeed.syn (.desc sh.x) ∈ needsXY I sh := by simp [needsXY, needsT, h']
    rw [hxy] at this; cases this
  have hy : sh.y < I.nDesc := by
    by_contra h'
    have : PNeed.syn (.desc sh.y) ∈ needsXY I sh := by simp [needsXY, needsT, h']
    rw [hxy] at this; cases this
  have hg : ∀ e ∈ sh.edges, ∀ d ∈ e.gate.descs, d < I.nDesc := by
    intro e he d hd
    by_contra h'
    have := gateDesc_problem I sh.name sh.edges sh.ℓ sh.dm he hd h'
    rw [hsp] at this; cases this
  unfold Input.checkQ elabQ
  rw [hp, hb]
  simp only [elabR, cOf, hl, Supply.compile, Bool.and_eq_true]
  refine ⟨fmlOK_presup I _ 0 sh.φ sh.ds ha (fun i hi => ?_), fmlOK_linkFml I _ 0 _ _ _ _ _ hx hy hg⟩
  rcases hds i hi with rfl | rfl
  · exact hx
  · exact hy

set_option linter.deprecated false in
/-- **The preparation on the supported shape**: its outcome is decided by `checkWF`, then by
`Supply.problems ++ needsXY`. -/
theorem prepare_shape {S : Catalogue} {I : Input} {r : Request} {sh : Shape}
    (hs : shapeOf S r = some sh) :
    prepare S I r =
      if I.checkWF = true then
        (if Supply.problems I sh.name (.link sh.edges sh.ℓ sh.dm) ++ needsXY I sh = [] then
          .ready (elabQ S I r)
        else .blocked (Supply.problems I sh.name (.link sh.edges sh.ℓ sh.dm) ++ needsXY I sh))
      else .blocked [.inputMalformed] := by
  unfold prepare
  rw [← allNeeds_shape hs]
  by_cases hw : I.checkWF = true
  · rw [if_pos hw, if_pos hw]
    by_cases hn : allNeeds S I r = []
    · rw [if_pos hn, if_pos hn, if_pos (checkQ_shape hs hn)]
    · rw [if_neg hn, if_neg hn]
  · rw [if_neg hw, if_neg hw]

end ReqAdm

/-! ## 7. Guarded certificate arithmetic (word range)

Certificates are expressions `NE` (literals, `+`, `*`, `2^g`) evaluated by `gsat`, which
saturates at `cap = 2^62` **without ever forming a number above `cap`**: addition tests
`b ≤ cap - a` before adding (the saturating `Ops.satAdd` forms `a + b ≤ 2·cap` first),
multiplication tests `b ≤ cap / a` before multiplying (as `Ops.satMul` does), and `2^g` is formed
only for `g < 62`.
`gsatInter` lists every number the evaluation forms; `gsatInter_le` proves each is `≤ cap`. -/

section Guarded

/-- Guarded saturating addition. -/
def gAdd (a b : Nat) : Nat := if b ≤ cap - a then a + b else cap

theorem gAdd_eq (x y : Nat) : gAdd (min cap x) (min cap y) = min cap (x + y) := by
  unfold gAdd; split <;> omega

/-- Guarded saturating evaluation (one comparison per literal; subtraction, comparison and
addition per sum; zero test, division, comparison and product per product). -/
def gsat : NE → Costed Nat
  | .lit k => ⟨min cap k, 1⟩
  | .add a b => let x := (gsat a); let y := (gsat b); ⟨gAdd x.val y.val, x.work + y.work + 3⟩
  | .mul a b => let x := (gsat a); let y := (gsat b); ⟨satMul x.val y.val, x.work + y.work + 4⟩
  | .pow2 g => ⟨satPow2 g, 2⟩

theorem gsat_val : ∀ e : NE, (gsat e).val = min cap e.eval
  | .lit _ => rfl
  | .add a b => by
    simp only [gsat, val_mk, gsat_val a, gsat_val b, NE.eval]
    exact gAdd_eq _ _
  | .mul a b => by
    simp only [gsat, val_mk, satMul_eq, gsat_val a, gsat_val b, NE.eval]
    exact min_cap_mul _ _
  | .pow2 g => by simp only [gsat, val_mk, satPow2_eq, NE.eval]

theorem gsat_work : ∀ e : NE, (gsat e).work ≤ 4 * e.nodes
  | .lit _ => by simp [gsat, NE.nodes]
  | .add a b => by
    simp only [gsat, work_mk, NE.nodes]; have := gsat_work a; have := gsat_work b; omega
  | .mul a b => by
    simp only [gsat, work_mk, NE.nodes]; have := gsat_work a; have := gsat_work b; omega
  | .pow2 _ => by simp [gsat, NE.nodes]

/-- Every number the guarded evaluation forms (operands, guards, partial results, results). -/
def gsatInter : NE → List Nat
  | .lit k => [min cap k]
  | .add a b =>
    let x := (gsat a).val; let y := (gsat b).val
    (gsatInter a) ++ (gsatInter b) ++ [cap - x] ++ (if y ≤ cap - x then [x + y] else []) ++ [gAdd x y]
  | .mul a b =>
    let x := (gsat a).val; let y := (gsat b).val
    (gsatInter a) ++ (gsatInter b) ++
      (if x = 0 then [] else [cap / x] ++ (if y ≤ cap / x then [x * y] else [])) ++ [satMul x y]
  | .pow2 g => if g < 62 then [2 ^ g] else [cap]

theorem gsat_le (e : NE) : (gsat e).val ≤ cap := by rw [gsat_val]; exact Nat.min_le_left _ _

/-- **Word range for certificates: no intermediate of the certificate arithmetic exceeds
`2^62`.**  Scope: `gsatInter` lists each leaf as `min cap k`; the literal `k` itself
(a plain-`Nat` parameter or parameter sum computed by `paramsC`) is not range-checked, so the
statement holds under the representation assumption that size parameters fit in a word.  Numbers
formed outside `gsat` (`2n + 1` and the comparison of the raw bound with it, three times; the
ghost work counters) are not covered. -/
theorem gsatInter_le : ∀ (e : NE), ∀ v ∈ (gsatInter e), v ≤ cap
  | .lit k, v, hv => by simp only [gsatInter, List.mem_singleton] at hv; omega
  | .add a b, v, hv => by
    have ha := gsat_le a
    simp only [gsatInter, List.mem_append, List.mem_singleton] at hv
    rcases hv with (((h | h) | h) | h) | h
    · exact gsatInter_le a v h
    · exact gsatInter_le b v h
    · omega
    · split at h
      · simp only [List.mem_singleton] at h; omega
      · cases h
    · subst h; unfold gAdd; split <;> omega
  | .mul a b, v, hv => by
    have ha := gsat_le a
    have hb := gsat_le b
    simp only [gsatInter, List.mem_append, List.mem_singleton] at hv
    rcases hv with ((h | h) | h) | h
    · exact gsatInter_le a v h
    · exact gsatInter_le b v h
    · split at h
      · cases h
      · rename_i hx
        simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | h
        · subst h; exact le_trans (Nat.div_le_self _ _) (le_refl _)
        · split at h
          · rename_i hy
            simp only [List.mem_singleton] at h; subst h
            calc (gsat a).val * (gsat b).val ≤ (gsat a).val * (cap / (gsat a).val) := Nat.mul_le_mul_left _ hy
              _ ≤ cap := Nat.mul_div_le cap _
          · cases h
    · subst h; rw [satMul_eq]; exact Nat.min_le_left _ _
  | .pow2 g, v, hv => by
    simp only [gsatInter] at hv
    split at hv
    · rename_i hg
      simp only [List.mem_singleton] at hv; subst hv
      have : 2 ^ g ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
      unfold cap; exact this
    · simp only [List.mem_singleton] at hv; omega

/-- Expression syntax for certificate polynomials. -/
instance : Add NE := ⟨NE.add⟩
instance : Mul NE := ⟨NE.mul⟩
instance (k : Nat) : OfNat NE k := ⟨.lit k⟩

@[simp] theorem NE.eval_add' (a b : NE) : (a + b).eval = a.eval + b.eval := rfl
@[simp] theorem NE.eval_mul' (a b : NE) : (a * b).eval = a.eval * b.eval := rfl
@[simp] theorem NE.eval_ofNat (k : Nat) : (no_index (OfNat.ofNat k : NE)).eval = OfNat.ofNat k := rfl
@[simp] theorem NE.eval_lit (k : Nat) : (NE.lit k).eval = k := rfl
@[simp] theorem NE.eval_pow2 (g : Nat) : (NE.pow2 g).eval = 2 ^ g := rfl
@[simp] theorem NE.nodes_add' (a b : NE) : (a + b).nodes = a.nodes + b.nodes + 1 := rfl
@[simp] theorem NE.nodes_mul' (a b : NE) : (a * b).nodes = a.nodes + b.nodes + 1 := rfl
@[simp] theorem NE.nodes_ofNat (k : Nat) : (no_index (OfNat.ofNat k : NE)).nodes = 1 := rfl
@[simp] theorem NE.nodes_lit (k : Nat) : (NE.lit k).nodes = 1 := rfl
@[simp] theorem NE.nodes_pow2 (g : Nat) : (NE.pow2 g).nodes = 1 := rfl

end Guarded

/-! ## 8. The work of `prepT`

The proof of `Ops.prepC_work_le` is replayed on the T-view.  The view-independent stages use
the shorthands of `Ops` (`vK`, `vE1`, `vSx`, …); the T-view stages use `tE2 …`.  Only
the cone stage changes form: `pbTcone p R` with `R = min (clampL n ℓ - 1) n ≤ n` rounds. -/

/-- Rounds of the combined cone on the clamped bound. -/
def rT (I : Input) (sh : Shape) : Nat := min (clampL I.org.n sh.ℓ - 1) I.org.n

/-- Cone-stage certificate: the **derived** model-P bound of `tconeP` (`tconeP_work_le`).  The
declared bound `2 · (n + 2 + R · (3n + 4E + 5)) + 7E + 2` of `tconeC` does not cover its loop
under model P (bitmap union, distance initialisation/update and the per-edge test are
undercharged; see `Combined.CostP`).  The per-edge term is `10E` (both `Option` dispatches of the
safe test are charged, `Combined.CostP.okDistP`).  The constants are leaves of the certificate
expression, so its node count (`preTE_nodes`, 985) and the constants `3940` / `3953` derived from
it do not depend on them. -/
def pbTcone (p : Params) (R : Nat) : Nat := 2 * (3 * p.n + 2 + R * (10 * p.n + 4 * p.E + 6)) + 10 * p.E + 3

/-- **The T-preparation certificate.** -/
def prepBoundT (p : Params) (R : Nat) : Nat :=
  1 + pbRank p + pbRankOK p + pbLitConj p + pbKnown p + pbEdges p + pbCtx p + pbCb p + pbCb p +
  pbRegs p + pbRegs p + pbUnion p + pbUnion p + pbTcone p R + pbGates p + pbGates p + pbLits p +
  pbLits p + pbSLOK p + pbFBS p + pbIso p + p.alB + p.alB + (pbFeas p + p.nD + 1) + pbVars p +
  pbNub p + pbCompile p + pbOcc p + pbUnate p + pbCgM p + pbChoices p + pbCopies p

section PrepTWork
variable (I : Input) (sh : Shape)

theorem es2T_sub : ∀ e ∈ es2T I sh, e ∈ es1 I sh :=
  fun e he => tcone_sub (regList I sh sh.x) (regList I sh sh.y) sh.ℓ (es1 I sh) e he

theorem es2T_len : (es2T I sh).length ≤ sh.edges.length :=
  le_trans (List.length_filter_le _ _) (es1_len I sh)

theorem es2T_gsize : ∀ e ∈ es2T I sh, e.gate.gsize ≤ (pOf I sh).GM :=
  fun e he => es1_gsize I sh e (es2T_sub I sh e he)

theorem sum_es2T_le (f : GEdge → Nat) (c : Nat) (h : ∀ e ∈ es2T I sh, f e ≤ c) :
    ((es2T I sh).map f).sum ≤ sh.edges.length * c :=
  le_trans (sum_map_le_mul f c _ h) (Nat.mul_le_mul_right c (es2T_len I sh))

theorem gdsT_len : (gdsT I sh).length ≤ (pOf I sh).EG := by
  unfold gdsT Params.EG
  refine le_trans (length_flatMap_le_sum _ (fun e => e.gate.gsize) (fun e => Gate.descs_length_le e.gate) _) ?_
  exact sum_es2T_le I sh _ _ (es2T_gsize I sh)

theorem varsT_len :
    ((es2T I sh).flatMap (fun e => gateVarsT I I.cands.toArray (SLof I) e.gate)).length ≤ (pOf I sh).EG := by
  refine le_trans (length_flatMap_le_sum _ (fun e => e.gate.gsize)
    (fun e => gateVarsT_length I _ _ e.gate) _) ?_
  exact sum_es2T_le I sh _ _ (es2T_gsize I sh)

theorem UT_len : (UT I sh).length ≤ (pOf I sh).EG := by
  unfold UT
  refine le_trans (length_nub_le _) ?_
  have := varsT_len I sh
  simp only [gateVarsT_eq] at this
  exact this

theorem cesT_size : ∀ q ∈ cesT I sh, q.2.size ≤ 2 * (pOf I sh).GM := by
  intro q hq
  unfold cesT at hq
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
  exact le_trans (compile_size _ _ _ e.gate) (by have := es2T_gsize I sh e he; omega)

theorem occT_len : (occT I sh).length ≤ 2 * (pOf I sh).EG := by
  unfold occT
  refine le_trans (length_flatMap_le_sum _ (fun q => q.2.size) (fun q => cgOcc_length_le true q.2) _) ?_
  refine le_trans (sum_map_le_mul _ (2 * (pOf I sh).GM) _ (cesT_size I sh)) ?_
  unfold cesT Params.EG
  rw [List.length_map]
  have := es2T_len I sh
  rw [p_E] at *
  calc (es2T I sh).length * (2 * (pOf I sh).GM) ≤ sh.edges.length * (2 * (pOf I sh).GM) :=
        Nat.mul_le_mul_right _ this
    _ = 2 * (sh.edges.length * (pOf I sh).GM) := by ring

abbrev tE2 : List GEdge := (tconeP I.org.n (vE1 I sh) (vSx I sh) (vTy I sh) (clampL I.org.n sh.ℓ)).val
abbrev tGD : List Nat := (tE2 I sh).flatMap (fun e => e.gate.descs)
abbrev tFBS : List Nat := (vLD I ++ tGD I sh).filterMap (fbT I I.cands.toArray)
abbrev tVS : List (Nat × Nat) := (tE2 I sh).flatMap (fun e => gateVarsT I I.cands.toArray (vSL I) e.gate)
abbrev tU : List (Nat × Nat) := nub (tVS I sh)
abbrev tCS : List (GEdge × CGate) :=
  (mapC (fun e => let c := compileC (fbT I I.cands.toArray) (vSL I) (tU I sh) e.gate;
    (⟨(e, c.val), c.work⟩ : Costed (GEdge × CGate))) (tE2 I sh)).val
abbrev tOcc : List (Nat × Bool) := (tCS I sh).flatMap (fun p => cgOcc true p.2)

theorem tE2_eq : tE2 I sh = es2T I sh := rdT_es2 I sh (pOf I sh).CT
theorem tCS_eq : tCS I sh = cesT I sh := rdT_ces I sh (pOf I sh).CT
theorem tOcc_eq : tOcc I sh = occT I sh := rdT_occ I sh (pOf I sh).CT

theorem prepT_work_eq :
    (prepT I sh (pOf I sh).CT (tabC I.org).val (subPairs I.org) I.cands.toArray).work =
      1 + (rankC I.org.n (subPairs I.org)).work +
      (rankOKC I.org.n (subPairs I.org) (rankC I.org.n (subPairs I.org)).val).work +
      (anyC (fun c => (⟨!(litConjC c).val, (litConjC c).work⟩ : Costed Bool)) I.constraints).work +
      (knownC I).work + (edgesOfC I.org.n (tabC I.org).val sh.dm sh.edges).work +
      (ctxEdgesC (vK I) (vE0 I sh)).work +
      ((candOfT I I.cands.toArray sh.x).length + 2) + ((candOfT I I.cands.toArray sh.y).length + 2) +
      (mapC (regEntryC I.org.n (tabC I.org).val (subPairs I.org) sh.dm) (cbT I I.cands.toArray sh.x)).work +
      (mapC (regEntryC I.org.n (tabC I.org).val (subPairs I.org) sh.dm) (cbT I I.cands.toArray sh.y)).work +
      (unionC I.org.n ((vRX I sh).map Prod.snd)).work + (unionC I.org.n ((vRY I sh).map Prod.snd)).work +
      (tconeP I.org.n (vE1 I sh) (vSx I sh) (vTy I sh) (clampL I.org.n sh.ℓ)).work +
      (((tE2 I sh).map (fun e => e.gate.gsize * e.gate.gsize + e.gate.gsize + 1)).sum + 1) +
      (((tE2 I sh).map (fun e => e.gate.gsize * e.gate.gsize + e.gate.gsize + 1)).sum + 1) +
      ((vK I).length + 1) + ((vK I).length + 1) +
      ((vSL I).length * ((vSL I).length + 1) + 1) +
      ((vLD I).length + (tGD I sh).length + 2) +
      ((vK I).length * (((vLD I).length + 3) + ((pOf I sh).CT + 3) * ((tFBS I sh).length + 2) +
        (vK I).length * (((vLD I).length + 3) + ((pOf I sh).CT + 3) * ((pOf I sh).CT + 4))) + 1) +
      vAlW I sh + vAlW I sh +
      ((I.nDesc + (vLD I).length) * (vAlW I sh + 2) + 2 + (I.nDesc + 1)) +
      (((tE2 I sh).map (fun e => e.gate.gsize * ((vSL I).length + 3) + e.gate.gsize * e.gate.gsize + 1)).sum + 1) +
      ((tVS I sh).length * (2 * (tVS I sh).length + 2) + 1) +
      (mapC (fun e => let c := compileC (fbT I I.cands.toArray) (vSL I) (tU I sh) e.gate;
        (⟨(e, c.val), c.work⟩ : Costed (GEdge × CGate))) (tE2 I sh)).work +
      (((tCS I sh).map (fun p => p.2.size * p.2.size + p.2.size + 1)).sum + 1) +
      (unateC (tOcc I sh)).work +
      (((tCS I sh).map (fun p => p.2.size)).sum + (tCS I sh).length + 1) +
      ((vAX I sh).length * ((vAY I sh).length + 1) + 1) +
      (((vRX I sh).length + 1) + ((vRY I sh).length + 1) + ((vRX I sh).length + 1) + ((vLD I).length + 1) +
        ((vAX I sh).length * (vAY I sh).length + 1)) := rfl

/-- **The T-preparation is within its certificate.** -/
theorem prepT_work_le :
    (prepT I sh (pOf I sh).CT (tabC I.org).val (subPairs I.org) I.cands.toArray).work ≤
      prepBoundT (pOf I sh) (rT I sh) := by
  rw [prepT_work_eq]
  have pn := p_n I sh
  have pnD := p_nD I sh
  have pE := p_E I sh
  have pℓ := p_ℓ I sh
  have pCT := p_CT I sh
  have psubT := p_subT I sh
  have pconsT := p_consT I sh
  have pnC := p_nC I sh
  have pR := p_R I sh
  have pP := p_P I sh
  have pGM := p_GM I sh
  have pmu := p_muM I sh
  have pcons : ∀ c ∈ I.constraints, c.size ≤ (pOf I sh).consT := fun c hc => consT_ge I sh hc
  have pK := K_le I sh
  have pes1 := es1_len I sh
  have pes2 := es2T_len I sh
  have pg2 := es2T_gsize I sh
  have pgds := gdsT_len I sh
  have pvars := varsT_len I sh
  have pU := UT_len I sh
  have pces := cesT_size I sh
  have pocc := occT_len I sh
  set p := pOf I sh with hp
  have hK : (vK I).length ≤ p.KB := by rw [vK_eq]; exact pK
  have hE1 : (vE1 I sh).length ≤ p.E := by rw [vE1_eq, pE]; exact pes1
  have hE2 : (tE2 I sh).length ≤ p.E := by rw [tE2_eq, pE]; exact pes2
  have hcx : (cbT I I.cands.toArray sh.x).length ≤ p.CB := by
    simp only [Params.CB]; rw [pCT]; exact cbT_length I sh.x
  have hcy : (cbT I I.cands.toArray sh.y).length ≤ p.CB := by
    simp only [Params.CB]; rw [pCT]; exact cbT_length I sh.y
  have hSL : (vSL I).length ≤ p.KB := by
    simp only [vSL, settledT]; exact le_trans (List.length_filterMap_le _ _) hK
  have hLD : (vLD I).length ≤ p.KB := by simp only [vLD, List.length_map]; exact hK
  have hGD : (tGD I sh).length ≤ p.EG := by
    have := pgds; simp only [tGD]; rw [tE2_eq]; exact this
  have hFBS : (tFBS I sh).length ≤ p.KB + p.EG := by
    simp only [tFBS]
    refine le_trans (List.length_filterMap_le _ _) ?_
    rw [List.length_append]; omega
  have hVS : (tVS I sh).length ≤ p.EG := by
    have := pvars; simp only [tVS]; rw [tE2_eq, vSL_eq]; exact this
  have hU : (tU I sh).length ≤ p.EG := le_trans (length_nub_le _) hVS
  have hCSl : (tCS I sh).length ≤ p.E := by rw [tCS_eq]; unfold cesT; rw [List.length_map, pE]; exact pes2
  have hOcc : (tOcc I sh).length ≤ 2 * p.EG := by rw [tOcc_eq]; exact pocc
  have hAX : (vAX I sh).length ≤ p.CB := by
    simp only [Params.CB]; rw [pCT]; exact allowedT_length I _ _ sh.x
  have hAY : (vAY I sh).length ≤ p.CB := by
    simp only [Params.CB]; rw [pCT]; exact allowedT_length I _ _ sh.y
  have hG2 : ∀ e ∈ tE2 I sh, e.gate.gsize ≤ p.GM := by rw [tE2_eq]; exact pg2
  -- stage bounds
  have s1 : (rankC I.org.n (subPairs I.org)).work ≤ pbRank p := by
    have := rankC_work_le I.org.n (subPairs I.org); simp only [pbRank]; rw [pn, psubT]; exact this
  have s2 : (rankOKC I.org.n (subPairs I.org) (rankC I.org.n (subPairs I.org)).val).work ≤ pbRankOK p := by
    have := rankOKC_work_le I.org.n (subPairs I.org) (rankC I.org.n (subPairs I.org)).val
    simp only [pbRankOK]; rw [pn, psubT]; exact this
  have s3 : (anyC (fun c => (⟨!(litConjC c).val, (litConjC c).work⟩ : Costed Bool)) I.constraints).work ≤
      pbLitConj p := by
    have := anyC_work_le (fun c => (⟨!(litConjC c).val, (litConjC c).work⟩ : Costed Bool)) (2 * p.consT)
      I.constraints (fun c hc => by
        simp only [work_mk]; exact le_trans (litConjC_work_le c) (by have := pcons c hc; omega))
    simp only [pbLitConj]; rw [pnC]; exact this
  have s4 : (knownC I).work ≤ pbKnown p := by
    simp only [knownC, work_mk, pbKnown]
    have ha := mapC_work_le litsOfFmlC (p.consT * (p.consT + 2)) I.constraints (fun c hc => by
      have h1 := litsOfFmlC_work_le c
      have h2 := pcons c hc
      calc (litsOfFmlC c).work ≤ c.size * (c.size + 2) := h1
        _ ≤ p.consT * (p.consT + 2) := Nat.mul_le_mul h2 (by omega))
    have hb := mapC_work_le (litsOfReportC I) (p.P + 3) I.reports (fun r _ => by
      simp only [litsOfReportC, policyOfC, work_mk]
      have := findC_work_le (fun q : Nat × Policy => q.1 == r.source) I.policy
      rw [pP]; omega)
    have hsa : ((mapC litsOfFmlC I.constraints).val.map List.length).sum ≤ p.consT := by
      rw [mapC_val, List.map_map, pconsT]
      apply List.sum_le_sum; intro c _
      simp only [Function.comp_apply, litsOfFmlC_val]; exact litsOfFml_length c
    have hsb : ((mapC (litsOfReportC I) I.reports).val.map List.length).sum ≤ p.R := by
      rw [mapC_val, List.map_map, pR]
      have := sum_map_le_mul ((List.length ∘ fun r => (litsOfReportC I r).val)) 1 I.reports (fun r _ => by
        simp only [Function.comp_apply, litsOfReportC_val]; unfold litsOfReport; split <;> simp)
      simpa using this
    rw [← pnC] at ha; rw [← pR] at hb
    have e : p.P + 3 + 1 = p.P + 4 := rfl
    rw [e] at hb
    omega
  have s5 : (edgesOfC I.org.n (tabC I.org).val sh.dm sh.edges).work ≤ pbEdges p := by
    have := edgesOfC_work_le I.org.n (tabC I.org).val sh.dm sh.edges
    simp only [pbEdges]; rw [pE]; exact this
  have s6 : (ctxEdgesC (vK I) (vE0 I sh)).work ≤ pbCtx p := by
    have hE0 : (vE0 I sh).length ≤ p.E := by
      simp only [vE0, edgesOfC_val]; rw [pE]; exact List.length_filter_le _ _
    have hG0 : ∀ e ∈ vE0 I sh, e.gate.gsize ≤ p.GM := by
      intro e he; simp only [vE0, edgesOfC_val] at he; exact pGM e (List.mem_filter.mp he).1
    have := ctxEdgesC_work_le (vK I) (vE0 I sh) p.GM hG0
    simp only [pbCtx]
    calc _ ≤ _ := this
      _ ≤ p.E * (p.GM * (p.KB * 14 + 4) + 3) + p.E + 2 := by gcongr
  have s7 : (candOfT I I.cands.toArray sh.x).length + 2 ≤ pbCb p := by
    simp only [pbCb, Params.CB]; rw [pCT]; have := candOfT_length I sh.x; omega
  have s8 : (candOfT I I.cands.toArray sh.y).length + 2 ≤ pbCb p := by
    simp only [pbCb, Params.CB]; rw [pCT]; have := candOfT_length I sh.y; omega
  have hreg : ∀ b, (regEntryC I.org.n (tabC I.org).val (subPairs I.org) sh.dm b).work ≤ p.RB := by
    intro b
    have := regC_work_le I.org.n (tabC I.org).val (subPairs I.org) sh.dm b p.muM pmu
    simp only [regEntryC, work_mk, Params.RB]; rw [pn, psubT]; exact this
  have s9 : (mapC (regEntryC I.org.n (tabC I.org).val (subPairs I.org) sh.dm) (cbT I I.cands.toArray sh.x)).work ≤
      pbRegs p := by
    have := mapC_work_le _ p.RB (cbT I I.cands.toArray sh.x) (fun b _ => hreg b)
    simp only [pbRegs]
    calc _ ≤ _ := this
      _ ≤ p.CB * (p.RB + 1) + 1 := by gcongr
  have s10 : (mapC (regEntryC I.org.n (tabC I.org).val (subPairs I.org) sh.dm) (cbT I I.cands.toArray sh.y)).work ≤
      pbRegs p := by
    have := mapC_work_le _ p.RB (cbT I I.cands.toArray sh.y) (fun b _ => hreg b)
    simp only [pbRegs]
    calc _ ≤ _ := this
      _ ≤ p.CB * (p.RB + 1) + 1 := by gcongr
  have s11 : (unionC I.org.n ((vRX I sh).map Prod.snd)).work ≤ pbUnion p := by
    have := unionC_work_le I.org.n ((vRX I sh).map Prod.snd)
    have hl : ((vRX I sh).map Prod.snd).length ≤ p.CB := by simp only [vRX, List.length_map, mapC_val]; exact hcx
    simp only [pbUnion]; rw [pn]
    calc _ ≤ _ := this
      _ ≤ I.org.n + 1 + (p.CB * (I.org.n + 2) + 1) := by gcongr
  have s12 : (unionC I.org.n ((vRY I sh).map Prod.snd)).work ≤ pbUnion p := by
    have := unionC_work_le I.org.n ((vRY I sh).map Prod.snd)
    have hl : ((vRY I sh).map Prod.snd).length ≤ p.CB := by simp only [vRY, List.length_map, mapC_val]; exact hcy
    simp only [pbUnion]; rw [pn]
    calc _ ≤ _ := this
      _ ≤ I.org.n + 1 + (p.CB * (I.org.n + 2) + 1) := by gcongr
  have s13 : (tconeP I.org.n (vE1 I sh) (vSx I sh) (vTy I sh) (clampL I.org.n sh.ℓ)).work ≤
      pbTcone p (rT I sh) := by
    have := tconeP_work_le I.org.n (vE1 I sh) (vSx I sh) (vTy I sh) (clampL I.org.n sh.ℓ)
    simp only [pbTcone, rT]; rw [pn]
    calc _ ≤ _ := this
      _ ≤ 2 * (3 * I.org.n + 2 + min (clampL I.org.n sh.ℓ - 1) I.org.n * (10 * I.org.n + 4 * p.E + 6)) +
          10 * p.E + 3 := by gcongr
  have hgW : ((tE2 I sh).map (fun e => e.gate.gsize * e.gate.gsize + e.gate.gsize + 1)).sum + 1 ≤ pbGates p := by
    have := sum_map_le_mul (fun e : GEdge => e.gate.gsize * e.gate.gsize + e.gate.gsize + 1)
      (p.GM * p.GM + p.GM + 1) (tE2 I sh)
      (fun e he => by
        have h1 := hG2 e he
        have h2 : e.gate.gsize * e.gate.gsize ≤ p.GM * p.GM := Nat.mul_le_mul h1 h1
        omega)
    simp only [pbGates]
    calc _ ≤ (tE2 I sh).length * (p.GM * p.GM + p.GM + 1) + 1 := by omega
      _ ≤ p.E * (p.GM * p.GM + p.GM + 1) + 1 := by gcongr
  have s16 : (vK I).length + 1 ≤ pbLits p := by simp only [pbLits]; omega
  have s18 : (vSL I).length * ((vSL I).length + 1) + 1 ≤ pbSLOK p := by
    simp only [pbSLOK]; gcongr
  have s19 : (vLD I).length + (tGD I sh).length + 2 ≤ pbFBS p := by simp only [pbFBS]; omega
  have s20 : (vK I).length * (((vLD I).length + 3) + (p.CT + 3) * ((tFBS I sh).length + 2) +
        (vK I).length * (((vLD I).length + 3) + (p.CT + 3) * (p.CT + 4))) + 1 ≤ pbIso p := by
    simp only [pbIso]
    have h1 : (tFBS I sh).length + 2 ≤ p.KB + p.EG + 2 := by omega
    gcongr
  have s21 : vAlW I sh ≤ p.alB := by
    simp only [vAlW, Params.alB]
    rw [← hp]
    gcongr
  have s23 : (I.nDesc + (vLD I).length) * (vAlW I sh + 2) + 2 ≤ pbFeas p := by
    simp only [pbFeas]; rw [pnD]; gcongr
  have s24 : ((tE2 I sh).map (fun e => e.gate.gsize * ((vSL I).length + 3) + e.gate.gsize * e.gate.gsize + 1)).sum + 1
      ≤ pbVars p := by
    have := sum_map_le_mul (fun e : GEdge => e.gate.gsize * ((vSL I).length + 3) + e.gate.gsize * e.gate.gsize + 1)
      (p.GM * (p.KB + 3) + p.GM * p.GM + 1) (tE2 I sh) (fun e he => by
        have h1 := hG2 e he
        have : e.gate.gsize * ((vSL I).length + 3) ≤ p.GM * (p.KB + 3) := Nat.mul_le_mul h1 (by omega)
        have h2 : e.gate.gsize * e.gate.gsize ≤ p.GM * p.GM := Nat.mul_le_mul h1 h1
        omega)
    simp only [pbVars]
    calc _ ≤ (tE2 I sh).length * (p.GM * (p.KB + 3) + p.GM * p.GM + 1) + 1 := by omega
      _ ≤ p.E * (p.GM * (p.KB + 3) + p.GM * p.GM + 1) + 1 := by gcongr
  have s25 : (tVS I sh).length * (2 * (tVS I sh).length + 2) + 1 ≤ pbNub p := by
    simp only [pbNub]; gcongr
  have s26 : (mapC (fun e => (⟨(e, (compileC (fbT I I.cands.toArray) (vSL I) (tU I sh) e.gate).val),
        (compileC (fbT I I.cands.toArray) (vSL I) (tU I sh) e.gate).work⟩ : Costed (GEdge × CGate)))
        (tE2 I sh)).work ≤ pbCompile p := by
    have := mapC_work_le (fun e => (⟨(e, (compileC (fbT I I.cands.toArray) (vSL I) (tU I sh) e.gate).val),
        (compileC (fbT I I.cands.toArray) (vSL I) (tU I sh) e.gate).work⟩ : Costed (GEdge × CGate)))
        (p.GM * (p.KB + p.EG + 4)) (tE2 I sh)
      (fun e he => by
        simp only [compileC, work_mk]
        exact Nat.mul_le_mul (hG2 e he) (by omega))
    simp only [pbCompile]
    calc _ ≤ _ := this
      _ ≤ p.E * (p.GM * (p.KB + p.EG + 4) + 1) + 1 := by gcongr
  have hsz : ∀ q ∈ tCS I sh, q.2.size ≤ 2 * p.GM := by rw [tCS_eq]; exact pces
  have s27 : ((tCS I sh).map (fun p => p.2.size * p.2.size + p.2.size + 1)).sum + 1 ≤ pbOcc p := by
    have := sum_map_le_mul (fun q : GEdge × CGate => q.2.size * q.2.size + q.2.size + 1)
      (2 * p.GM * (2 * p.GM) + 2 * p.GM + 1) (tCS I sh)
      (fun q hq => by
        have h1 := hsz q hq
        have h2 : q.2.size * q.2.size ≤ 2 * p.GM * (2 * p.GM) := Nat.mul_le_mul h1 h1
        omega)
    simp only [pbOcc]
    calc _ ≤ (tCS I sh).length * (2 * p.GM * (2 * p.GM) + 2 * p.GM + 1) + 1 := by omega
      _ ≤ p.E * (2 * p.GM * (2 * p.GM) + 2 * p.GM + 1) + 1 := by gcongr
  have s28 : (unateC (tOcc I sh)).work ≤ pbUnate p := by
    have := unateC_work_le (tOcc I sh)
    simp only [pbUnate]
    calc _ ≤ _ := this
      _ ≤ (2 * p.EG) * ((2 * p.EG) * 4 + 2) + 2 := by gcongr
  have s29 : ((tCS I sh).map (fun p => p.2.size)).sum + (tCS I sh).length + 1 ≤ pbCgM p := by
    have := sum_map_le_mul (fun q : GEdge × CGate => q.2.size) (2 * p.GM) (tCS I sh) hsz
    simp only [pbCgM]
    have h3 : (tCS I sh).length * (2 * p.GM) ≤ p.E * (2 * p.GM) := Nat.mul_le_mul_right _ hCSl
    omega
  have s30 : (vAX I sh).length * ((vAY I sh).length + 1) + 1 ≤ pbChoices p := by
    simp only [pbChoices]; gcongr
  have s31 : ((vRX I sh).length + 1) + ((vRY I sh).length + 1) + ((vRX I sh).length + 1) + ((vLD I).length + 1) +
      ((vAX I sh).length * (vAY I sh).length + 1) ≤ pbCopies p := by
    have hrx : (vRX I sh).length ≤ p.CB := by simp only [vRX, mapC_val, List.length_map]; exact hcx
    have hry : (vRY I sh).length ≤ p.CB := by simp only [vRY, mapC_val, List.length_map]; exact hcy
    have hxy : (vAX I sh).length * (vAY I sh).length ≤ p.CB * p.CB := Nat.mul_le_mul hAX hAY
    simp only [pbCopies]; omega
  simp only [prepBoundT]
  omega

end PrepTWork

/-! ## 9. Shape recognition with a counted lookup index (catalogue-tail independence)

The preflight of `Ops.runC` adds `S.length + 2` for the catalogue lookup, and evaluates
`S.length` outside the counter.  `shapeT` runs `Ops.shapeC`, then a
counted scan `findIdxC` that returns the **position** `j` of the first matching entry, and the
two sizes the certificate needs (`φ.size`, `|ds|`).  The certificate charges `j + 2` for the
lookup; no traversal of the catalogue tail is performed or needed. -/

section ShapeT

def findIdxC {α : Type} (p : α → Bool) : List α → Nat → Costed (Option (α × Nat))
  | [], _ => ⟨none, 1⟩
  | a :: l, i => if p a then ⟨some (a, i), 1⟩ else let r := findIdxC p l (i + 1); ⟨r.val, r.work + 1⟩

theorem findIdxC_work_eq {α : Type} (p : α → Bool) :
    ∀ (l : List α) (i : Nat), (findIdxC p l i).work = (findC p l).work
  | [], _ => rfl
  | a :: l, i => by
    simp only [findIdxC, findC]
    split
    · rfl
    · simp only [work_mk]; rw [findIdxC_work_eq p l (i + 1)]

theorem findIdxC_fst {α : Type} (p : α → Bool) :
    ∀ (l : List α) (i : Nat), (findIdxC p l i).val.map Prod.fst = (findC p l).val
  | [], _ => rfl
  | a :: l, i => by
    simp only [findIdxC, findC]
    split
    · rfl
    · simp only [val_mk]; exact findIdxC_fst p l (i + 1)

theorem findIdxC_idx {α : Type} (p : α → Bool) :
    ∀ (l : List α) (i : Nat) (a : α) (j : Nat), (findIdxC p l i).val = some (a, j) →
      (findIdxC p l i).work = j - i + 1 ∧ i ≤ j
  | [], _, _, _, h => by simp [findIdxC] at h
  | b :: l, i, a, j, h => by
    simp only [findIdxC] at h ⊢
    split at h
    · rename_i hb
      simp only [hb, ite_true, val_mk, Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨_, rfl⟩ := h
      simp
    · rename_i hb
      simp only [hb, Bool.false_eq_true, ite_false, val_mk, work_mk] at h ⊢
      have := findIdxC_idx p l (i + 1) a j h
      omega

/-- Shape, lookup position, `φ.size`, `|ds|`. -/
def shapeT (S : Catalogue) (r : Request) : Costed (Option (Shape × Nat × Nat × Nat)) :=
  let s := shapeC S r
  match s.val with
  | none => ⟨none, s.work⟩
  | some sh =>
    let ix := findIdxC (fun p : Nat × Supply => p.1 == sh.name) S 0
    let fs := fsizeC sh.φ
    let dl := lengthC sh.ds
    ⟨some (sh, (ix.val.map Prod.snd).getD 0, fs.val, dl.val), s.work + ix.work + fs.work + dl.work + 1⟩

theorem shapeT_none {S : Catalogue} {r : Request} : (shapeT S r).val = none ↔ shapeOf S r = none := by
  rw [← shapeC_val]
  unfold shapeT
  dsimp only
  cases h : (shapeC S r).val with
  | none => simp
  | some sh => simp

theorem shapeT_some {S : Catalogue} {r : Request} {sh : Shape} {j fs dl : Nat}
    (h : (shapeT S r).val = some (sh, j, fs, dl)) :
    shapeOf S r = some sh ∧ fs = sh.φ.size ∧ dl = sh.ds.length := by
  unfold shapeT at h
  dsimp only at h
  rw [← shapeC_val]
  cases hs : (shapeC S r).val with
  | none => rw [hs] at h; cases h
  | some sh' =>
    rw [hs] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩

theorem shapeC_work_lk (S : Catalogue) (r : Request) (sh : Shape) (h : (shapeC S r).val = some sh) :
    (shapeC S r).work ≤ sh.φ.size * (sh.φ.size + 1) + (lookupC S sh.name).work + (sh.ds.length * 2 + 1) + 1 := by
  have hs : shapeOf S r = some sh := h
  obtain ⟨hp, ha, _, hb, hl⟩ := shapeOf_spec hs
  unfold shapeC at h ⊢
  rw [hp, hb] at h ⊢
  simp only [presupAtomsC_val, lookupC_val, ha, hl] at h ⊢
  split at h
  · have h1 := presupAtomsC_work_le sh.φ
    have h3 := anyC_work_le (fun i => (⟨!(i == sh.x || i == sh.y), 1⟩ : Costed Bool)) 1 sh.ds (fun _ _ => le_refl _)
    simp only [Nat.reduceAdd] at h3
    omega
  · cases h

/-- **Shape-stage work in terms of the position `j`** (independent of the catalogue tail). -/
theorem shapeT_work {S : Catalogue} {r : Request} {sh : Shape} {j fs dl : Nat}
    (h : (shapeT S r).val = some (sh, j, fs, dl)) :
    (shapeT S r).work ≤ fs * (fs + 1) + 2 * j + 3 * dl + fs + 7 := by
  have ⟨hs, hfs, hdl⟩ := shapeT_some h
  have hs' : (shapeC S r).val = some sh := by rw [shapeC_val]; exact hs
  obtain ⟨_, _, _, _, hl⟩ := shapeOf_spec hs
  have w0 := shapeC_work_lk S r sh hs'
  unfold shapeT at h ⊢
  dsimp only at h ⊢
  rw [hs'] at h ⊢
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, hj, _, _⟩ := h
  simp only [work_mk, fsizeC, lengthC]
  have hlk : (lookupC S sh.name).work = (findC (fun p : Nat × Supply => p.1 == sh.name) S).work + 1 := rfl
  rw [← findIdxC_work_eq _ S 0] at hlk
  cases hix : (findIdxC (fun p : Nat × Supply => p.1 == sh.name) S 0).val with
  | none =>
    exfalso
    have := findIdxC_fst (fun p : Nat × Supply => p.1 == sh.name) S 0
    rw [hix, Option.map_none] at this
    have hl' := hl
    unfold lookup at hl'
    rw [← findC_val, ← this] at hl'
    cases hl'
  | some aj =>
    obtain ⟨a, j'⟩ := aj
    rw [hix] at hj
    simp only [Option.map_some, Option.getD_some] at hj
    subst hj
    have := findIdxC_idx _ S 0 a j' hix
    subst hfs hdl
    have e1 : (lengthC sh.ds).val = sh.ds.length := rfl
    have e2 : (lengthC sh.ds).work = sh.ds.length + 1 := rfl
    have e3 : (fsizeC sh.φ).work = sh.φ.size := rfl
    have e4 : (fsizeC sh.φ).val = sh.φ.size := rfl
    simp only [e1, e2, e3, e4] at *
    omega

end ShapeT

/-! ## 10. The parameter pass with its omitted traversals charged, and the admission parameters

`paramsT` returns exactly the parameters of `Ops.paramsC` and charges the annotation of
`Ops.paramsC` **plus** the traversals that annotation omits (by inspection of the value
expressions):

| item | value expression | performed | charge in `Ops.paramsC` | top-up |
|---|---|---|---|---|
| `GT` | `(gs.map id).sum` | map + sum: `2(E+1)` | `E + 1` | `E + 1` |
| `CT` | `(cands.map length).sum` | `CT + 3cl + 2` | `CT + cl + 1` | `2cl + 1` |
| `muM` | fold over a materialised `range n` | `Σ|μ| + 4n + 1` | `Σ|μ| + 2n + 1` | `3n` |
| `consT` | `(cs.map id).sum` | `2(nC+1)` | `nC + 1` | `nC + 1` |
| `tabC` | three arrays; `sub` read twice | `+2(n+1)` allocations, `+Σ|sub|` | one allocation | `2n + 2 + subT` |
-/

def paramsTopUp (I : Input) (sh : Shape) : Nat :=
  (sh.edges.length + 1) + (2 * I.cands.length + 1) + 3 * I.org.n + (I.constraints.length + 1) +
    (2 * I.org.n + 2 + (subPairs I.org).length)

def paramsT (I : Input) (sh : Shape) :
    Costed (Params × Tab × List (Nat × Nat) × Array (List (Option Nat))) :=
  let pc := paramsC I sh
  ⟨pc.val, pc.work + paramsTopUp I sh⟩

theorem paramsT_val (I : Input) (sh : Shape) : (paramsT I sh).val = (paramsC I sh).val := rfl

theorem paramsT_work_le (I : Input) (sh : Shape) :
    (paramsT I sh).work ≤ preE.paramsBoundOf (pOf I sh) +
      ((pOf I sh).E + 1 + (2 * (pOf I sh).cl + 1) + 3 * (pOf I sh).n + ((pOf I sh).nC + 1) +
        (2 * (pOf I sh).n + 2 + (pOf I sh).subT)) := by
  have := paramsC_work_le I sh
  have e1 := p_subT I sh
  simp only [paramsT, work_mk, paramsTopUp]
  have e2 : (pOf I sh).cl = I.cands.length := rfl
  have e3 : (pOf I sh).nC = I.constraints.length := rfl
  have e4 : (pOf I sh).E = sh.edges.length := rfl
  have e5 : (pOf I sh).n = I.org.n := rfl
  omega

/-- Extra parameters for admission: organization edges, laws, total law-body size. -/
structure AdmP where
  hE : Nat
  nL : Nat
  lawT : Nat
  deriving Repr, Inhabited

def lawTOf (I : Input) : Nat := (I.laws.map (fun lw => lw.body.size)).sum

/-- Charged: one scan of the edge list, one of the law list, and a size traversal per body plus
the map-then-sum of the sizes. -/
def admPC (I : Input) : Costed AdmP :=
  ⟨⟨I.org.H.edge.length, I.laws.length, lawTOf I⟩,
   (I.org.H.edge.length + 1) + (I.laws.length + 1) + (lawTOf I + 2 * I.laws.length + 2)⟩

/-! ## 11. The admission stage -/

/-- Top-up for the annotation of `Combined.supplyProblemsC` (by inspection): per edge,
`Gate.descs` is built with `++` (up to `gsize²` cells copied) and then filtered and mapped, and
the per-edge lists are appended; the vacuity filter evaluates `edgeOK` once per edge.  The
annotation charges `|H.edge| + gsize + 6` per edge and `2|E| + 2` for vacuity; this adds
`(gsize + 1)²` per edge and `|E|`. -/
def supplyTopUp (sh : Shape) : Nat :=
  sh.edges.length + (sh.edges.map (fun e => (e.gate.gsize + 1) * (e.gate.gsize + 1))).sum

/-- **Admission** (`none` = admitted; `some ns` = the blocking list of `Prep.prepare`). -/
def admT (I : Input) (sh : Shape) (t : Tab) : Costed (Option (List PNeed)) :=
  let w := wfC I t
  if w.val then
    let sp := supplyProblemsC I sh.name sh.edges sh.ℓ sh.dm
    let ns : Costed (List PNeed) := ⟨sp.val ++ needsXY I sh, sp.val.length + 7 + supplyTopUp sh⟩
    ⟨if ns.val.isEmpty then none else some ns.val, w.work + sp.work + ns.work + 2⟩
  else ⟨some [.inputMalformed], w.work + 1⟩

/-- **Admission agrees with the preparation `Prep.prepare`**, for every request of the supported
shape: same `ready`/`blocked` decision and the **same need list**, including
`inputMalformed` precedence.  Value-level parity: `prepare` itself is not run (and may be
exponentially slower). -/
theorem prepare_eq_admT {S : Catalogue} {I : Input} {r : Request} {sh : Shape}
    (hs : shapeOf S r = some sh) :
    prepare S I r = match (admT I sh (tabC I.org).val).val with
      | none => .ready (elabQ S I r)
      | some ns => .blocked ns := by
  rw [prepare_shape hs]
  unfold admT
  simp only [wfC_val, supplyProblemsC_val]
  by_cases hw : I.checkWF = true
  · simp only [hw, ite_true]
    by_cases hn : Supply.problems I sh.name (.link sh.edges sh.ℓ sh.dm) ++ needsXY I sh = []
    · simp [hn]
    · simp [hn]
  · simp [hw]

abbrev L (k : Nat) : NE := .lit k

/-- Closed-form certificate of the validity check (`s` children, `M` longest member list), the
sum of the model-P bounds of its stages: heights, rank test, descendant bitmaps, label table (I1),
disjointness, atomic disjointness, candidate count, reports, the law-count traversal, constraint
scope, law scope, and the six conjunctions. -/
def wfE (n s M cl R nC consT nL lawT : Nat) : NE :=
  (L n + 1 + (L n * (3 * L n + 1 + 4 * L s + 1) + 1)) + (4 * L n + 1 + 3 * L s) +
  (2 * (L n + 1) + (L n * (L n * (L n + 3) + L s * (4 * L n + 4) + L n + 1 + 1) + 1)) +
  (3 * L n + 1 + 2 * L s) +
  (L s * (L s * (4 * L n + 6) + 2) + 3 * L n + 1) +
  (L n * (L n * (L M * (2 * L M + 3) + 6) + 5) + 1) +
  (L cl + 2) + (2 * L R + 1) + (L nL + 1) + (L consT * (L nL + 8) + L nC + 1) +
  (L nL * (L nL + 1) + L lawT * (L nL + 8) + L nL + 1) + 6

/-- **The validity check is within its certificate** (model P: a theorem about derived counts,
relative only to the input-reading charge of `compTabC`). -/
theorem wfC_work_le (I : Input) :
    (wfC I (tabC I.org).val).work ≤ (wfE I.org.n (subTOf I.org.n (tabC I.org).val)
      (muMOf I.org.n (tabC I.org).val) I.cands.length I.reports.length I.constraints.length
      (I.constraints.map Fml.size).sum I.laws.length (lawTOf I)).eval := by
  have h1 := heightsC_work_le I.org.n (tabC I.org).val
  have h2 := acycC_work_le I.org.n (tabC I.org).val (heightsC I.org.n (tabC I.org).val).val
  have h3 := descC_work_le I.org.n (tabC I.org).val
  have h4 := disjC_work_le I.org.n (compTabC I.org (tabC I.org).val).val (descC I.org.n (tabC I.org).val).val
  rw [ctT_compTab] at h4
  have h5 := atomC_work_le I.org.n (tabC I.org).val
  have h6 := allP_work_le (fun r : Report => opP (decide (r.desc < I.nDesc))) 1 I.reports (fun _ _ => by simp)
  have h7 := fmlOKP_work_le_list I I.laws.length I.constraints
  have h8 := lawsP_work_le I
  have h9 : (compTabC I.org (tabC I.org).val).work = 3 * I.org.n + 1 + 2 * subTOf I.org.n (tabC I.org).val := rfl
  simp only [wfC, Ops.lengthC, work_mk, work_bind, opP_work, wfE, lawTOf, L, NE.eval_add', NE.eval_mul',
    NE.eval_ofNat, NE.eval_lit]
  omega

theorem edgeProblems_length (I : Input) (name : Nat) (dm : Descent) (e : GEdge) :
    (edgeProblems I name dm e).length ≤ e.gate.gsize + 2 := by
  unfold edgeProblems
  simp only [List.length_append, List.length_map]
  have := List.length_filter_le (fun d => !decide (d < I.nDesc)) e.gate.descs
  have := Gate.descs_length_le e.gate
  split <;> split <;> simp <;> omega

theorem sum_gsize_add2 : ∀ es : List GEdge,
    (es.map (fun e => e.gate.gsize + 2)).sum = (es.map (fun e => e.gate.gsize)).sum + 2 * es.length
  | [] => rfl
  | e :: es => by simp only [List.map_cons, List.sum_cons, List.length_cons, sum_gsize_add2 es]; omega

/-- Problems of a link supply: at most two per edge, one per gate description, one for vacuity. -/
theorem problems_length (I : Input) (name : Nat) (edges : List GEdge) (ℓ : Nat) (dm : Descent) :
    (Supply.problems I name (.link edges ℓ dm)).length ≤ 2 * edges.length + (edges.map (fun e => e.gate.gsize)).sum + 1 := by
  show (edges.flatMap (edgeProblems I name dm) ++
    (if ℓ = 0 ∨ (dm.edgesOf I.org edges).isEmpty then [PNeed.vacuousLink name] else [])).length ≤ _
  rw [List.length_append, List.length_flatMap]
  have h2 : (edges.map (fun e => (edgeProblems I name dm e).length)).sum ≤
      (edges.map (fun e => e.gate.gsize + 2)).sum :=
    List.sum_le_sum (fun e _ => edgeProblems_length I name dm e)
  have h3 := sum_gsize_add2 edges
  have h4 : (if ℓ = 0 ∨ (dm.edgesOf I.org edges).isEmpty then [PNeed.vacuousLink name] else []).length ≤ 1 := by
    split <;> simp
  omega

theorem gSize_eq : ∀ g : Gate, gSize g = g.gsize
  | .always => rfl
  | .attr _ _ _ => rfl
  | .not g => by simp only [gSize, Gate.gsize, gSize_eq g]
  | .and g h => by simp only [gSize, Gate.gsize, gSize_eq g, gSize_eq h]
  | .or g h => by simp only [gSize, Gate.gsize, gSize_eq g, gSize_eq h]

theorem totalGate_eq : ∀ es : List GEdge, totalGate es = (es.map (fun e => e.gate.gsize)).sum
  | [] => rfl
  | e :: es => by simp only [totalGate, List.map_cons, List.sum_cons, gSize_eq, totalGate_eq es]

/-- The admission certificate: validity, supply problems (exact), need-list append, tests. -/
def admE (n s M cl R nC consT nL lawT E hE GT GM : Nat) : NE :=
  wfE n s M cl R nC consT nL lawT + (L E * (L hE + 7) + L GT + 2 * L E + 4) + (2 * L E + L GT + 1 + 7) +
    (L E + L E * ((L GM + 1) * (L GM + 1))) + 2

theorem admT_work_le (I : Input) (sh : Shape) :
    (admT I sh (tabC I.org).val).work ≤ (admE I.org.n (subTOf I.org.n (tabC I.org).val)
      (muMOf I.org.n (tabC I.org).val) I.cands.length I.reports.length I.constraints.length
      (I.constraints.map Fml.size).sum I.laws.length (lawTOf I) sh.edges.length I.org.H.edge.length
      (sh.edges.map (fun e => e.gate.gsize)).sum (pOf I sh).GM).eval := by
  have hw := wfC_work_le I
  have hsp := supplyProblemsC_work I sh.name sh.edges sh.ℓ sh.dm
  have hpl := problems_length I sh.name sh.edges sh.ℓ sh.dm
  have htu : supplyTopUp sh ≤ sh.edges.length + sh.edges.length * (((pOf I sh).GM + 1) * ((pOf I sh).GM + 1)) := by
    unfold supplyTopUp
    have := sum_map_le_mul (fun e : GEdge => (e.gate.gsize + 1) * (e.gate.gsize + 1))
      (((pOf I sh).GM + 1) * ((pOf I sh).GM + 1)) sh.edges (fun e he => by
        have h1 := p_GM I sh e he
        exact Nat.mul_le_mul (by omega) (by omega))
    omega
  rw [totalGate_eq] at hsp
  rw [← supplyProblemsC_val] at hpl
  unfold admT
  simp only [admE, NE.eval_add', NE.eval_mul', NE.eval_ofNat, NE.eval_lit, L] at hw ⊢
  split
  · simp only [work_mk]; omega
  · simp only [work_mk]; omega

/-! ## 12. Certificate expressions

Every certificate is an `NE` expression whose leaves are counted parameters; it is evaluated
once by the guarded evaluator `gsat`.  The stage bounds of `Ops` (`Ops.pbRank`, …) are
mirrored leaf for leaf (`pbRankE`, …) and proved to evaluate to them (`prepBoundTE_eval`). -/

section CertE

def KBE (p : Params) : NE := (L p.consT) + (L p.R)
def CBE (p : Params) : NE := (L p.CT) + 1
def EGE (p : Params) : NE := (L p.E) * (L p.GM)
def RBE (p : Params) : NE := ((L p.n) * ((L p.muM) + 2) + (L p.n) + 1) + (2 * (L p.n) + 3 + (L p.n) * (2 * (L p.n) + 4 + (L p.subT) * 4)) + ((L p.n) * 2 + (L p.n) + 1)
def alBE (p : Params) : NE := ((KBE p) + 3) + ((L p.CT) + 3) * ((KBE p) * ((KBE p) + 1) + 2)
def pbRankE (p : Params) : NE := (L p.n) + 1 + ((L p.n) * ((L p.n) + 3 + (L p.subT) * 4) + 1)
def pbRankOKE (p : Params) : NE := (L p.subT) * 4 + 1 + ((L p.n) * 3 + 1) + 1
def pbLitConjE (p : Params) : NE := (L p.nC) * (2 * (L p.consT) + 1) + 1
def pbKnownE (p : Params) : NE := (L p.nC) * ((L p.consT) * ((L p.consT) + 2) + 1) + 1 + ((L p.R) * ((L p.P) + 4) + 1) + (L p.consT) + (L p.R) + 2 + (L p.consT)
def pbEdgesE (p : Params) : NE := (L p.E) * 5 + 1
def pbCtxE (p : Params) : NE := (L p.E) * ((L p.GM) * ((KBE p) * 14 + 4) + 3) + (L p.E) + 2
def pbCbE (p : Params) : NE := (CBE p) + 2
def pbRegsE (p : Params) : NE := (CBE p) * ((RBE p) + 1) + 1
def pbUnionE (p : Params) : NE := (L p.n) + 1 + ((CBE p) * ((L p.n) + 2) + 1)
def pbGatesE (p : Params) : NE := (L p.E) * ((L p.GM) * (L p.GM) + (L p.GM) + 1) + 1
def pbLitsE (p : Params) : NE := (KBE p) + 1
def pbSLOKE (p : Params) : NE := (KBE p) * ((KBE p) + 1) + 1
def pbFBSE (p : Params) : NE := (KBE p) + (EGE p) + 2
def pbIsoE (p : Params) : NE := (KBE p) * (((KBE p) + 3) + ((L p.CT) + 3) * ((KBE p) + (EGE p) + 2) + (KBE p) * (((KBE p) + 3) + ((L p.CT) + 3) * ((L p.CT) + 4))) + 1
def pbFeasE (p : Params) : NE := ((L p.nD) + (KBE p)) * ((alBE p) + 2) + 2
def pbVarsE (p : Params) : NE := (L p.E) * ((L p.GM) * ((KBE p) + 3) + (L p.GM) * (L p.GM) + 1) + 1
def pbNubE (p : Params) : NE := (EGE p) * (2 * (EGE p) + 2) + 1
def pbCompileE (p : Params) : NE := (L p.E) * ((L p.GM) * ((KBE p) + (EGE p) + 4) + 1) + 1
def pbOccE (p : Params) : NE := (L p.E) * (2 * (L p.GM) * (2 * (L p.GM)) + 2 * (L p.GM) + 1) + 1
def pbUnateE (p : Params) : NE := (2 * (EGE p)) * ((2 * (EGE p)) * 4 + 2) + 2
def pbCgME (p : Params) : NE := (L p.E) * (2 * (L p.GM)) + (L p.E) + 1
def pbChoicesE (p : Params) : NE := (CBE p) * ((CBE p) + 1) + 1
def pbCopiesE (p : Params) : NE := 3 * ((CBE p) + 1) + ((KBE p) + 1) + ((CBE p) * (CBE p) + 1)

def pbTconeE (p : Params) (R : Nat) : NE :=
  2 * (3 * L p.n + 2 + L R * (10 * L p.n + 4 * L p.E + 6)) + 10 * L p.E + 3

def prepBoundTE (p : Params) (R : Nat) : NE :=
  1 + pbRankE p + pbRankOKE p + pbLitConjE p + pbKnownE p + pbEdgesE p + pbCtxE p + pbCbE p + pbCbE p +
  pbRegsE p + pbRegsE p + pbUnionE p + pbUnionE p + pbTconeE p R + pbGatesE p + pbGatesE p + pbLitsE p +
  pbLitsE p + pbSLOKE p + pbFBSE p + pbIsoE p + alBE p + alBE p + (pbFeasE p + L p.nD + 1) + pbVarsE p +
  pbNubE p + pbCompileE p + pbOccE p + pbUnateE p + pbCgME p + pbChoicesE p + pbCopiesE p

theorem prepBoundTE_eval (p : Params) (R : Nat) : (prepBoundTE p R).eval = prepBoundT p R := by
  simp only [prepBoundTE, prepBoundT, pbTconeE, pbTcone, KBE, CBE, EGE, RBE, alBE, pbRankE, pbRankOKE, pbLitConjE, pbKnownE, pbEdgesE, pbCtxE, pbCbE, pbRegsE, pbUnionE, pbGatesE, pbLitsE, pbSLOKE, pbFBSE, pbIsoE, pbFeasE, pbVarsE, pbNubE, pbCompileE, pbOccE, pbUnateE, pbCgME, pbChoicesE, pbCopiesE, Params.KB, Params.CB, Params.EG, Params.RB, Params.alB, pbRank, pbRankOK, pbLitConj, pbKnown, pbEdges, pbCtx, pbCb, pbRegs, pbUnion, pbGates, pbLits, pbSLOK, pbFBS, pbIso, pbFeas, pbVars, pbNub, pbCompile, pbOcc, pbUnate, pbCgM, pbChoices, pbCopies, L,
    NE.eval_add', NE.eval_mul', NE.eval_ofNat, NE.eval_lit]

def traceE (p : Params) : NE :=
  3 * (L p.E + 1) + 2 * (2 * L p.n + 1) + (L p.E * L p.GM + 1) + ((L p.CT + 1) * (L p.CT + 1) + 1) + 1

theorem traceE_eval (p : Params) : (traceE p).eval = preE.traceBoundOf p := by
  simp only [traceE, preE.traceBoundOf, L, NE.eval_add', NE.eval_mul', NE.eval_ofNat, NE.eval_lit]

/-- The parameter pass: the annotation of `Ops.paramsC` plus the top-up. -/
def paramsE (p : Params) : NE :=
  (L p.subT + L p.n * L p.muM + 3 * L p.n + L p.n + 1) + (2 * L p.subT + 2 * L p.n + 1) + (L p.cl + 1) +
    (L p.E + 1) + (L p.GT + L p.E + 1) + (L p.E + 1) + (L p.E + 1) + (L p.cl + 1) + (L p.CT + L p.cl + 1) +
    (L p.subT + 1) + (L p.n * L p.muM + 2 * L p.n + 1) + (L p.consT + L p.nC + 1) + (L p.nC + 1) +
    (L p.nC + 1) + (L p.R + 1) + (L p.P + 1) + 16 +
  (L p.E + 1 + (2 * L p.cl + 1) + 3 * L p.n + (L p.nC + 1) + (2 * L p.n + 2 + L p.subT))

theorem paramsE_eval (p : Params) : (paramsE p).eval = preE.paramsBoundOf p +
    (p.E + 1 + (2 * p.cl + 1) + 3 * p.n + (p.nC + 1) + (2 * p.n + 2 + p.subT)) := by
  simp only [paramsE, preE.paramsBoundOf, L, NE.eval_add', NE.eval_mul', NE.eval_ofNat, NE.eval_lit]

/-- Shape stage: presupposition atoms, lookup to position `j`, the argument scan, and the two
size reads. -/
def shapeE (j fs dl : Nat) : NE := L fs * (L fs + 1) + 2 * L j + 3 * L dl + L fs + 7

def admPE (ap : AdmP) : NE := (L ap.hE + 1) + (L ap.nL + 1) + (L ap.lawT + 2 * L ap.nL + 2)

/-- Selection's own work: two masks, the four list lengths it reads, two certificate
evaluations (each at most `4 · 49` by `solveE'_nodes`), and its tests. -/
def selOwnE (p : Params) (fs : Nat) : NE :=
  EGE p + 1 + 2 * (EGE p * (2 * EGE p + 3) + 1) + (CBE p * CBE p + L fs + 2 * CBE p + L p.E + 4) + 400 + 12

/-- **The preflight certificate**: everything up to and including plan selection, the
preflight's own evaluation (`≤ 4 · 985` steps, `preTE_nodes`) and the run's own tests. -/
def prefE (p : Params) (ap : AdmP) (j fs dl : Nat) : NE :=
  shapeE j fs dl + paramsE p + admPE ap +
    admE p.n p.subT p.muM p.cl p.R p.nC p.consT ap.nL ap.lawT p.E ap.hE p.GT p.GM + 2

def preTE (p : Params) (ap : AdmP) (j fs dl R : Nat) : NE :=
  prefE p ap j fs dl + (prepBoundTE p R + traceE p + selOwnE p fs + 4000 + 40)

theorem preTE_nodes (p : Params) (ap : AdmP) (j fs dl R : Nat) : (preTE p ap j fs dl R).nodes ≤ 985 := by
  simp only [preTE, prefE, shapeE, paramsE, admPE, admE, wfE, prepBoundTE, selOwnE, traceE, pbTconeE, KBE, CBE, EGE, RBE, alBE, pbRankE, pbRankOKE, pbLitConjE, pbKnownE, pbEdgesE, pbCtxE, pbCbE, pbRegsE, pbUnionE, pbGatesE, pbLitsE, pbSLOKE, pbFBSE, pbIsoE, pbFeasE, pbVarsE, pbNubE, pbCompileE, pbOccE, pbUnateE, pbCgME, pbChoicesE, pbCopiesE, L,
    NE.nodes_add', NE.nodes_mul', NE.nodes_ofNat, NE.nodes_lit]
  norm_num

/-- Route certificate with capped reach: `R = min ℓc n` rounds. -/
def routeWE (n R nregs nces cgM : Nat) : NE :=
  2 * (L nregs + 1) + (L n + 2 + L R * (2 * L n + 4 + L nces * (L cgM + 3))) + (2 * L n + 1)

theorem routeWE_eval (n R nregs nces cgM : Nat) : (routeWE n R nregs nces cgM).eval = routeW n R nregs nces cgM := by
  simp only [routeWE, routeW, L, NE.eval_add', NE.eval_mul', NE.eval_ofNat, NE.eval_lit]

/-- Plan certificate with the route certificate as a sub-expression (no unguarded product). -/
def solveE' (p : DPlan) (nch nds g : Nat) (rw : NE) : NE :=
  3 * (L nch * (L nds + 2 + (match p with
    | .valuation => NE.pow2 g * (rw + 1) + 1
    | .extremes => rw) + 1) + 1) + 1

theorem solveE'_eval (p : DPlan) (nch nds g : Nat) (rw : NE) :
    (solveE' p nch nds g rw).eval = solveBound p nch nds g rw.eval := by
  cases p <;> simp only [solveE', solveBound, testW, L, NE.eval_add', NE.eval_mul', NE.eval_ofNat,
    NE.eval_lit, NE.eval_pow2]

theorem solveE'_nodes (p : DPlan) (nch nds g n R a b c : Nat) :
    (solveE' p nch nds g (routeWE n R a b c)).nodes ≤ 49 := by
  cases p <;> simp only [solveE', routeWE, L, NE.nodes_add', NE.nodes_mul', NE.nodes_ofNat, NE.nodes_lit,
    NE.nodes_pow2] <;> omega

end CertE

/-! ## 13. Plan selection with guarded certificates

`selectT` is `Ops.selectC` with (i) the route certificate on `min ℓc n` reach rounds built as an
expression (`Ops.selectC` computes `routeW n ℓ …` in unbounded arithmetic, with `ℓ` as a factor,
outside the word range), and (ii) the four list lengths it reads charged (`Ops.selectC` reads
`chs.length`, `ds.length`, `regs.length`, `ces.length` outside its counter). -/

def selectT (sh : Shape) (rd : Ready) (n R : Nat) : Costed Selection :=
  let g := rd.U.length
  let small := decide (g < 62)
  let mt : Costed Nat := if small then ⟨maskTop rd.occ g, g * (rd.occ.length + 3) + 1⟩ else ⟨0, 1⟩
  let mb : Costed Nat := if small then ⟨maskBot rd.occ g, g * (rd.occ.length + 3) + 1⟩ else ⟨0, 1⟩
  let lw : Nat := rd.chs.length + sh.ds.length + rd.regs.length + rd.ces.length + 4
  let rw := routeWE n R rd.regs.length rd.ces.length rd.cgM
  let cv := gsat (solveE' .valuation rd.chs.length sh.ds.length g rw)
  let ce := gsat (solveE' .extremes rd.chs.length sh.ds.length g rw)
  let ext := small && rd.unate && decide (ce.val ≤ cv.val)
  ⟨⟨if ext then .extremes else .valuation, if ext then ce.val else cv.val, cv.val, ce.val, mt.val, mb.val⟩,
   rd.U.length + 1 + mt.work + mb.work + lw + cv.work + ce.work + 12⟩

theorem selectT_cert (sh : Shape) (rd : Ready) (n R : Nat) :
    (selectT sh rd n R).val.cert = min cap (solveBound (selectT sh rd n R).val.plan rd.chs.length
      sh.ds.length rd.U.length (routeW n R rd.regs.length rd.ces.length rd.cgM)) := by
  simp only [selectT]
  split <;> simp only [gsat_val, solveE'_eval, routeWE_eval]

theorem selectT_ok (sh : Shape) (rd : Ready) (n R : Nat) :
    (selectT sh rd n R).val.plan = .extremes → rd.unate = true := by
  simp only [selectT]
  split
  · rename_i h; intro _; simp only [Bool.and_eq_true] at h; exact h.1.2
  · intro h; cases h

theorem selectT_masks (sh : Shape) (rd : Ready) (n R : Nat) (h : (selectT sh rd n R).val.plan = .extremes) :
    rd.U.length < 62 ∧ (selectT sh rd n R).val.mt = maskTop rd.occ rd.U.length ∧
      (selectT sh rd n R).val.mb = maskBot rd.occ rd.U.length := by
  by_cases hs : rd.U.length < 62
  · refine ⟨hs, ?_, ?_⟩ <;> simp [selectT, hs]
  · exfalso
    revert h
    simp [selectT, hs]

theorem selectT_work_le (sh : Shape) (rd : Ready) (n R : Nat) :
    (selectT sh rd n R).work ≤ rd.U.length + 1 + 2 * (rd.U.length * (rd.occ.length + 3) + 1) +
      (rd.chs.length + sh.ds.length + rd.regs.length + rd.ces.length + 4) + 400 + 12 := by
  have h1 := gsat_work (solveE' .valuation rd.chs.length sh.ds.length rd.U.length
    (routeWE n R rd.regs.length rd.ces.length rd.cgM))
  have h2 := gsat_work (solveE' .extremes rd.chs.length sh.ds.length rd.U.length
    (routeWE n R rd.regs.length rd.ces.length rd.cgM))
  have h3 := solveE'_nodes .valuation rd.chs.length sh.ds.length rd.U.length n R rd.regs.length rd.ces.length rd.cgM
  have h4 := solveE'_nodes .extremes rd.chs.length sh.ds.length rd.U.length n R rd.regs.length rd.ces.length rd.cgM
  by_cases hs : rd.U.length < 62
  · simp only [selectT, hs, decide_true, ↓reduceIte, work_mk]; omega
  · simp only [selectT, hs, decide_false, Bool.false_eq_true, ↓reduceIte, work_mk]; omega

/-! ## 14. The run -/

/-- Outcomes of the T-route.  `blocked` carries **the need list of `Prep.prepare`**
(`inputMalformed`, missing/defective supply, argument scope); `outOfClass` and `notCertified`
are refusals, never answers. -/
inductive TOut where
  | answered (v : Verdict) (plan : DPlan) (cert : Nat)
  | blocked (needs : List PNeed)
  | outOfClass (reason : String)
  | notCertified (stage : String) (cert allowance : Nat)
  deriving Repr, Inhabited

/-- Everything after admission: clamp, preflight, preparation, class, selection, solve.

Order: the guarded preflight precedes the class test, as in
`Ops.runC`.  Consequently `notCertified "preflight"` means only "the certificate of the whole
direct path exceeds `B`"; it does **not** assert that the request is in the class, and for an
out-of-class request no allowance would make `runT` answer.  The public entry `publicT` (§20)
reports it as `resourceRefused … (classDecided := false)`, never delegates automatically, and
proves that the reported certificate lifts the preflight refusal **when it is below the word cap**
(`publicT_preflight_retry`, premise `C < cap`; a saturated certificate `C = 2^62` cannot be met,
because allowances normalise to at most `2^62 - 1`).
Testing the class first would also be possible (after the clamp `prepT` is polynomial and
`ℓ`-free); with §20's outcome contract it is not needed for soundness or for an accurate outcome
name. -/
def runCore (I : Input) (sh : Shape) (j fs dl : Nat) (p : Params) (t : Tab) (ps : List (Nat × Nat))
    (Tarr : Array (List (Option Nat))) (ap : AdmP) (B : Nat) : Costed (TOut × Option Trace) :=
  let R1 := min (clampL I.org.n sh.ℓ - 1) I.org.n
  let R2 := min (clampL I.org.n sh.ℓ) I.org.n
  let pre := gsat (preTE p ap j fs dl R1)
  if decide (cap ≤ B) || decide (B < pre.val) then
    ⟨(.notCertified "preflight" pre.val B, none), pre.work + 13⟩
  else
    let rd := prepT I sh p.CT t ps Tarr
    let tr := traceC I.org.n rd.val
    if !(classB rd.val) then
      ⟨(.outOfClass "class (literal constraints, rank certificate, fixed gate descriptions on the T-view, isolation)",
        some tr.val), pre.work + rd.work + tr.work + 18⟩
    else
      let sel := selectT sh rd.val I.org.n R2
      let C := gAdd pre.val sel.val.cert
      if B < C then
        ⟨(.notCertified "solve" C B, some tr.val), pre.work + rd.work + tr.work + sel.work + 22⟩
      else
        let ans := solveC (shR I.org.n sh) rd.val I.org.n sel.val.plan sel.val.mt sel.val.mb
        ⟨(.answered (Verdict.ofPoss ans.val) sel.val.plan C, some tr.val),
          pre.work + rd.work + tr.work + sel.work + ans.work + 24⟩

/-- **The public combined-cone direct route.**  Shape recognition (counted position), parameter
pass, admission (organization validity, supply problems, argument scope — the diagnostics of
`Prep.prepare`, in its order), then `runCore`. -/
def runT (S : Catalogue) (I : Input) (r : Request) (B : Nat) : Costed (TOut × Option Trace) :=
  let s0 := shapeT S r
  match s0.val with
  | none => ⟨(.outOfClass "request shape (presupposition: tt or a conjunction of denotes atoms over the arguments; body: one link slot on two description terms)", none), s0.work + 1⟩
  | some (sh, j, fs, dl) =>
    let pc := paramsT I sh
    let ap := admPC I
    let ad := admT I sh pc.val.2.1
    match ad.val with
    | some ns => ⟨(.blocked ns, none), s0.work + pc.work + ap.work + ad.work + 2⟩
    | none =>
      let c := runCore I sh j fs dl pc.val.1 pc.val.2.1 pc.val.2.2.1 pc.val.2.2.2 ap.val B
      ⟨c.val, s0.work + pc.work + ap.work + ad.work + c.work + 2⟩

section RunLemmas
variable (I : Input) (sh : Shape)

theorem p_GT : (pOf I sh).GT = (sh.edges.map (fun e => e.gate.gsize)).sum := by
  simp [pOf, paramsC, sumC, mapC_val, gsizeC]

theorem rdT_lens (CT' : Nat) (hCT : CT' = (pOf I sh).CT) :
    (rdTOf I sh CT').es0.length ≤ (pOf I sh).E ∧ (rdTOf I sh CT').es1.length ≤ (pOf I sh).E ∧
    (rdTOf I sh CT').es2.length ≤ (pOf I sh).E ∧ (rdTOf I sh CT').U.length ≤ (pOf I sh).E * (pOf I sh).GM ∧
    (rdTOf I sh CT').occ.length ≤ 2 * ((pOf I sh).E * (pOf I sh).GM) ∧
    (rdTOf I sh CT').chs.length ≤ ((pOf I sh).CT + 1) * ((pOf I sh).CT + 1) ∧
    (rdTOf I sh CT').regs.length ≤ 2 * ((pOf I sh).CT + 1) ∧
    (rdTOf I sh CT').ces.length ≤ (pOf I sh).E := by
  subst hCT
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [rdTOf, prepT, edgesOfC_val]; rw [p_E]; exact List.length_filter_le _ _
  · rw [rdT_es1, p_E]; exact es1_len I sh
  · rw [rdT_es2, p_E]; exact es2T_len I sh
  · rw [rdT_U]; exact UT_len I sh
  · rw [rdT_occ]; exact occT_len I sh
  · show (choicesT sh (rdTOf I sh (pOf I sh).CT).ax (rdTOf I sh (pOf I sh).CT).ay).length ≤ _
    apply choicesT_len
    · rw [p_CT]; exact allowedT_length I _ _ _
    · rw [p_CT]; exact allowedT_length I _ _ _
  · rw [rdT_regs, List.length_append, List.length_map, List.length_map]
    have h1 := cbT_length I sh.x
    have h2 := cbT_length I sh.y
    rw [cbT_eq] at h1 h2
    rw [p_CT]; omega
  · rw [rdT_ces]; unfold cesT; rw [List.length_map, p_E]; exact es2T_len I sh

theorem traceT_work_le : (traceC I.org.n (rdTOf I sh (pOf I sh).CT)).work ≤ preE.traceBoundOf (pOf I sh) := by
  obtain ⟨a1, a2, a3, a4, -, a5, -, -⟩ := rdT_lens I sh (pOf I sh).CT rfl
  simp only [traceC, work_mk, preE.traceBoundOf]
  have pn : (pOf I sh).n = I.org.n := rfl
  omega

theorem presup_len_le {S : Catalogue} {r : Request} (hs : shapeOf S r = some sh) : sh.ds.length ≤ sh.φ.size := by
  obtain ⟨_, ha, _, _, _⟩ := shapeOf_spec hs
  exact presupAtoms_length sh.φ sh.ds ha

theorem selT_work_le {S : Catalogue} {r : Request} (hs : shapeOf S r = some sh) (R : Nat) :
    (selectT sh (rdTOf I sh (pOf I sh).CT) I.org.n R).work ≤ (selOwnE (pOf I sh) sh.φ.size).eval := by
  have w := selectT_work_le sh (rdTOf I sh (pOf I sh).CT) I.org.n R
  obtain ⟨-, -, -, a4, a5, a6, a7, a8⟩ := rdT_lens I sh (pOf I sh).CT rfl
  have hds := presup_len_le sh hs
  have hm : (rdTOf I sh (pOf I sh).CT).U.length * ((rdTOf I sh (pOf I sh).CT).occ.length + 3) ≤
      (pOf I sh).E * (pOf I sh).GM * (2 * ((pOf I sh).E * (pOf I sh).GM) + 3) :=
    Nat.mul_le_mul a4 (by omega)
  simp only [selOwnE, EGE, CBE, L, NE.eval_add', NE.eval_mul', NE.eval_ofNat, NE.eval_lit]
  omega

end RunLemmas

/-- **Answered ⇒ correct and within the certificate** (core part, after admission). -/
theorem runCore_answered {S : Catalogue} {I : Input} {r : Request} {sh : Shape} {j fs dl : Nat}
    {ap : AdmP} {B : Nat} {v : Verdict} {pl : DPlan} {C : Nat} {tr : Option Trace}
    (hs : shapeOf S r = some sh) (hfs : fs = sh.φ.size)
    (h : (runCore I sh j fs dl (pOf I sh) (tabC I.org).val (subPairs I.org) I.cands.toArray ap B).val =
      (.answered v pl C, tr)) :
    (∀ σ, ExtendsAt σ S I → v = rSemanticAnswer σ I r) ∧
      (∀ W, W ≤ (prefE (pOf I sh) ap j fs dl).eval →
        W + (runCore I sh j fs dl (pOf I sh) (tabC I.org).val (subPairs I.org) I.cands.toArray ap B).work ≤ C) ∧
      C ≤ B := by
  set p := pOf I sh with hp
  set R1 := min (clampL I.org.n sh.ℓ - 1) I.org.n with hR1
  set pre := gsat (preTE p ap j fs dl R1) with hpre
  by_cases h1 : (decide (cap ≤ B) || decide (B < pre.val)) = true
  · simp [runCore, ← hp, ← hR1, ← hpre, h1] at h
  · have hB : B < cap := by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1; omega
    have hpreB : pre.val ≤ B := by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1; omega
    set rd := rdTOf I sh p.CT with hrd
    by_cases h2 : classB rd = true
    · set sel := selectT sh rd I.org.n (min (clampL I.org.n sh.ℓ) I.org.n) with hsel
      by_cases h3 : B < gAdd pre.val sel.val.cert
      · simp [runCore, ← hp, ← hR1, ← hpre, h1, ← hrd, h2, ← hsel, h3] at h
      · simp only [runCore, ← hp, ← hR1, ← hpre, h1, ← hrd, h2, ← hsel, h3, Bool.false_eq_true,
          ite_false, Bool.not_true, Prod.mk.injEq, TOut.answered.injEq] at h ⊢
        obtain ⟨⟨hv, hpl, hC⟩, _⟩ := h
        subst hv hpl hC
        have hcls := classBT_sound I sh p.CT hs h2
        have hsolve : solveC (shR I.org.n sh) rd I.org.n sel.val.plan sel.val.mt sel.val.mb =
            solveC (shR I.org.n sh) rd I.org.n sel.val.plan (maskTop (occT I sh) (UT I sh).length)
              (maskBot (occT I sh) (UT I sh).length) := by
          cases hpl' : sel.val.plan with
          | valuation => exact solveC_valuation_masks _ _ _ _ _ _ _
          | extremes =>
            obtain ⟨_, e1, e2⟩ := selectT_masks sh rd I.org.n _ hpl'
            rw [e1, e2, hrd, rdT_occ, rdT_U]
        have hok : DPlan.OKT I sh sel.val.plan := by
          cases hpl' : sel.val.plan with
          | valuation => trivial
          | extremes => exact rdT_unate I sh p.CT (selectT_ok sh rd I.org.n _ hpl')
        refine ⟨fun σ hσ => ?_, fun W hW => ?_, by omega⟩
        · rw [hsolve, hrd, solveCT_val I sh p.CT]
          exact evalPossT_correct hcls _ hok _ (rdT_feas I sh p.CT) σ hσ
        · -- the certificate is exact below the cap
          have hcert : sel.val.cert = min cap (solveBound sel.val.plan rd.chs.length sh.ds.length rd.U.length
              (routeW I.org.n (min (clampL I.org.n sh.ℓ) I.org.n) rd.regs.length rd.ces.length rd.cgM)) := by
            rw [hsel, selectT_cert]
          have hpreV : pre.val = min cap (preTE p ap j fs dl R1).eval := gsat_val _
          have hC : gAdd pre.val sel.val.cert = min cap ((preTE p ap j fs dl R1).eval +
              solveBound sel.val.plan rd.chs.length sh.ds.length rd.U.length
                (routeW I.org.n (min (clampL I.org.n sh.ℓ) I.org.n) rd.regs.length rd.ces.length rd.cgM)) := by
            rw [hpreV, hcert, gAdd_eq]
          have hClt : gAdd pre.val sel.val.cert < cap := by omega
          rw [hC] at hClt ⊢
          rw [Nat.min_eq_right (by omega)]
          have w1 : pre.work ≤ 3940 := by
            have h1' := gsat_work (preTE p ap j fs dl R1)
            have h2' := preTE_nodes p ap j fs dl R1
            rw [← hpre] at h1'
            omega
          have w2 : (prepT I sh p.CT (tabC I.org).val (subPairs I.org) I.cands.toArray).work ≤ prepBoundT p R1 :=
            prepT_work_le I sh
          have w3 : (traceC I.org.n rd).work ≤ preE.traceBoundOf p := traceT_work_le I sh
          have w4 : sel.work ≤ (selOwnE p fs).eval := by rw [hfs]; exact selT_work_le I sh hs _
          have hcg : ∀ q ∈ rd.ces, q.2.size ≤ rd.cgM := by
            intro q hq
            have e : rd.cgM = (maxC (fun p : GEdge × CGate => p.2.size) rd.ces).val := rfl
            rw [e]; exact le_maxC (fun p : GEdge × CGate => p.2.size) rd.ces q hq
          have w5 := solveC_work_le (shR I.org.n sh) rd I.org.n sel.val.plan sel.val.mt sel.val.mb rd.cgM hcg
          have e5 : (shR I.org.n sh).ℓ = min (clampL I.org.n sh.ℓ) I.org.n := rfl
          have e6 : (shR I.org.n sh).ds = sh.ds := rfl
          rw [e5, e6] at w5
          have hev : (preTE p ap j fs dl R1).eval = (prefE p ap j fs dl).eval +
              (prepBoundT p R1 + preE.traceBoundOf p + (selOwnE p fs).eval + 4000 + 40) := by
            simp only [preTE, NE.eval_add', NE.eval_ofNat, prepBoundTE_eval, traceE_eval]
          omega
    · simp [runCore, ← hp, ← hR1, ← hpre, h1, ← hrd, h2] at h

section RunT
variable {S : Catalogue} {I : Input} {r : Request} {B : Nat}

/-- The prefix (shape, parameters, admission parameters, admission) is within `prefE`. -/
theorem prefix_work_le {sh : Shape} {j fs dl : Nat} (hs : (shapeT S r).val = some (sh, j, fs, dl)) :
    (shapeT S r).work + (paramsT I sh).work + (admPC I).work + (admT I sh (tabC I.org).val).work + 2 ≤
      (prefE (pOf I sh) (admPC I).val j fs dl).eval := by
  have w0 := shapeT_work hs
  have w1 := paramsT_work_le I sh
  have w3 := admT_work_le I sh
  have e1 : (pOf I sh).subT = subTOf I.org.n (tabC I.org).val := by rw [p_subT, subPairs_len_eq]; rfl
  have e2 : (pOf I sh).muM = muMOf I.org.n (tabC I.org).val := rfl
  have e3 := p_consT I sh
  have e4 := p_GT I sh
  have e5 : (pOf I sh).n = I.org.n := rfl
  have e6 : (pOf I sh).cl = I.cands.length := rfl
  have e7 : (pOf I sh).R = I.reports.length := rfl
  have e8 : (pOf I sh).nC = I.constraints.length := rfl
  have e9 : (pOf I sh).E = sh.edges.length := rfl
  have e11 : (admPC I).val.nL = I.laws.length := rfl
  have e12 : (admPC I).val.lawT = lawTOf I := rfl
  have e13 : (admPC I).val.hE = I.org.H.edge.length := rfl
  have w3' : (admT I sh (tabC I.org).val).work ≤ (admE (pOf I sh).n (pOf I sh).subT (pOf I sh).muM
      (pOf I sh).cl (pOf I sh).R (pOf I sh).nC (pOf I sh).consT (admPC I).val.nL (admPC I).val.lawT
      (pOf I sh).E (admPC I).val.hE (pOf I sh).GT (pOf I sh).GM).eval := by
    simpa only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e11, e12, e13] using w3
  clear w3
  have e10 : (admPC I).work = (admPE (admPC I).val).eval := by
    simp only [admPC, admPE, L, NE.eval_add', NE.eval_mul', NE.eval_ofNat, NE.eval_lit]
  simp only [prefE, NE.eval_add', NE.eval_ofNat, shapeE, L, NE.eval_mul', NE.eval_lit, paramsE_eval,
    e11, e12, e13] at w3' ⊢
  omega

/-- **The certified T-route is correct and within its certificate.**  If the run answers, its
verdict is the original request's semantic answer under every completion of the catalogue, the
whole run's counted work — shape recognition, parameter pass, organization and supply admission,
certificate construction, preparation, trace, plan selection and solving — is at most `C`, and
`C ≤ B`.  *Meaning of the counter*: derived in model P for organization/formula admission and
the cone; input reading (`tabC`, `compTabC`) and the other stages, those of `Ops`, are
annotations (`Combined.CostAudit`, §2).  Not a machine-cost theorem. -/
theorem runT_answered {v : Verdict} {pl : DPlan} {C : Nat} {tr : Option Trace}
    (h : (runT S I r B).val = (.answered v pl C, tr)) :
    (∀ σ, ExtendsAt σ S I → v = rSemanticAnswer σ I r) ∧ (runT S I r B).work ≤ C ∧ C ≤ B := by
  unfold runT at h ⊢
  dsimp only at h ⊢
  rcases hs : (shapeT S r).val with _ | ⟨sh, j, fs, dl⟩
  · (try rw [hs] at h); simp at h
  · (try rw [hs] at h)
    dsimp only at h ⊢
    obtain ⟨hsh, hfs, _⟩ := shapeT_some hs
    obtain ⟨ht, hps, hT⟩ := paramsC_snd I sh
    have hp : (paramsT I sh).val.1 = pOf I sh := rfl
    rw [paramsT_val, ht, hps, hT] at h ⊢
    rw [← paramsT_val, hp] at h ⊢
    rcases ha : (admT I sh (tabC I.org).val).val with _ | ns
    · (try rw [ha] at h)
      dsimp only at h ⊢
      obtain ⟨hc, hw, hB⟩ := runCore_answered hsh hfs h
      refine ⟨hc, ?_, hB⟩
      have := hw _ (prefix_work_le hs)
      omega
    · (try rw [ha] at h); simp at h

theorem runCore_work_le {sh : Shape} {j fs dl : Nat} {ap : AdmP} (hs : shapeOf S r = some sh)
    (hfs : fs = sh.φ.size) (W : Nat) (hW : W ≤ (prefE (pOf I sh) ap j fs dl).eval) :
    W + (runCore I sh j fs dl (pOf I sh) (tabC I.org).val (subPairs I.org) I.cands.toArray ap B).work ≤
      max B ((prefE (pOf I sh) ap j fs dl).eval + 3953) := by
  set p := pOf I sh with hp
  set R1 := min (clampL I.org.n sh.ℓ - 1) I.org.n with hR1
  set pre := gsat (preTE p ap j fs dl R1) with hpre
  have w1 : pre.work ≤ 3940 := by
    have h1' := gsat_work (preTE p ap j fs dl R1)
    have h2' := preTE_nodes p ap j fs dl R1
    rw [← hpre] at h1'
    omega
  by_cases h1 : (decide (cap ≤ B) || decide (B < pre.val)) = true
  · have e : (runCore I sh j fs dl p (tabC I.org).val (subPairs I.org) I.cands.toArray ap B).work = pre.work + 13 := by
      simp [runCore, ← hp, ← hR1, ← hpre, h1]
    rw [e]; omega
  · have hB : B < cap := by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1; omega
    have hpreB : pre.val ≤ B := by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1; omega
    have hpreE : pre.val = (preTE p ap j fs dl R1).eval := by
      have := gsat_val (preTE p ap j fs dl R1); rw [← hpre] at this; omega
    have hev : (preTE p ap j fs dl R1).eval = (prefE p ap j fs dl).eval +
        (prepBoundT p R1 + preE.traceBoundOf p + (selOwnE p fs).eval + 4000 + 40) := by
      simp only [preTE, NE.eval_add', NE.eval_ofNat, prepBoundTE_eval, traceE_eval]
    set rd := rdTOf I sh p.CT with hrd
    have w2 : (prepT I sh p.CT (tabC I.org).val (subPairs I.org) I.cands.toArray).work ≤ prepBoundT p R1 :=
      prepT_work_le I sh
    have w3 : (traceC I.org.n rd).work ≤ preE.traceBoundOf p := traceT_work_le I sh
    by_cases h2 : classB rd = true
    · set sel := selectT sh rd I.org.n (min (clampL I.org.n sh.ℓ) I.org.n) with hsel
      have w4 : sel.work ≤ (selOwnE p fs).eval := by rw [hfs]; exact selT_work_le I sh hs _
      by_cases h3 : B < gAdd pre.val sel.val.cert
      · have e : (runCore I sh j fs dl p (tabC I.org).val (subPairs I.org) I.cands.toArray ap B).work =
            pre.work + (prepT I sh p.CT (tabC I.org).val (subPairs I.org) I.cands.toArray).work +
            (traceC I.org.n rd).work + sel.work + 22 := by
          simp [runCore, ← hp, ← hR1, ← hpre, h1, ← hrd, h2, ← hsel, h3]
        rw [e]; omega
      · cases hv : (runCore I sh j fs dl p (tabC I.org).val (subPairs I.org) I.cands.toArray ap B).val with
        | mk res tr =>
          cases res with
          | answered v pl C =>
            have hra := runCore_answered hs hfs hv
            have h4 : W + (runCore I sh j fs dl p (tabC I.org).val (subPairs I.org) I.cands.toArray ap B).work ≤ C :=
              hra.2.1 W hW
            have h5 := hra.2.2
            omega
          | blocked ns => simp [runCore, ← hp, ← hR1, ← hpre, h1, ← hrd, h2, ← hsel, h3] at hv
          | outOfClass why => simp [runCore, ← hp, ← hR1, ← hpre, h1, ← hrd, h2, ← hsel, h3] at hv
          | notCertified st C B' => simp [runCore, ← hp, ← hR1, ← hpre, h1, ← hrd, h2, ← hsel, h3] at hv
    · have e : (runCore I sh j fs dl p (tabC I.org).val (subPairs I.org) I.cands.toArray ap B).work =
          pre.work + (prepT I sh p.CT (tabC I.org).val (subPairs I.org) I.cands.toArray).work +
          (traceC I.org.n rd).work + 18 := by
        simp [runCore, ← hp, ← hR1, ← hpre, h1, ← hrd, h2]
      rw [e]; omega

/-- **Refusal contract**: once the shape is recognised the
counted work is at most `max B (prefE + 3953)`.  Admission is **unconditional**: every run,
including a refusal at allowance `0`, pays the whole admission prefix (`prefE`: shape,
parameters, the `Θ(n³)` descendant DP, disjointness, atomic disjointness, laws), independently of
`B`.  This is the price of the precedence "malformed / missing supply before resource".  A
refusal *after* the preflight never costs more than `B`. -/
theorem runT_work_le {sh : Shape} {j fs dl : Nat} (hs : (shapeT S r).val = some (sh, j, fs, dl)) :
    (runT S I r B).work ≤ max B ((prefE (pOf I sh) (admPC I).val j fs dl).eval + 3953) := by
  obtain ⟨hsh, hfs, _⟩ := shapeT_some hs
  have hpw := prefix_work_le (I := I) hs
  unfold runT
  dsimp only
  rw [hs]
  dsimp only
  obtain ⟨ht, hps, hT⟩ := paramsC_snd I sh
  have hp : (paramsT I sh).val.1 = pOf I sh := rfl
  rw [paramsT_val, ht, hps, hT, ← paramsT_val, hp]
  rcases ha : (admT I sh (tabC I.org).val).val with _ | ns
  · dsimp only
    have := runCore_work_le (B := B) (ap := (admPC I).val) hsh hfs _ hpw
    omega
  · dsimp only
    omega

/-- `runCore` never reports an admission outcome. -/
theorem runCore_not_blocked {sh : Shape} {j fs dl : Nat} {p : Params} {t : Tab} {ps : List (Nat × Nat)}
    {Tarr : Array (List (Option Nat))} {ap : AdmP} (ns : List PNeed) :
    (runCore I sh j fs dl p t ps Tarr ap B).val.1 ≠ .blocked ns := by
  unfold runCore
  dsimp only
  split
  · simp
  · split
    · simp
    · split <;> simp

/-! ### Agreement and precedence with the preparation route `Prep.prepare` -/

/-- **Blocked outcomes coincide with those of `Prep.prepare`**, need list included. -/
theorem runT_blocked_iff (ns : List PNeed) :
    (runT S I r B).val.1 = .blocked ns ↔ (∃ sh, shapeOf S r = some sh) ∧ prepare S I r = .blocked ns := by
  unfold runT
  dsimp only
  rcases hs : (shapeT S r).val with _ | ⟨sh, j, fs, dl⟩
  · simp only [TOut.outOfClass.injEq, reduceCtorEq, false_iff, not_and]
    intro ⟨sh, hsh⟩
    have := shapeT_none.mp hs
    rw [this] at hsh; cases hsh
  · obtain ⟨hsh, _, _⟩ := shapeT_some hs
    dsimp only
    obtain ⟨ht, _, _⟩ := paramsC_snd I sh
    rw [paramsT_val, ht]
    have hprep := prepare_eq_admT (S := S) (r := r) (I := I) hsh
    rcases ha : (admT I sh (tabC I.org).val).val with _ | ns'
    · dsimp only
      rw [ha] at hprep
      simp only [hprep, reduceCtorEq, and_false, iff_false]
      exact runCore_not_blocked ns
    · dsimp only
      rw [ha] at hprep
      simp only [hprep, TOut.blocked.injEq, Prep.Result.blocked.injEq]
      exact ⟨fun h => ⟨⟨sh, hsh⟩, h⟩, fun h => h.2⟩

/-- **Malformed input takes precedence over everything else** on the supported shape, whatever
the allowance: the result is `[inputMalformed]`, as in `Prep.prepare`. -/
theorem runT_malformed {sh : Shape} (hs : shapeOf S r = some sh) (hwf : I.checkWF = false) :
    (runT S I r B).val.1 = .blocked [.inputMalformed] := by
  rw [runT_blocked_iff]
  refine ⟨⟨sh, hs⟩, ?_⟩
  rw [prepare_shape hs, hwf]
  rfl

/-- **Every non-admission outcome on the supported shape (answer, class refusal, resource
refusal) is reached only for a request that `Prep.prepare` prepares**: a refusal never
masks a malformed input or a missing/defective supply. -/
theorem runT_not_blocked_ready {sh : Shape} (hs : shapeOf S r = some sh)
    (h : ∀ ns, (runT S I r B).val.1 ≠ .blocked ns) : prepare S I r = .ready (elabQ S I r) := by
  have hprep := prepare_eq_admT (S := S) (r := r) (I := I) hs
  rcases ha : (admT I sh (tabC I.org).val).val with _ | ns
  · rw [ha] at hprep; exact hprep
  · rw [ha] at hprep
    exact absurd ((runT_blocked_iff ns).mpr ⟨⟨sh, hs⟩, hprep⟩) (h ns)

/-- **Answer parity (value-level / semantic)**: when the T-route answers, the *value* of
`prepare` is `ready q` and the *value* of `Cascade.Reference.run I (.polar q) none` is the same verdict.
This is not executable or resource parity: on DAG organizations or large bounds `prepare` and
`Cascade.Reference.run` may be infeasible to evaluate. -/
theorem runT_answered_parity {v : Verdict} {pl : DPlan} {C : Nat} {tr : Option Trace}
    (h : (runT S I r B).val = (.answered v pl C, tr)) :
    ∃ q, prepare S I r = .ready q ∧ Cascade.Reference.run I (.polar q) none = .verdict v := by
  have hshape : ∃ sh, shapeOf S r = some sh := by
    unfold runT at h
    dsimp only at h
    rcases hs : (shapeT S r).val with _ | ⟨sh, j, fs, dl⟩
    · (try rw [hs] at h); simp at h
    · exact ⟨sh, (shapeT_some hs).1⟩
  obtain ⟨sh, hs⟩ := hshape
  have hnb : ∀ ns, (runT S I r B).val.1 ≠ .blocked ns := by intro ns e; rw [h] at e; cases e
  have hready := runT_not_blocked_ready hs hnb
  refine ⟨_, hready, ?_⟩
  obtain ⟨σ, hσ⟩ := exists_extends S
  rw [prepare_then_run hready σ (hσ.at I), (runT_answered h).1 σ (hσ.at I)]

end RunT

/-! ## 15. Certificate form, ranges, the ℓ-free envelope -/

section Envelope
variable {S : Catalogue} {I : Input} {r : Request} {B : Nat}

/-- **The certificate of an answered run, exactly**: the preflight expression on
`R1 = min (clampL n ℓ - 1) n` rounds plus the chosen plan's certificate on
`R2 = min (clampL n ℓ) n` reach rounds (no saturation occurs, since `C ≤ B < cap`). -/
theorem runCore_cert {sh : Shape} {j fs dl : Nat} {ap : AdmP} {v : Verdict} {pl : DPlan} {C : Nat}
    {tr : Option Trace}
    (h : (runCore I sh j fs dl (pOf I sh) (tabC I.org).val (subPairs I.org) I.cands.toArray ap B).val =
      (.answered v pl C, tr)) :
    C = (preTE (pOf I sh) ap j fs dl (min (clampL I.org.n sh.ℓ - 1) I.org.n)).eval +
      solveBound pl (rdTOf I sh (pOf I sh).CT).chs.length sh.ds.length (rdTOf I sh (pOf I sh).CT).U.length
        (routeW I.org.n (min (clampL I.org.n sh.ℓ) I.org.n) (rdTOf I sh (pOf I sh).CT).regs.length
          (rdTOf I sh (pOf I sh).CT).ces.length (rdTOf I sh (pOf I sh).CT).cgM) ∧
    (pl = .valuation ∨ ((rdTOf I sh (pOf I sh).CT).U.length < 62 ∧ pl = .extremes)) ∧
    C ≤ B ∧ B < cap := by
  set p := pOf I sh with hp
  set R1 := min (clampL I.org.n sh.ℓ - 1) I.org.n with hR1
  set pre := gsat (preTE p ap j fs dl R1) with hpre
  by_cases h1 : (decide (cap ≤ B) || decide (B < pre.val)) = true
  · simp [runCore, ← hp, ← hR1, ← hpre, h1] at h
  · have hB : B < cap := by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1; omega
    set rd := rdTOf I sh p.CT with hrd
    by_cases h2 : classB rd = true
    · set sel := selectT sh rd I.org.n (min (clampL I.org.n sh.ℓ) I.org.n) with hsel
      by_cases h3 : B < gAdd pre.val sel.val.cert
      · simp [runCore, ← hp, ← hR1, ← hpre, h1, ← hrd, h2, ← hsel, h3] at h
      · simp only [runCore, ← hp, ← hR1, ← hpre, h1, ← hrd, h2, ← hsel, h3, Bool.false_eq_true,
          ite_false, Bool.not_true, Prod.mk.injEq, TOut.answered.injEq] at h
        obtain ⟨⟨_, hpl, hC⟩, _⟩ := h
        subst hpl hC
        have hcert : sel.val.cert = min cap (solveBound sel.val.plan rd.chs.length sh.ds.length rd.U.length
            (routeW I.org.n (min (clampL I.org.n sh.ℓ) I.org.n) rd.regs.length rd.ces.length rd.cgM)) := by
          rw [hsel, selectT_cert]
        have hpreV : pre.val = min cap (preTE p ap j fs dl R1).eval := gsat_val _
        have hC : gAdd pre.val sel.val.cert = min cap ((preTE p ap j fs dl R1).eval +
            solveBound sel.val.plan rd.chs.length sh.ds.length rd.U.length
              (routeW I.org.n (min (clampL I.org.n sh.ℓ) I.org.n) rd.regs.length rd.ces.length rd.cgM)) := by
          rw [hpreV, hcert, gAdd_eq]
        refine ⟨?_, ?_, by omega, hB⟩
        · rw [hC]; apply Nat.min_eq_right; omega
        · cases hpl' : sel.val.plan with
          | valuation => exact Or.inl rfl
          | extremes => exact Or.inr ⟨(selectT_masks sh rd I.org.n _ hpl').1, rfl⟩
    · simp [runCore, ← hp, ← hR1, ← hpre, h1, ← hrd, h2] at h

/-- **Word range of the masks of an answered run**: fewer than 62 unsettled variables, or
the valuation plan on an input with no endpoint choices (no mask is tested).  A larger variable
count saturates the valuation certificate at `cap`, which exceeds every admissible allowance. -/
theorem runCore_wordRange {sh : Shape} {j fs dl : Nat} {ap : AdmP} {v : Verdict} {pl : DPlan} {C : Nat}
    {tr : Option Trace}
    (h : (runCore I sh j fs dl (pOf I sh) (tabC I.org).val (subPairs I.org) I.cands.toArray ap B).val =
      (.answered v pl C, tr)) :
    (UT I sh).length < 62 ∨ (pl = .valuation ∧ choices I sh = []) := by
  obtain ⟨hC, hpl, hCB, hB⟩ := runCore_cert h
  have hU : (rdTOf I sh (pOf I sh).CT).U = UT I sh := rdT_U I sh _
  have hch : (rdTOf I sh (pOf I sh).CT).chs = choices I sh := rdT_chs I sh _
  rcases hpl with rfl | ⟨hg, _⟩
  · by_cases hg : (UT I sh).length < 62
    · exact Or.inl hg
    · right
      refine ⟨rfl, ?_⟩
      rw [← hch]
      cases hc : (rdTOf I sh (pOf I sh).CT).chs with
      | nil => rfl
      | cons c cs =>
        exfalso
        have hpow : cap ≤ 2 ^ (rdTOf I sh (pOf I sh).CT).U.length := by
          rw [hU]; unfold cap; exact Nat.pow_le_pow_right (by omega) (by omega)
        have hbig : cap ≤ solveBound .valuation (rdTOf I sh (pOf I sh).CT).chs.length sh.ds.length
            (rdTOf I sh (pOf I sh).CT).U.length (routeW I.org.n (min (clampL I.org.n sh.ℓ) I.org.n)
              (rdTOf I sh (pOf I sh).CT).regs.length (rdTOf I sh (pOf I sh).CT).ces.length
              (rdTOf I sh (pOf I sh).CT).cgM) := by
          simp only [solveBound, testW]
          rw [hc, List.length_cons]
          set w := routeW I.org.n (min (clampL I.org.n sh.ℓ) I.org.n) (rdTOf I sh (pOf I sh).CT).regs.length
            (rdTOf I sh (pOf I sh).CT).ces.length (rdTOf I sh (pOf I sh).CT).cgM
          have : 2 ^ (rdTOf I sh (pOf I sh).CT).U.length ≤ 2 ^ (rdTOf I sh (pOf I sh).CT).U.length * (w + 1) :=
            Nat.le_mul_of_pos_right _ (by omega)
          have : (cs.length + 1) * (sh.ds.length + 2 + (2 ^ (rdTOf I sh (pOf I sh).CT).U.length * (w + 1) + 1) + 1) ≥
              2 ^ (rdTOf I sh (pOf I sh).CT).U.length := by
            calc 2 ^ (rdTOf I sh (pOf I sh).CT).U.length
                ≤ sh.ds.length + 2 + (2 ^ (rdTOf I sh (pOf I sh).CT).U.length * (w + 1) + 1) + 1 := by omega
              _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
          omega
        omega
  · exact Or.inl (hU ▸ hg)

theorem prepBoundT_mono (p : Params) {R R' : Nat} (h : R ≤ R') : prepBoundT p R ≤ prepBoundT p R' := by
  have : pbTcone p R ≤ pbTcone p R' := by unfold pbTcone; gcongr
  simp only [prepBoundT]; omega

theorem routeW_mono {n R R' a a' b b' c c' : Nat} (hR : R ≤ R') (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    routeW n R a b c ≤ routeW n R' a' b' c' := by
  unfold routeW; gcongr

theorem solveBound_mono {p : DPlan} {a a' b b' g g' w w' : Nat} (ha : a ≤ a') (hb : b ≤ b') (hg : g ≤ g')
    (hw : w ≤ w') : solveBound p a b g w ≤ solveBound .valuation a' b' g' w' := by
  have ht : testW p g w ≤ testW .valuation g' w' := by
    cases p with
    | valuation =>
      simp only [testW]
      have : 2 ^ g ≤ 2 ^ g' := Nat.pow_le_pow_right (by omega) hg
      gcongr
    | extremes =>
      simp only [testW]
      calc w ≤ w' := hw
        _ ≤ 1 * (w' + 1) := by omega
        _ ≤ 2 ^ g' * (w' + 1) := Nat.mul_le_mul_right _ (Nat.one_le_two_pow)
        _ ≤ 2 ^ g' * (w' + 1) + 1 := by omega
  unfold solveBound; gcongr

/-- **The ℓ-free envelope.**  The certificate of every answered run is at most an expression in
the input parameters, the lookup position and the presupposition sizes, **with `n` in place of
every round count**: it does not mention the route bound `ℓ`.  (Exponential in `E·GM` through
the valuation plan's `2^g`; uniform in `ℓ`.) -/
theorem runT_cert_env {sh : Shape} {j fs dl : Nat} {v : Verdict} {pl : DPlan} {C : Nat} {tr : Option Trace}
    (hs : (shapeT S r).val = some (sh, j, fs, dl)) (h : (runT S I r B).val = (.answered v pl C, tr)) :
    C ≤ (preTE (pOf I sh) (admPC I).val j fs dl I.org.n).eval +
      solveBound .valuation (((pOf I sh).CT + 1) * ((pOf I sh).CT + 1)) fs ((pOf I sh).E * (pOf I sh).GM)
        (routeW I.org.n I.org.n (2 * ((pOf I sh).CT + 1)) (pOf I sh).E (2 * (pOf I sh).GM)) := by
  obtain ⟨hsh, hfs, _⟩ := shapeT_some hs
  unfold runT at h
  dsimp only at h
  (try rw [hs] at h)
  dsimp only at h
  obtain ⟨ht, hps, hT⟩ := paramsC_snd I sh
  have hp : (paramsT I sh).val.1 = pOf I sh := rfl
  rw [paramsT_val, ht, hps, hT, ← paramsT_val, hp] at h
  rcases ha : (admT I sh (tabC I.org).val).val with _ | ns
  · (try rw [ha] at h)
    dsimp only at h
    obtain ⟨hC, -, -, -⟩ := runCore_cert h
    rw [hC]
    obtain ⟨-, -, -, a4, -, a6, a7, a8⟩ := rdT_lens I sh (pOf I sh).CT rfl
    have hds := presup_len_le sh hsh
    have hcg : (rdTOf I sh (pOf I sh).CT).cgM ≤ 2 * (pOf I sh).GM := by
      show (maxC (fun p : GEdge × CGate => p.2.size) (rdTOf I sh (pOf I sh).CT).ces).val ≤ _
      rw [rdT_ces]
      unfold maxC
      simp only [val_mk]
      have key : ∀ (l : List (GEdge × CGate)) (m : Nat), m ≤ 2 * (pOf I sh).GM →
          (∀ q ∈ l, q.2.size ≤ 2 * (pOf I sh).GM) →
          l.foldl (fun m a => max m a.2.size) m ≤ 2 * (pOf I sh).GM := by
        intro l
        induction l with
        | nil => intro m hm _; exact hm
        | cons a l ih =>
          intro m hm hl
          simp only [List.foldl_cons]
          exact ih _ (max_le hm (hl a (by simp))) (fun q hq => hl q (by simp [hq]))
      exact key _ 0 (Nat.zero_le _) (cesT_size I sh)
    have e1 : (preTE (pOf I sh) (admPC I).val j fs dl (min (clampL I.org.n sh.ℓ - 1) I.org.n)).eval ≤
        (preTE (pOf I sh) (admPC I).val j fs dl I.org.n).eval := by
      simp only [preTE, NE.eval_add', NE.eval_ofNat, prepBoundTE_eval]
      have := prepBoundT_mono (pOf I sh) (show min (clampL I.org.n sh.ℓ - 1) I.org.n ≤ I.org.n from Nat.min_le_right _ _)
      omega
    have e2 := solveBound_mono (p := pl) a6 (show sh.ds.length ≤ fs by omega) a4
      (routeW_mono (n := I.org.n) (R := min (clampL I.org.n sh.ℓ) I.org.n) (R' := I.org.n)
        (Nat.min_le_right _ _) a7 a8 hcg)
    omega
  · (try rw [ha] at h); simp at h

end Envelope

/-! ## 16. Empty views and vacuity, clamp invariance -/

/-- **A valid empty T-view is a semantic "no"** (never `yes`): on the original request, no
admissible world answers yes.  Vacuity (`ℓ = 0`, or no admitted supplied edge) is instead a
defective supply, decided on the **original** supply by admission (`prepare_shape`). -/
theorem empty_viewT_not_yes {S : Catalogue} {I : Input} {r : Request} {sh : Shape} {h : Array Nat}
    (hc : ClassT S I r sh h) (hE : es2T I sh = []) (σ : SlotInterp) (hσ : ExtendsAt σ S I) :
    ¬ RPossible σ I r .yes := by
  rintro ⟨W, hW, hans⟩
  rw [rAnswer_eq_ansAtT hc σ hσ hW _ (agree_worldT hc.fixed hW)] at hans
  unfold ansAtT at hans
  split at hans
  · split at hans
    · rename_i _ hr
      unfold routeOptT at hr
      split at hr
      · unfold routeT at hr; rw [hE, routeGCap_nil] at hr; cases hr
      · cases hr
    · cases hans
  · cases hans

theorem clampL_idem (n ℓ : Nat) : clampL n (clampL n ℓ) = clampL n ℓ := by unfold clampL; omega

/-- **Clamp invariance (representation and resource equality)**: the core run on a shape whose
bound is already clamped is *the same computation* — same result, same counted work.  So every
bound `ℓ ≥ 2n + 1` gives literally the run at `2n + 1`. -/
theorem runCore_clamp (I : Input) (sh : Shape) (j fs dl : Nat) (p : Params) (t : Tab)
    (ps : List (Nat × Nat)) (Tarr : Array (List (Option Nat))) (ap : AdmP) (B : Nat) :
    runCore I { sh with ℓ := clampL I.org.n sh.ℓ } j fs dl p t ps Tarr ap B =
      runCore I sh j fs dl p t ps Tarr ap B := by
  simp only [runCore, prepT, shR, selectT, clampL_idem]
  rfl

/-! ## 18. Independence of the catalogue tail -/

theorem shapeC_tail (n : Nat) (s : Supply) (S1 S2 : Catalogue) (φ : Fml) (x y : Nat) :
    shapeC ((n, s) :: S1) ⟨.base φ, .slot n [.d x, .d y]⟩ = shapeC ((n, s) :: S2) ⟨.base φ, .slot n [.d x, .d y]⟩ := by
  simp only [shapeC, lookupC, findC, beq_self_eq_true, ite_true]

theorem shapeT_tail (n : Nat) (s : Supply) (S1 S2 : Catalogue) (φ : Fml) (x y : Nat) :
    shapeT ((n, s) :: S1) ⟨.base φ, .slot n [.d x, .d y]⟩ = shapeT ((n, s) :: S2) ⟨.base φ, .slot n [.d x, .d y]⟩ := by
  have hc := shapeC_tail n s S1 S2 φ x y
  unfold shapeT
  rw [hc]
  dsimp only
  cases hv : (shapeC ((n, s) :: S2) ⟨.base φ, .slot n [.d x, .d y]⟩).val with
  | none => rfl
  | some sh =>
    have hsh : shapeOf ((n, s) :: S2) ⟨.base φ, .slot n [.d x, .d y]⟩ = some sh := hv
    obtain ⟨_, _, _, hb, _⟩ := shapeOf_spec hsh
    have hn : sh.name = n := by
      simp only [RFml.slot.injEq] at hb
      exact hb.1.symm
    simp only [findIdxC, hn, beq_self_eq_true, ite_true]

/-- **The T-route never reads the catalogue past the first matching entry**: result, trace and
counted work are identical for every tail.  (The preflight of `Ops.runC` evaluates
`S.length`.) -/
theorem runT_tail (n : Nat) (s : Supply) (S1 S2 : Catalogue) (φ : Fml) (x y : Nat) (I : Input) (B : Nat) :
    runT ((n, s) :: S1) I ⟨.base φ, .slot n [.d x, .d y]⟩ B = runT ((n, s) :: S2) I ⟨.base φ, .slot n [.d x, .d y]⟩ B := by
  unfold runT
  rw [shapeT_tail n s S1 S2 φ x y]

/-! ### The match at any position -/

theorem findC_append_none {α : Type} (p : α → Bool) (L : List α) :
    ∀ (S0 : List α), (∀ a ∈ S0, p a = false) →
      findC p (S0 ++ L) = ⟨(findC p L).val, (findC p L).work + S0.length⟩
  | [], _ => rfl
  | a :: S0, h => by
    have ih := findC_append_none p L S0 (fun b hb => h b (by simp [hb]))
    simp only [List.cons_append, findC, h a (by simp), Bool.false_eq_true, ite_false, ih,
      List.length_cons, Costed.mk.injEq, true_and]
    omega

theorem findIdxC_append_none {α : Type} (p : α → Bool) (L : List α) :
    ∀ (S0 : List α) (i : Nat), (∀ a ∈ S0, p a = false) →
      findIdxC p (S0 ++ L) i = ⟨(findIdxC p L (i + S0.length)).val, (findIdxC p L (i + S0.length)).work + S0.length⟩
  | [], i, _ => rfl
  | a :: S0, i, h => by
    have ih := findIdxC_append_none p L S0 (i + 1) (fun b hb => h b (by simp [hb]))
    simp only [List.cons_append, findIdxC, h a (by simp), Bool.false_eq_true, ite_false, ih,
      List.length_cons, Costed.mk.injEq]
    rw [show i + 1 + S0.length = i + (S0.length + 1) by omega]
    exact ⟨rfl, by omega⟩

theorem shapeC_tail_gen (S0 : Catalogue) (n : Nat) (s : Supply) (S1 S2 : Catalogue) (φ : Fml) (x y : Nat)
    (h0 : ∀ q ∈ S0, q.1 ≠ n) :
    shapeC (S0 ++ (n, s) :: S1) ⟨.base φ, .slot n [.d x, .d y]⟩ =
      shapeC (S0 ++ (n, s) :: S2) ⟨.base φ, .slot n [.d x, .d y]⟩ := by
  have h0' : ∀ q ∈ S0, (fun p : Nat × Supply => p.1 == n) q = false := fun q hq => by simpa using h0 q hq
  simp only [shapeC, lookupC, findC_append_none _ _ S0 h0', findC, beq_self_eq_true, ite_true]

theorem shapeT_tail_gen (S0 : Catalogue) (n : Nat) (s : Supply) (S1 S2 : Catalogue) (φ : Fml) (x y : Nat)
    (h0 : ∀ q ∈ S0, q.1 ≠ n) :
    shapeT (S0 ++ (n, s) :: S1) ⟨.base φ, .slot n [.d x, .d y]⟩ =
      shapeT (S0 ++ (n, s) :: S2) ⟨.base φ, .slot n [.d x, .d y]⟩ := by
  have hc := shapeC_tail_gen S0 n s S1 S2 φ x y h0
  unfold shapeT
  rw [hc]
  dsimp only
  cases hv : (shapeC (S0 ++ (n, s) :: S2) ⟨.base φ, .slot n [.d x, .d y]⟩).val with
  | none => rfl
  | some sh =>
    have hsh : shapeOf (S0 ++ (n, s) :: S2) ⟨.base φ, .slot n [.d x, .d y]⟩ = some sh := hv
    obtain ⟨_, _, _, hb, _⟩ := shapeOf_spec hsh
    have hn : sh.name = n := by
      simp only [RFml.slot.injEq] at hb
      exact hb.1.symm
    have h0' : ∀ q ∈ S0, (fun p : Nat × Supply => p.1 == sh.name) q = false := fun q hq => by
      simpa [hn] using h0 q hq
    dsimp only
    rw [findIdxC_append_none _ _ S0 0 h0', findIdxC_append_none _ _ S0 0 h0']
    simp only [findIdxC, hn, beq_self_eq_true, ite_true]

/-- **Catalogue-tail independence, general position**: the T-route never reads the catalogue
past the first entry named by the request's slot, wherever that entry is; result, trace and
counted work are identical for every tail. -/
theorem runT_tail_gen (S0 : Catalogue) (n : Nat) (s : Supply) (S1 S2 : Catalogue) (φ : Fml) (x y : Nat)
    (h0 : ∀ q ∈ S0, q.1 ≠ n) (I : Input) (B : Nat) :
    runT (S0 ++ (n, s) :: S1) I ⟨.base φ, .slot n [.d x, .d y]⟩ B =
      runT (S0 ++ (n, s) :: S2) I ⟨.base φ, .slot n [.d x, .d y]⟩ B := by
  unfold runT
  rw [shapeT_tail_gen S0 n s S1 S2 φ x y h0]

/-! ## 19. Clamp invariance at the level of `runT` -/

/-- Everything `runT` does after shape recognition. -/
def runTFrom (I : Input) (sh : Shape) (j fs dl B : Nat) : Costed (TOut × Option Trace) :=
  let pc := paramsT I sh
  let ap := admPC I
  let ad := admT I sh pc.val.2.1
  match ad.val with
  | some ns => ⟨(.blocked ns, none), pc.work + ap.work + ad.work + 2⟩
  | none =>
    let c := runCore I sh j fs dl pc.val.1 pc.val.2.1 pc.val.2.2.1 pc.val.2.2.2 ap.val B
    ⟨c.val, pc.work + ap.work + ad.work + c.work + 2⟩

theorem runT_eq_from {S : Catalogue} {I : Input} {r : Request} {B : Nat} {sh : Shape} {j fs dl : Nat}
    (h : (shapeT S r).val = some (sh, j, fs, dl)) :
    (runT S I r B).val = (runTFrom I sh j fs dl B).val ∧
      (runT S I r B).work = (shapeT S r).work + (runTFrom I sh j fs dl B).work := by
  unfold runT runTFrom
  dsimp only
  rw [h]
  dsimp only
  cases (admT I sh (paramsT I sh).val.2.1).val with
  | none => exact ⟨rfl, by simp only; omega⟩
  | some ns => exact ⟨rfl, by simp only; omega⟩

/-- The core does not read the parameter record's bound field. -/
theorem runCore_pℓ (I : Input) (sh : Shape) (j fs dl : Nat) (p : Params) (x : Nat) (t : Tab)
    (ps : List (Nat × Nat)) (Tarr : Array (List (Option Nat))) (ap : AdmP) (B : Nat) :
    runCore I sh j fs dl { p with ℓ := x } t ps Tarr ap B = runCore I sh j fs dl p t ps Tarr ap B := rfl

/-- **Clamp invariance of the whole post-shape run** (value and counted work): for `ℓ ≥ 1` the
run on the shape whose bound is `clampL n ℓ` is the same computation.  Admission reads the bound
only through `ℓ = 0`, and `clampL n ℓ = 0 ↔ ℓ = 0`. -/
theorem runTFrom_clamp (I : Input) (sh : Shape) (j fs dl B : Nat) (h1 : 1 ≤ sh.ℓ) :
    runTFrom I { sh with ℓ := clampL I.org.n sh.ℓ } j fs dl B = runTFrom I sh j fs dl B := by
  have hz : (clampL I.org.n sh.ℓ = 0) = (sh.ℓ = 0) := by apply propext; unfold clampL; omega
  have hadm : admT I { sh with ℓ := clampL I.org.n sh.ℓ } (tabC I.org).val = admT I sh (tabC I.org).val := by
    simp only [admT, supplyProblemsC, vacuityC, hz]
    rfl
  have hpar : paramsT I { sh with ℓ := clampL I.org.n sh.ℓ } =
      ⟨({ (paramsT I sh).val.1 with ℓ := clampL I.org.n sh.ℓ }, (paramsT I sh).val.2), (paramsT I sh).work⟩ := rfl
  have ht : (paramsT I sh).val.2.1 = (tabC I.org).val := (paramsC_snd I sh).1
  unfold runTFrom
  rw [hpar]
  dsimp only
  rw [ht, hadm]
  cases (admT I sh (tabC I.org).val).val with
  | some ns => rfl
  | none =>
    dsimp only
    rw [runCore_pℓ, runCore_clamp]

/-- **Clamp invariance at the level of `runT`.**  Two requests whose recognised shapes differ only
in the bound, with equal clamps and both bounds `≥ 1` (e.g. any two bounds `≥ 2n + 1`), give the
same outcome, and their counted works differ only by their shape-recognition works. -/
theorem runT_clamp {S S' : Catalogue} {I : Input} {r r' : Request} {B : Nat} {sh : Shape} {ℓ' j fs dl : Nat}
    (h : (shapeT S r).val = some (sh, j, fs, dl))
    (h' : (shapeT S' r').val = some ({ sh with ℓ := ℓ' }, j, fs, dl))
    (h1 : 1 ≤ sh.ℓ) (h1' : 1 ≤ ℓ') (hc : clampL I.org.n ℓ' = clampL I.org.n sh.ℓ) :
    (runT S I r B).val = (runT S' I r' B).val ∧
      (runT S I r B).work + (shapeT S' r').work = (runT S' I r' B).work + (shapeT S r).work := by
  obtain ⟨e1, w1⟩ := runT_eq_from (I := I) (B := B) h
  obtain ⟨e2, w2⟩ := runT_eq_from (I := I) (B := B) h'
  have k1 := runTFrom_clamp I sh j fs dl B h1
  have k2 := runTFrom_clamp I { sh with ℓ := ℓ' } j fs dl B h1'
  have hsame : ({ ({ sh with ℓ := ℓ' } : Shape) with ℓ := clampL I.org.n ℓ' } : Shape) =
      { sh with ℓ := clampL I.org.n sh.ℓ } := by rw [hc]
  rw [hsame] at k2
  have k : runTFrom I { sh with ℓ := ℓ' } j fs dl B = runTFrom I sh j fs dl B := k2.symm.trans k1
  refine ⟨by rw [e1, e2, k], by rw [w1, w2, k]; omega⟩

/-! ## 20. The public resource contract: an allowance-bounded direct entry and a separate general
route

**Policy.**

* `publicT S I r B` is the **allowance-bounded** public entry.  It runs only the certified direct
  route.  It never enters the general core.  Outside the certified direct class it returns
  `outsideDirect`, which is **not** a verdict and names the general route `generalT`.
* `generalT S I r budget` is the **general candidate-inference route** (the preparation
  `Prep.prepare` and the verified general core `Cascade.Reference.run`), a separate entry point.  It is
  sound (`generalT_sound`) and bounded by no allowance; `budget` bounds only the core's search
  states.  It uses the table-based `wfC` (equal as a Boolean, `prepareW_eq`), which has a polynomial
  counted bound where `checkWF` can be exponential on shared containment; on flat organizations `wfC`
  measures slower than `checkWF`.  It does not re-run the core's own validity/scope checks after
  admission (`runAdmitted_eq`); the link formula is built at the original bound `ℓ` (a
  bound-shortening theorem for the general class is not proved).
* The admission prefix (shape, parameters, organization and supply admission) is **mandatory
  validation**, paid before the allowance is consulted.  It is a **separately stated** bound
  (`prefixBound`, polynomial in the input parameters): every call costs at most
  `max B (prefixBound S I r)` (`publicT_work_le`); an answered call costs at most its
  certificate `C ≤ B` (`publicT_answered`).
* The allowance is normalised to `min B (cap - 1)`: every certificate the route can accept is
  below the word cap, so a larger allowance is equivalent (`publicT_large`), and an answer is
  never lost by raising the allowance (`publicT_mono`).  In particular an allowance `≥ 2^62`
  causes no refusal.
* `resourceRefused` is **neither a semantic verdict nor a class verdict**: at the preflight stage
  the class has not been tested (`classDecided = false`), and raising the allowance to the
  reported certificate passes that stage (`publicT_preflight_retry`); at the solve stage the
  request **is** in the direct class (`classDecided = true`) and the reported certificate
  suffices to answer (`publicT_solve_retry`).  **Both retry theorems require `C < cap`**: a
  certificate saturated at `cap = 2^62` is a representation refusal — no allowance meets it, since
  allowances normalise to at most `cap - 1`.
-/

section PublicContract
variable {S : Catalogue} {I : Input} {r : Request}

/-- Allowance normalisation: certificates are below `cap`, so `cap - 1` is the largest useful
allowance. -/
def normB (B : Nat) : Nat := min B (cap - 1)

theorem normB_le (B : Nat) : normB B ≤ B := Nat.min_le_left _ _
theorem normB_lt (B : Nat) : normB B < cap := by unfold normB cap; omega

/-- Why a request is outside the certified direct route. -/
inductive OutKind where
  /-- the request is not of the supported link shape (admission was not attempted). -/
  | shape
  /-- the request is admitted (same decision as `prepare`) but fails the direct class test. -/
  | cls
  deriving Repr, DecidableEq

/-- Outcomes of the allowance-bounded public entry.  Only `answered` is a semantic verdict. -/
inductive PubOut where
  /-- the original request's semantic answer; whole-run work `≤ cert ≤` allowance. -/
  | answered (v : Verdict) (plan : DPlan) (cert : Nat)
  /-- the need list of `Prep.prepare` (malformed input, missing/defective supply, argument
  scope), in its order. -/
  | blocked (ns : List PNeed)
  /-- **not a verdict**: outside the certified direct route; the general candidate-inference
  route `generalT` (unbounded) applies. -/
  | outsideDirect (kind : OutKind) (why : String) (route : String)
  /-- **not a semantic verdict and not a class verdict**: the certificate of the named stage
  exceeds the (normalised) allowance.  `classDecided` is `true` only at the solve stage, where the
  request is in the direct class. -/
  | resourceRefused (stage : String) (cert allowance : Nat) (classDecided : Bool)
  deriving Repr

def generalName : String :=
  "Combined.Public.generalT (prepare + verified general core Cascade.Reference.run; not allowance-bounded)"

/-- Translate a direct-route outcome (the trace distinguishes a shape refusal, which carries no
trace, from a class refusal). -/
def pubOf : TOut × Option Trace → PubOut
  | (.answered v pl C, _) => .answered v pl C
  | (.blocked ns, _) => .blocked ns
  | (.outOfClass why, none) => .outsideDirect .shape why generalName
  | (.outOfClass why, some _) => .outsideDirect .cls why generalName
  | (.notCertified st C A, _) => .resourceRefused st C A (st == "solve")

/-- **The allowance-bounded public entry** (counted). -/
def publicT (S : Catalogue) (I : Input) (r : Request) (B : Nat) : Costed PubOut :=
  let x := runT S I r (normB B)
  ⟨pubOf x.val, x.work⟩

/-- The separately stated admission-prefix bound (shape recognition, parameters, organization
and supply admission, the preflight's own evaluation and the run's tests). -/
def prefixBound (S : Catalogue) (I : Input) (r : Request) : Nat :=
  match (shapeT S r).val with
  | none => (shapeT S r).work + 1
  | some (sh, j, fs, dl) => (prefE (pOf I sh) (admPC I).val j fs dl).eval + 3953

theorem pubOf_answered {x : TOut × Option Trace} {v : Verdict} {pl : DPlan} {C : Nat}
    (h : pubOf x = .answered v pl C) : x.1 = .answered v pl C := by
  rcases x with ⟨o, tr⟩
  cases o <;> (try cases tr) <;> simp_all [pubOf]

/-- **Answers are correct and within their certificate and the allowance.** -/
theorem publicT_answered {B : Nat} {v : Verdict} {pl : DPlan} {C : Nat}
    (h : (publicT S I r B).val = .answered v pl C) :
    (∀ σ, ExtendsAt σ S I → v = rSemanticAnswer σ I r) ∧ (publicT S I r B).work ≤ C ∧ C ≤ B := by
  have h1 := pubOf_answered h
  rcases hx : runT S I r (normB B) with ⟨⟨o, tr⟩, w⟩
  simp only [hx] at h1
  subst h1
  have := runT_answered (S := S) (I := I) (r := r) (B := normB B) (tr := tr) (by rw [hx])
  rw [hx] at this
  refine ⟨this.1, ?_, le_trans this.2.2 (normB_le B)⟩
  simp only [publicT, hx]
  exact this.2.1

/-- **Soundness**: an answer of `publicT` is the request's semantic answer under every
completion of the catalogue (only direct answers are verdicts of `publicT`). -/
theorem publicT_sound {B : Nat} {v : Verdict} {pl : DPlan} {C : Nat}
    (h : (publicT S I r B).val = .answered v pl C) (σ : SlotInterp) (hσ : ExtendsAt σ S I) :
    v = rSemanticAnswer σ I r := (publicT_answered h).1 σ hσ

/-- **The resource contract**: every call costs at most `max B (prefixBound S I r)`. -/
theorem publicT_work_le (B : Nat) : (publicT S I r B).work ≤ max B (prefixBound S I r) := by
  simp only [publicT, prefixBound]
  rcases hs : (shapeT S r).val with _ | ⟨sh, j, fs, dl⟩
  · have : (runT S I r (normB B)).work = (shapeT S r).work + 1 := by
      unfold runT; dsimp only; rw [hs]
    dsimp only
    omega
  · have := runT_work_le (I := I) (B := normB B) hs
    have := normB_le B
    dsimp only
    omega

/-- **Blocked outcomes are those of `Prep.prepare`.** -/
theorem publicT_blocked_iff (B : Nat) (ns : List PNeed) :
    (publicT S I r B).val = .blocked ns ↔ (∃ sh, shapeOf S r = some sh) ∧ prepare S I r = .blocked ns := by
  rw [← runT_blocked_iff (B := normB B)]
  simp only [publicT]
  rcases runT S I r (normB B) with ⟨⟨o, tr⟩, w⟩
  cases o <;> (try cases tr) <;> simp [pubOf]

theorem runCore_outOfClass_trace {I : Input} {sh : Shape} {j fs dl : Nat} {p : Params} {t : Tab}
    {ps : List (Nat × Nat)} {Tarr : Array (List (Option Nat))} {ap : AdmP} {B : Nat} {why : String}
    {tr : Option Trace} (h : (runCore I sh j fs dl p t ps Tarr ap B).val = (.outOfClass why, tr)) :
    tr.isSome = true := by
  unfold runCore at h
  dsimp only at h
  split at h
  · simp at h
  · split at h
    · simp only [Prod.mk.injEq] at h; rw [← h.2]; rfl
    · split at h <;> simp at h

theorem runT_outOfClass_none {B : Nat} {why : String}
    (h : (runT S I r B).val = (.outOfClass why, none)) : shapeOf S r = none := by
  revert h
  unfold runT
  dsimp only
  rcases hs : (shapeT S r).val with _ | ⟨sh, j, fs, dl⟩
  · intro _; exact shapeT_none.mp hs
  · dsimp only
    rcases (admT I sh (paramsT I sh).val.2.1).val with _ | ns
    · dsimp only
      intro h
      have := runCore_outOfClass_trace h
      simp at this
    · intro h; simp at h

theorem runT_shape_none {B : Nat} (h : shapeOf S r = none) : ((runT S I r B).val).2 = none := by
  unfold runT
  dsimp only
  rw [shapeT_none.mpr h]

/-- A shape refusal: the request is not of the supported shape. -/
theorem publicT_outside_shape {B : Nat} {why route : String}
    (h : (publicT S I r B).val = .outsideDirect .shape why route) : shapeOf S r = none := by
  simp only [publicT] at h
  rcases hx : (runT S I r (normB B)).val with ⟨o, tr⟩
  rw [hx] at h
  cases o <;> (try cases tr) <;> simp only [pubOf, reduceCtorEq, PubOut.outsideDirect.injEq] at h
  all_goals (try simp at h)
  all_goals exact runT_outOfClass_none (B := normB B) hx

/-- A class refusal: the request is admitted exactly as `Prep.prepare` admits it, so the general
route applies to the same prepared question. -/
theorem publicT_outside_cls {B : Nat} {why route : String}
    (h : (publicT S I r B).val = .outsideDirect .cls why route) :
    (∃ sh, shapeOf S r = some sh) ∧ prepare S I r = .ready (elabQ S I r) := by
  simp only [publicT] at h
  rcases hx : (runT S I r (normB B)).val with ⟨o, tr⟩
  rw [hx] at h
  have hsome : tr.isSome = true ∧ ∃ w, o = .outOfClass w := by
    cases o <;> (try cases tr) <;> simp_all [pubOf]
  obtain ⟨htr, w, rfl⟩ := hsome
  have hsh : ∃ sh, shapeOf S r = some sh := by
    cases hso : shapeOf S r with
    | some sh => exact ⟨sh, rfl⟩
    | none =>
      have := runT_shape_none (I := I) (B := normB B) hso
      rw [hx] at this
      simp only at this
      rw [this] at htr
      simp at htr
  obtain ⟨sh, hs⟩ := hsh
  refine ⟨⟨sh, hs⟩, runT_not_blocked_ready (B := normB B) hs ?_⟩
  intro ns e
  rw [hx] at e
  simp at e

/-! ### Allowance monotonicity and retry -/

theorem runCore_mono {I : Input} {sh : Shape} {j fs dl : Nat} {p : Params} {t : Tab}
    {ps : List (Nat × Nat)} {Tarr : Array (List (Option Nat))} {ap : AdmP} {B B' : Nat}
    {v : Verdict} {pl : DPlan} {C : Nat} (hB : B ≤ B') (hB' : B' < cap)
    (h : (runCore I sh j fs dl p t ps Tarr ap B).val.1 = .answered v pl C) :
    (runCore I sh j fs dl p t ps Tarr ap B').val.1 = .answered v pl C := by
  unfold runCore at h ⊢
  dsimp only at h ⊢
  split at h
  · simp at h
  · rename_i h1
    have h1' : ¬ ((decide (cap ≤ B') || decide (B' < (gsat (preTE p ap j fs dl
        (min (clampL I.org.n sh.ℓ - 1) I.org.n))).val)) = true) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le, Nat.not_lt] at h1 ⊢
      omega
    rw [if_neg h1']
    split at h
    · simp at h
    · rename_i h2
      rw [if_neg h2]
      split at h
      · simp at h
      · rename_i h3
        simp only [TOut.answered.injEq] at h
        obtain ⟨_, _, hC⟩ := h
        have h3' : ¬ B' < gAdd (gsat (preTE p ap j fs dl (min (clampL I.org.n sh.ℓ - 1) I.org.n))).val
            (selectT sh (prepT I sh p.CT t ps Tarr).val I.org.n (min (clampL I.org.n sh.ℓ) I.org.n)).val.cert := by
          omega
        rw [if_neg h3']
        simp_all

theorem runCore_preflight_retry {I : Input} {sh : Shape} {j fs dl : Nat} {p : Params} {t : Tab}
    {ps : List (Nat × Nat)} {Tarr : Array (List (Option Nat))} {ap : AdmP} {B B' C A : Nat}
    (h : (runCore I sh j fs dl p t ps Tarr ap B).val.1 = .notCertified "preflight" C A)
    (hC : C ≤ B') (hB' : B' < cap) :
    ∀ C' A', (runCore I sh j fs dl p t ps Tarr ap B').val.1 ≠ .notCertified "preflight" C' A' := by
  intro C' A'
  unfold runCore at h ⊢
  dsimp only at h ⊢
  have hpre : C = (gsat (preTE p ap j fs dl (min (clampL I.org.n sh.ℓ - 1) I.org.n))).val := by
    split at h
    · simp only [TOut.notCertified.injEq] at h; exact h.2.1.symm
    · split at h
      · simp at h
      · split at h <;> simp at h
  have h1' : ¬ ((decide (cap ≤ B') || decide (B' < (gsat (preTE p ap j fs dl
      (min (clampL I.org.n sh.ℓ - 1) I.org.n))).val)) = true) := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le, Nat.not_lt]
    omega
  rw [if_neg h1']
  split
  · simp
  · split <;> simp

theorem runCore_solve_retry {I : Input} {sh : Shape} {j fs dl : Nat} {p : Params} {t : Tab}
    {ps : List (Nat × Nat)} {Tarr : Array (List (Option Nat))} {ap : AdmP} {B B' C A : Nat}
    (h : (runCore I sh j fs dl p t ps Tarr ap B).val.1 = .notCertified "solve" C A)
    (hC : C ≤ B') (hB' : B' < cap) :
    ∃ v pl, (runCore I sh j fs dl p t ps Tarr ap B').val.1 = .answered v pl C := by
  unfold runCore at h ⊢
  dsimp only at h ⊢
  split at h
  · simp only [TOut.notCertified.injEq] at h
    exact absurd h.1 (by decide)
  · rename_i h1
    split at h
    · simp at h
    · rename_i h2
      split at h
      · rename_i h3
        simp only [TOut.notCertified.injEq] at h
        obtain ⟨_, hC', _⟩ := h
        have hpre : (gsat (preTE p ap j fs dl (min (clampL I.org.n sh.ℓ - 1) I.org.n))).val ≤ C := by
          have := gsat_le (preTE p ap j fs dl (min (clampL I.org.n sh.ℓ - 1) I.org.n))
          rw [← hC']; unfold gAdd; split <;> omega
        have h1' : ¬ ((decide (cap ≤ B') || decide (B' < (gsat (preTE p ap j fs dl
            (min (clampL I.org.n sh.ℓ - 1) I.org.n))).val)) = true) := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le, Nat.not_lt]
          omega
        rw [if_neg h1', if_neg h2]
        have h3' : ¬ B' < gAdd (gsat (preTE p ap j fs dl (min (clampL I.org.n sh.ℓ - 1) I.org.n))).val
            (selectT sh (prepT I sh p.CT t ps Tarr).val I.org.n (min (clampL I.org.n sh.ℓ) I.org.n)).val.cert := by
          omega
        rw [if_neg h3']
        exact ⟨_, _, by simp only [TOut.answered.injEq]; exact ⟨rfl, rfl, hC'⟩⟩
      · simp at h

theorem runT_retry_aux {B : Nat} {o : TOut} (h : (runT S I r B).val.1 = o)
    (hne : ∀ ns, o ≠ .blocked ns) (hsh : ∀ why, o ≠ .outOfClass why) :
    ∃ sh j fs dl, (shapeT S r).val = some (sh, j, fs, dl) ∧
      (admT I sh (tabC I.org).val).val = none ∧
      ∀ B', (runT S I r B').val.1 = (runCore I sh j fs dl (pOf I sh) (tabC I.org).val (subPairs I.org)
        I.cands.toArray (admPC I).val B').val.1 := by
  unfold runT at h
  dsimp only at h
  rcases hs : (shapeT S r).val with _ | ⟨sh, j, fs, dl⟩
  · rw [hs] at h; exact absurd h.symm (hsh _)
  · rw [hs] at h
    dsimp only at h
    obtain ⟨ht, hps, hT⟩ := paramsC_snd I sh
    have hp : (paramsT I sh).val.1 = pOf I sh := rfl
    rw [paramsT_val, ht, hps, hT, ← paramsT_val, hp] at h
    rcases ha : (admT I sh (tabC I.org).val).val with _ | ns
    · refine ⟨sh, j, fs, dl, rfl, ha, fun B' => ?_⟩
      unfold runT
      dsimp only
      rw [hs]
      dsimp only
      rw [paramsT_val, ht, hps, hT, ← paramsT_val, hp, ha]
    · rw [ha] at h; exact absurd h.symm (hne _)

theorem runT_mono {B B' : Nat} {v : Verdict} {pl : DPlan} {C : Nat} (hB : B ≤ B') (hB' : B' < cap)
    (h : (runT S I r B).val.1 = .answered v pl C) : (runT S I r B').val.1 = .answered v pl C := by
  obtain ⟨sh, j, fs, dl, _, _, hrun⟩ := runT_retry_aux h (by simp) (by simp)
  rw [hrun] at h ⊢
  exact runCore_mono hB hB' h

/-- **No answer is lost by raising the allowance.** -/
theorem publicT_mono {B B' : Nat} {v : Verdict} {pl : DPlan} {C : Nat} (hB : B ≤ B')
    (h : (publicT S I r B).val = .answered v pl C) : (publicT S I r B').val = .answered v pl C := by
  have h1 := pubOf_answered h
  have h2 := runT_mono (S := S) (I := I) (r := r) (show normB B ≤ normB B' by unfold normB; omega)
    (normB_lt B') h1
  simp only [publicT]
  rcases hx : runT S I r (normB B') with ⟨⟨o, tr⟩, w⟩
  rw [hx] at h2
  simp only at h2
  subst h2
  rfl

/-- **Large allowances are equivalent to `cap - 1`** (no refusal is caused by a large allowance). -/
theorem publicT_large {B : Nat} (hB : cap - 1 ≤ B) : publicT S I r B = publicT S I r (cap - 1) := by
  have : normB B = normB (cap - 1) := by unfold normB; omega
  simp only [publicT, this]

theorem pubOf_resource {x : TOut × Option Trace} {st : String} {C A : Nat} {cd : Bool}
    (h : pubOf x = .resourceRefused st C A cd) : x.1 = .notCertified st C A := by
  rcases x with ⟨o, tr⟩
  cases o <;> (try cases tr) <;> simp_all [pubOf]

/-- **A preflight refusal is not a class verdict**: with an allowance at least the reported
certificate (below the word cap) the same request passes the preflight; it may then be answered,
refused at the solve stage, or found outside the class. -/
theorem publicT_preflight_retry {B B' C A : Nat} {cd : Bool}
    (h : (publicT S I r B).val = .resourceRefused "preflight" C A cd) (hCcap : C < cap) (hC : C ≤ B') :
    ∀ C' A' cd', (publicT S I r B').val ≠ .resourceRefused "preflight" C' A' cd' := by
  have h0 : (runT S I r (normB B)).val.1 = .notCertified "preflight" C A := pubOf_resource h
  obtain ⟨sh, j, fs, dl, hs, ha, hrun⟩ := runT_retry_aux h0 (by simp) (by simp)
  rw [hrun] at h0
  have hret := runCore_preflight_retry h0 (B' := normB B') (by unfold normB cap at *; omega) (normB_lt B')
  intro C' A' cd' h'
  have h1 : (runT S I r (normB B')).val.1 = .notCertified "preflight" C' A' := pubOf_resource h'
  rw [hrun] at h1
  exact hret C' A' h1

/-- **A solve-stage refusal is in the direct class and is lifted by the reported certificate.** -/
theorem publicT_solve_retry {B B' C A : Nat} {cd : Bool}
    (h : (publicT S I r B).val = .resourceRefused "solve" C A cd) (hCcap : C < cap) (hC : C ≤ B') :
    cd = true ∧ ∃ v pl, (publicT S I r B').val = .answered v pl C := by
  have hcd : cd = true := by
    simp only [publicT] at h
    rcases hx : (runT S I r (normB B)).val with ⟨o, tr⟩
    rw [hx] at h
    cases o <;> (try cases tr) <;> simp only [pubOf, reduceCtorEq, PubOut.resourceRefused.injEq] at h
    all_goals (obtain ⟨rfl, -, -, hcd⟩ := h; rw [← hcd]; decide)
  refine ⟨hcd, ?_⟩
  have h0 : (runT S I r (normB B)).val.1 = .notCertified "solve" C A := pubOf_resource h
  obtain ⟨sh, j, fs, dl, hs, ha, hrun⟩ := runT_retry_aux h0 (by simp) (by simp)
  rw [hrun] at h0
  obtain ⟨v, pl, hans⟩ := runCore_solve_retry h0 (B' := normB B') (by unfold normB cap at *; omega) (normB_lt B')
  refine ⟨v, pl, ?_⟩
  have h1 : (runT S I r (normB B')).val.1 = .answered v pl C := by rw [hrun]; exact hans
  simp only [publicT]
  rcases hx : runT S I r (normB B') with ⟨⟨o, tr⟩, w⟩
  rw [hx] at h1
  simp only at h1
  subst h1
  rfl

/-! ### The general route (separate entry point) -/

/-- `prepare` with the polynomial validity check `wfC` in place of the definitional `checkWF`
(equal as a Boolean, `wfC_val`). -/
def prepareW (S : Catalogue) (I : Input) (r : Request) : Prep.Result :=
  if (wfC I (tabC I.org).val).val = true then
    if allNeeds S I r = [] then
      if I.checkQ (elabQ S I r) = true then .ready (elabQ S I r)
      else .blocked ((questionNeeds I (elabQ S I r)).dedup.map PNeed.syn)
    else .blocked (allNeeds S I r)
  else .blocked [.inputMalformed]

theorem prepareW_eq (S : Catalogue) (I : Input) (r : Request) : prepareW S I r = prepare S I r := by
  simp only [prepareW, prepare, wfC_val]

/-- The verified core on an **already admitted** question: the core's own validity and scope
checks are known to pass, so only its ordering and search run. -/
def runAdmitted (I : Input) (q : Question) (budget : Option Nat) : Cascade.Outcome :=
  (Reference.runPolar I q budget).1

theorem runAdmitted_eq {S : Catalogue} {I : Input} {r : Request} {q : Question}
    (h : prepare S I r = .ready q) (budget : Option Nat) :
    runAdmitted I q budget = Cascade.Reference.run I (.polar q) budget := by
  obtain ⟨hwf, hq⟩ := prepare_ready_checks h
  simp only [runAdmitted, Cascade.Reference.run, Reference.runStats, hwf, hq, ite_true]

/-- Outcomes of the general route. -/
inductive GenOut where
  /-- the verified general core's outcome (a verdict, or `exhausted` for its search budget). -/
  | general (o : Cascade.Outcome)
  /-- the need list of `Prep.prepare`. -/
  | blocked (ns : List PNeed)
  deriving Repr

/-- **The general candidate-inference route.**  On the supported shape the admission decision is
the polynomial `admT` (same decision and need list as `prepare`, `prepare_eq_admT`); otherwise
`prepareW` (= `prepare`).  The admitted question goes to the verified core without repeating its
validity check.  Not allowance-bounded; `budget` bounds the core's search states only. -/
def generalT (S : Catalogue) (I : Input) (r : Request) (budget : Option Nat) : GenOut :=
  match shapeOf S r with
  | some sh =>
    match (admT I sh (tabC I.org).val).val with
    | none => .general (runAdmitted I (elabQ S I r) budget)
    | some ns => .blocked ns
  | none =>
    match prepareW S I r with
    | .ready q => .general (runAdmitted I q budget)
    | .blocked ns => .blocked ns

/-- **The general route is the composition** `prepare` then `Cascade.Reference.run`
(value-level). -/
theorem generalT_eq (S : Catalogue) (I : Input) (r : Request) (budget : Option Nat) :
    generalT S I r budget = match prepare S I r with
      | .ready q => .general (Cascade.Reference.run I (.polar q) budget)
      | .blocked ns => .blocked ns := by
  unfold generalT
  rcases hs : shapeOf S r with _ | sh
  · rw [prepareW_eq]
    rcases hp : prepare S I r with q | ns
    · simp only [runAdmitted_eq hp]
    · rfl
  · have hprep := prepare_eq_admT (S := S) (r := r) (I := I) hs
    rcases ha : (admT I sh (tabC I.org).val).val with _ | ns
    · rw [ha] at hprep
      simp only [ha, hprep, runAdmitted_eq hprep]
    · rw [ha] at hprep
      simp only [ha, hprep]

/-- **Soundness of the general route.** -/
theorem generalT_sound {budget : Option Nat} {v : Verdict}
    (h : generalT S I r budget = .general (.verdict v)) (σ : SlotInterp) (hσ : ExtendsAt σ S I) :
    v = rSemanticAnswer σ I r := by
  rw [generalT_eq] at h
  rcases hp : prepare S I r with q | ns
  · rw [hp] at h
    simp only [GenOut.general.injEq] at h
    rcases prepare_then_run_budget hp σ hσ budget with h' | ⟨k, i, h'⟩
    · rw [h'] at h; exact (Outcome.verdict.inj h).symm
    · rw [h'] at h; cases h
  · rw [hp] at h; cases h

/-- On a class refusal the general route evaluates exactly the question prepared by
`Prep.prepare`. -/
theorem publicT_cls_general {B : Nat} {why route : String} (budget : Option Nat)
    (h : (publicT S I r B).val = .outsideDirect .cls why route) :
    generalT S I r budget = .general (Cascade.Reference.run I (.polar (elabQ S I r)) budget) := by
  obtain ⟨_, hp⟩ := publicT_outside_cls h
  rw [generalT_eq, hp]

end PublicContract

end Combined.Public

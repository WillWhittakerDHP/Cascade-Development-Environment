import CascadeMemory.Ops.RetainedViews

/-!
# One evaluator for any retained view

`evalView` reads the possible answers off an evaluator of the route, either over every mask or at the two extreme masks.
For each plan it unfolds to `Ops.evalPoss` at the route cone and to `Combined.Public.evalPossT` at the combined cone.
Where the possible answers are those of the view, as `RetainedViews.possible_iff_of_view` gives, its verdict is the
semantic answer (`evalView_correct`).  The extreme masks also need unate occurrences below `g` and a route monotone in
the masks; the route of any list of retained edges is monotone for the occurrences of its own gates (`routeG_mono`).

So for any list of retained edges with the settled walks, fixed bearers and isolated literals, the evaluator of its
route over the variables and occurrences of its own gates gives the semantic answer (`evalView_correct_of_walks`).
`Ops.evalPoss_correct` and `Combined.Public.evalPossT_correct` are its instances at the two cones.
-/

set_option autoImplicit false

namespace Cascade.Ops.EvaluatorViews

open Prep Reduce Combined RetainedViews
open _root_.Ops hiding Costed

/-- The route of one choice of referents; none if either argument has no referent. -/
def optOf (rt : ℕ → ℕ → ℕ → Bool) (c : Option ℕ × Option ℕ) (m : ℕ) : Bool :=
  match c.1, c.2 with
  | some b, some d => rt b d m
  | _, _ => false

/-- The possible answers from an evaluator `rt` of the route, over masks of `g` variables with occurrences `oc`. -/
def evalView (I : Input) (sh : Shape) (rt : ℕ → ℕ → ℕ → Bool) (oc : List (ℕ × Bool)) (g : ℕ) (p : DPlan) (feas : Bool) :
    Poss :=
  if feas then
    ⟨(choices I sh).any fun c => presupOK sh c.1 c.2 && match p with
        | .valuation => anyNat (fun m => optOf rt c m) (2 ^ g)
        | .extremes => optOf rt c (maskTop oc g),
      (choices I sh).any fun c => presupOK sh c.1 c.2 && match p with
        | .valuation => anyNat (fun m => !optOf rt c m) (2 ^ g)
        | .extremes => !optOf rt c (maskBot oc g),
      (choices I sh).any fun c => !presupOK sh c.1 c.2⟩
  else ⟨false, false, false⟩

variable {I : Input} {sh : Shape}

theorem routeG_mono {es : List GEdge} {cg : Gate → CGate} {m m' : ℕ}
    (hle : MaskLE (es.flatMap fun e => cgOcc true (cg e.gate)) m m') (b c : ℕ) (h : routeG I sh es cg b c m = true) :
    routeG I sh es cg b c m' = true := by
  rw [routeG, bMeetC_val] at h ⊢
  simp only [reachWithinC_get] at h ⊢
  obtain ⟨i, hi, ⟨k, h1, h2, s, hs, w⟩, hc⟩ := h
  refine ⟨i, hi, ⟨k, h1, h2, s, hs, CWalk.mono (fun a z ⟨hz, p, hp, hon, h⟩ => ⟨hz, p, hp, ?_, h⟩) w⟩, hc⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
  simp only [onM, cgEvalC_val] at hon ⊢
  exact (cg_mono hle true (cg e.gate) fun o ho => List.mem_flatMap.2 ⟨e, he, ho⟩).1 rfl hon

theorem evalView_correct {r : Request} {σ : SlotInterp} {rt : ℕ → ℕ → ℕ → Bool} {oc : List (ℕ × Bool)} {g : ℕ}
    (hposs : ∀ a, RPossible σ I r a ↔
      Feasible I (known I) ∧ ∃ rx ∈ allowed I (known I) sh.x, ∃ ry ∈ allowed I (known I) sh.y,
        (sh.x = sh.y → rx = ry) ∧ ∃ m < 2 ^ g, ansOf sh rt rx ry m = a)
    (p : DPlan) (hp : p = .extremes → Unate oc ∧ (∀ o ∈ oc, o.1 < g) ∧
      ∀ m m', MaskLE oc m m' → ∀ b c, rt b c m = true → rt b c m' = true)
    (feas : Bool) (hfeas : feas = true ↔ Feasible I (known I)) :
    Verdict.ofPoss (evalView I sh rt oc g p feas) = rSemanticAnswer σ I r := by
  have key a : RPossible σ I r a ↔ feas = true ∧ ∃ c ∈ choices I sh, ∃ m < 2 ^ g, ansOf sh rt c.1 c.2 m = a := by
    simp only [hposs, hfeas, mem_choices, Prod.exists, and_assoc, exists_and_left]
  have ans (c : Option ℕ × Option ℕ) (m) : ansOf sh rt c.1 c.2 m =
      if presupOK sh c.1 c.2 then (if optOf rt c m then .yes else .no) else .inapplicable := rfl
  have ext (hp' : p = .extremes) c : ((∃ m < 2 ^ g, optOf rt c m = true) ↔ optOf rt c (maskTop oc g) = true) ∧
      ((∃ m < 2 ^ g, optOf rt c m = false) ↔ optOf rt c (maskBot oc g) = false) := by
    obtain ⟨hu, hlt, hm⟩ := hp hp'
    have mono {m m'} (hle : MaskLE oc m m') (h : optOf rt c m = true) : optOf rt c m' = true := by
      obtain ⟨_ | b, _ | d⟩ := c <;> first | exact h | exact hm _ _ hle _ _ h
    exact ⟨⟨fun ⟨m, _, h⟩ => mono (maskLE_top hu hlt m) h, fun h => ⟨_, maskOfFn_lt _ _, h⟩⟩,
      ⟨fun ⟨m, _, h⟩ => Bool.eq_false_iff.2 fun h' => by simp [mono (maskLE_bot hu hlt m) h'] at h,
        fun h => ⟨_, maskOfFn_lt _ _, h⟩⟩⟩
  have pos : ∃ m, m < 2 ^ g := ⟨0, Nat.two_pow_pos g⟩
  unfold rSemanticAnswer evalView
  congr 1
  cases feas
  · simp [key]
  · simp only [if_true, key, true_and, ans]
    congr 1 <;> refine Bool.eq_iff_iff.2 ?_ <;> simp only [decide_eq_true_iff, List.any_eq_true] <;>
      refine exists_congr fun c => and_congr_right fun _ => ?_
    · cases p with
      | valuation => cases presupOK sh c.1 c.2 <;> simp [anyNat_iff]
      | extremes => cases presupOK sh c.1 c.2 <;> simp [← (ext rfl c).1]
    · cases p with
      | valuation => cases presupOK sh c.1 c.2 <;> simp [anyNat_iff]
      | extremes => cases presupOK sh c.1 c.2 <;> simp [← (ext rfl c).2]
    · cases presupOK sh c.1 c.2 <;> simp [pos, apply_ite (· = Ans.inapplicable)]

theorem evalView_correct_of_walks {S : Catalogue} {r : Request} {h : Array ℕ} {es : List GEdge} {U : List (ℕ × ℕ)}
    {rt : ℕ → ℕ → ℕ → Bool} (hshape : shapeOf S r = some sh) (hcons : ∀ c ∈ I.constraints, litConj c = true)
    (hr1 : ∀ p ∈ subPairs I.org, h.getD p.2 0 < h.getD p.1 0) (hr2 : ∀ a, a < I.org.n → h.getD a 0 ≤ I.org.n)
    (hes : ∀ W, SameWalks I sh es W) (hfix : ∀ e ∈ es, ∀ d ∈ e.gate.descs, (fb I d).isSome = true)
    (hiso : Isolated I (known I) (es.flatMap fun e => e.gate.descs))
    (hU : ∀ k, k ∈ U ↔ k ∈ es.flatMap fun e => gateVars I e.gate)
    (hrt : ∀ b c m, rt b c m = routeG I sh es (_root_.Ops.compile (fb I) (SLof I) U) b c m) (p : DPlan)
    (hp : p = .extremes → Unate (es.flatMap fun e => cgOcc true (_root_.Ops.compile (fb I) (SLof I) U e.gate)))
    (feas : Bool) (hfeas : feas = true ↔ Feasible I (known I)) (σ : SlotInterp) (hσ : ExtendsAt σ S I) :
    Verdict.ofPoss (evalView I sh rt (es.flatMap fun e => cgOcc true (_root_.Ops.compile (fb I) (SLof I) U e.gate))
      U.length p feas) = rSemanticAnswer σ I r := by
  refine evalView_correct (possible_iff_of_view hshape hcons hr1 hr2 hes hfix hiso hU hrt σ hσ) p
    (fun e => ⟨hp e, fun o ho => ?_, fun m m' hle b c hb => ?_⟩) feas hfeas
  · obtain ⟨e, he, ho⟩ := List.mem_flatMap.1 ho
    exact compile_occ_lt _ _ _ e.gate (fun a d v hat b hb hst => (hU _).2 (List.mem_flatMap.2 ⟨e, he,
      List.mem_filterMap.2 ⟨_, hat, by simp [hb, hst]⟩⟩)) true o ho
  · rw [hrt] at hb ⊢
    exact routeG_mono hle b c hb

end Cascade.Ops.EvaluatorViews

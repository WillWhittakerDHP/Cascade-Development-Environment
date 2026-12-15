import Combined.PublicClass

/-!
# CE-22 kit: the exact answer field, once, for any retained edge list

`Ops.possible_iff` (view `es2`, cone `C`) and `Combined.Public.possible_iffT` (view `es2T`,
combined cone `T`) have one proof up to renaming.  Here it is written once, parameterized by the
retained edge list `es`; the only view-specific input is the **link bridge** `ViewBridge`
(the original link relation equals the capped route on `es` under the compiled gates of `es`).
Both released theorems are then recovered as instances:

* `possible_iffT_of_kit` has *exactly* the statement of `Combined.Public.possible_iffT`
  (everything in it is definitionally the kit at `es2T`);
* `possible_iff_of_kit` has exactly the statement of `Ops.possible_iff`, after one rewrite
  (`Ops.route` is the capped generic route by the theorem `Combined.route_cap`, not by `rfl`).
-/

namespace CE22.Kit
open Cascade Prep Reduce Ops Costed Inquiry Cascade.FinHigraph Combined

section View
variable (I : Input) (sh : Shape) (es : List GEdge)

def gdsE : List Nat := es.flatMap (fun e => e.gate.descs)
def UE : List (Nat × Nat) := nub (es.flatMap (fun e => gateVars I e.gate))
def cgE (g : Gate) : CGate := compile (fb I) (SLof I) (UE I es) g
def routeE (b c m : Nat) : Bool := routeGCap I sh es (cgE I es) b c m
def routeOptE (rx ry : Option Nat) (m : Nat) : Bool :=
  match rx, ry with
  | some b, some c => routeE I sh es b c m
  | _, _ => false
def ansAtE (rx ry : Option Nat) (m : Nat) : Ans :=
  if presupOK sh rx ry then (if routeOptE I sh es rx ry m then .yes else .no) else .inapplicable

/-- The only view-specific obligation: the link bridge for the view's own compilation. -/
def ViewBridge : Prop :=
  ∀ (h : Array Nat) (W : World), Admissible I W →
    (∀ p ∈ subPairs I.org, h.getD p.2 0 < h.getD p.1 0) →
    (∀ a, a < I.org.n → h.getD a 0 ≤ I.org.n) → ∀ m : Nat,
    (∀ e ∈ es, (e.gate.Holds W ↔ cgEval m (cgE I es e.gate) = true)) →
    (LinkSem sh.edges sh.ℓ sh.dm I W sh.x sh.y ↔
      ∃ b c, W.ref sh.x = some b ∧ W.ref sh.y = some c ∧ routeE I sh es b c m = true)

end View

/-- The class, relative to a view. -/
structure ClassE (S : Catalogue) (I : Input) (r : Request) (sh : Shape) (h : Array Nat)
    (es : List GEdge) : Prop where
  shape : shapeOf S r = some sh
  cons : ∀ c ∈ I.constraints, litConj c = true
  rank1 : ∀ p ∈ subPairs I.org, h.getD p.2 0 < h.getD p.1 0
  rank2 : ∀ a, a < I.org.n → h.getD a 0 ≤ I.org.n
  fixed : ∀ e ∈ es, ∀ d ∈ e.gate.descs, (fb I d).isSome = true
  iso : Isolated I (known I) (gdsE es)

section Transport
variable {I : Input} {sh : Shape} {es : List GEdge}

theorem mem_UE {e : GEdge} (he : e ∈ es) {a d : Nat} {v : Bool}
    (hat : (a, d, v) ∈ e.gate.atoms) {b : Nat} (hfb : fb I d = some b)
    (hst : stLookup (SLof I) (a, b) = none) : (a, b) ∈ UE I es := by
  unfold UE
  rw [mem_nub]
  refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
  unfold gateVars
  refine List.mem_filterMap.mpr ⟨(a, d, v), hat, ?_⟩
  simp [hfb, hst]

theorem UE_fbs : ∀ k ∈ UE I es, k.2 ∈ FBS I (known I) (gdsE es) := by
  intro k hk
  unfold UE at hk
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

theorem agree_worldE (hfix : ∀ e ∈ es, ∀ d ∈ e.gate.descs, (fb I d).isSome = true)
    {W : World} (hW : Admissible I W) :
    ∀ e ∈ es, (e.gate.Holds W ↔ cgEval (maskW (UE I es) W) (cgE I es e.gate) = true) := by
  intro e he
  apply Ops.compile_correct
  intro a d v hat
  obtain ⟨b, hfb⟩ := Option.isSome_iff_exists.mp (hfix e he d (Gate.mem_descs_of_atom hat))
  refine ⟨b, hfb, ref_of_fb hW hfb, fun w hw => stLookup_sound hW hw, fun hst => ?_⟩
  have hu := mem_UE he hat hfb hst
  exact ⟨hu, (maskW_bit _ W hu).symm⟩

theorem agree_mkE (hfix : ∀ e ∈ es, ∀ d ∈ e.gate.descs, (fb I d).isSome = true)
    (hF : Feasible I (known I)) {rx ry : Option Nat}
    (hx : rx ∈ allowed I (known I) sh.x) (hy : ry ∈ allowed I (known I) sh.y)
    (hxy : sh.x = sh.y → rx = ry) (m : Nat) :
    ∀ e ∈ es, (e.gate.Holds (mkWorld I (known I) (settledList I (known I)) (UE I es) sh.x sh.y rx ry m)
      ↔ cgEval m (cgE I es e.gate) = true) := by
  intro e he
  apply Ops.compile_correct
  intro a d v hat
  obtain ⟨b, hfb⟩ := Option.isSome_iff_exists.mp (hfix e he d (Gate.mem_descs_of_atom hat))
  refine ⟨b, hfb, mkWorld_ref_fixed hF hx hy hxy hfb, fun w hw => mkWorld_val_settled hw,
    fun hst => ?_⟩
  have hu := mem_UE he hat hfb hst
  exact ⟨hu, mkWorld_val_var hst hu⟩

end Transport

section Answer
variable {S : Catalogue} {I : Input} {r : Request} {sh : Shape} {h : Array Nat} {es : List GEdge}

set_option linter.deprecated false in
theorem rAnswer_eq_ansAtE (hc : ClassE S I r sh h es) (hB : ViewBridge I sh es)
    (σ : SlotInterp) (hσ : ExtendsAt σ S I) {W : World} (hW : Admissible I W) (m : Nat)
    (hg : ∀ e ∈ es, (e.gate.Holds W ↔ cgEval m (cgE I es e.gate) = true)) :
    rAnswerOf σ I r W = ansAtE I sh es (W.ref sh.x) (W.ref sh.y) m := by
  obtain ⟨hp, ha, hds, hb, hl⟩ := shapeOf_spec hc.shape
  have hpre : rsem σ I W I.laws [] r.presup ↔ presupOK sh (W.ref sh.x) (W.ref sh.y) = true := by
    rw [hp, rsem, presupAtoms_sem I W I.laws [] sh.φ sh.ds ha]
    exact presupOK_iff hds
  have hbody : rsem σ I W I.laws [] r.body ↔ routeOptE I sh es (W.ref sh.x) (W.ref sh.y) m = true := by
    rw [hb, rsem]
    simp only [List.map_cons, List.map_nil, Tm.eval]
    rw [hσ _ _ hl W]
    show LinkSem sh.edges sh.ℓ sh.dm I W sh.x sh.y ↔ _
    rw [hB h W hW hc.rank1 hc.rank2 m hg]
    unfold routeOptE
    cases hx : W.ref sh.x <;> cases hy : W.ref sh.y <;> simp
  unfold rAnswerOf ansAtE
  by_cases h1 : presupOK sh (W.ref sh.x) (W.ref sh.y) = true
  · rw [if_pos (hpre.mpr h1), if_pos h1]
    by_cases h2 : routeOptE I sh es (W.ref sh.x) (W.ref sh.y) m = true
    · rw [if_pos (hbody.mpr h2), if_pos h2]
    · rw [if_neg (fun h' => h2 (hbody.mp h')), if_neg h2]
  · rw [if_neg (fun h' => h1 (hpre.mp h')), if_neg h1]

/-- **The exact answer field, once for every view with a link bridge.** -/
theorem possible_iffE (hc : ClassE S I r sh h es) (hB : ViewBridge I sh es)
    (σ : SlotInterp) (hσ : ExtendsAt σ S I) (a : Ans) :
    RPossible σ I r a ↔
      Feasible I (known I) ∧ ∃ rx ∈ allowed I (known I) sh.x, ∃ ry ∈ allowed I (known I) sh.y,
        (sh.x = sh.y → rx = ry) ∧ ∃ m, m < 2 ^ (UE I es).length ∧ ansAtE I sh es rx ry m = a := by
  constructor
  · rintro ⟨W, hW, hans⟩
    refine ⟨feasible_of_world hW, W.ref sh.x, ref_mem_allowed hW _, W.ref sh.y,
      ref_mem_allowed hW _, fun e => by rw [e], maskW (UE I es) W, maskW_lt _ _, ?_⟩
    rw [← rAnswer_eq_ansAtE hc hB σ hσ hW _ (agree_worldE hc.fixed hW), hans]
  · rintro ⟨hF, rx, hx, ry, hy, hxy, m, _, hans⟩
    set W := mkWorld I (known I) (settledList I (known I)) (UE I es) sh.x sh.y rx ry m
    have hW : Admissible I W := mkWorld_admissible hc.cons hF hc.iso UE_fbs hx hy hxy
    refine ⟨W, hW, ?_⟩
    rw [rAnswer_eq_ansAtE hc hB σ hσ hW m (agree_mkE hc.fixed hF hx hy hxy m)]
    rw [mkWorld_ref_x, mkWorld_ref_y hxy]
    exact hans

end Answer

/-! ## The two released views are instances -/

section Instances
variable {S : Catalogue} {I : Input} {r : Request} {sh : Shape} {h : Array Nat}

/-- Bridge for the combined-cone view: the release's `linkSem_iff_routeG_cap`. -/
theorem bridge_es2T : ViewBridge I sh (es2T I sh) :=
  fun _ _ hW hr1 hr2 m hg => linkSem_iff_routeG_cap hW hr1 hr2 m _ hg

/-- Bridge for the route-cone view: `Ops.linkSem_iff_route` plus the cap theorem `route_cap`. -/
theorem bridge_es2 : ViewBridge I sh (es2 I sh) := by
  intro _ _ hW hr1 hr2 m hg
  rw [linkSem_iff_route hW hr1 hr2 m hg]
  simp only [route_cap]
  rfl

theorem classE_of_classT (hc : Combined.Public.ClassT S I r sh h) : ClassE S I r sh h (es2T I sh) :=
  ⟨hc.shape, hc.cons, hc.rank1, hc.rank2, hc.fixed, hc.iso⟩

theorem classE_of_classOK (hc : Ops.ClassOK S I r sh h) : ClassE S I r sh h (es2 I sh) :=
  ⟨hc.shape, hc.cons, hc.rank1, hc.rank2, hc.fixed, hc.iso⟩

/-- `Combined.Public.possible_iffT`, re-derived from the kit; the statement is copied verbatim. -/
theorem possible_iffT_of_kit (hc : Combined.Public.ClassT S I r sh h) (σ : SlotInterp)
    (hσ : ExtendsAt σ S I) (a : Ans) :
    RPossible σ I r a ↔
      Feasible I (known I) ∧ ∃ rx ∈ allowed I (known I) sh.x, ∃ ry ∈ allowed I (known I) sh.y,
        (sh.x = sh.y → rx = ry) ∧ ∃ m, m < 2 ^ (Combined.Public.UT I sh).length ∧
          Combined.Public.ansAtT I sh rx ry m = a :=
  possible_iffE (classE_of_classT hc) bridge_es2T σ hσ a

theorem ansAt_eq_ansAtE (rx ry : Option Nat) (m : Nat) :
    ansAt I sh rx ry m = ansAtE I sh (es2 I sh) rx ry m := by
  unfold ansAt ansAtE routeOpt routeOptE routeE
  cases rx <;> cases ry <;> simp [route_cap] <;> rfl

/-- `Ops.possible_iff`, re-derived from the kit; the statement is copied verbatim. -/
theorem possible_iff_of_kit (hc : Ops.ClassOK S I r sh h) (σ : SlotInterp)
    (hσ : ExtendsAt σ S I) (a : Ans) :
    RPossible σ I r a ↔
      Feasible I (known I) ∧ ∃ rx ∈ allowed I (known I) sh.x, ∃ ry ∈ allowed I (known I) sh.y,
        (sh.x = sh.y → rx = ry) ∧ ∃ m, m < 2 ^ (Uof I sh).length ∧ ansAt I sh rx ry m = a := by
  simp only [ansAt_eq_ansAtE]
  exact possible_iffE (classE_of_classOK hc) bridge_es2 σ hσ a

/-- Sanity: the kit's statement at `es2T` *is* the released statement (definitional). -/
example (hc : Combined.Public.ClassT S I r sh h) (σ : SlotInterp) (hσ : ExtendsAt σ S I) (a : Ans) :
    possible_iffT_of_kit hc σ hσ a = Combined.Public.possible_iffT hc σ hσ a := rfl

end Instances

end CE22.Kit

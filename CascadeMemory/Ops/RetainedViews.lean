import CascadeMemory.Ops.ConeViews

/-!
# The answers of a request on a retained view

A list of retained edges with the same bounded gated walks between the two candidate regions as the edges left by
context settlement (`SameWalks`) gives the link meaning of a request in every admissible world where the compiled gates
agree (`linkSem_iff_routeG_of_walks`).  Both cones have these walks (`Reduce.gwalk_cone_iff`,
`Combined.gwalk_tcone_iff`), and so does every list between the supported edges and all of them
(`ConeViews.gwalk_iff_of_supported`).

If also every description on a retained gate has a fixed bearer and the free literals are isolated from them, the
possible answers are those of the view, over the masks of any list of the retained gates' variables, in any order
(`possible_iff_of_view`).  `Ops.possible_iff` is the instance at the route cone and `Combined.Public.possible_iffT` the
one at the combined cone, whose evaluator caps the rounds of reach.

The combined cone has no more variables than the route cone (`length_UT_le`).
-/

set_option autoImplicit false

namespace Cascade.Ops.RetainedViews

open Prep Reduce Combined Combined.Public
open _root_.Ops hiding Costed

theorem nodup_nub {α : Type} [DecidableEq α] (l : List α) : (nub l).Nodup := by
  suffices ∀ acc : List α, acc.Nodup → (l.foldl (fun acc k => if k ∈ acc then acc else acc ++ [k]) acc).Nodup from
    this [] .nil
  induction l with
  | nil => exact fun _ => id
  | cons a l ih =>
    refine fun acc h => ih _ ?_
    dsimp only
    split_ifs with ha
    · exact h
    · exact List.nodup_append.2 ⟨h, by simp, by rintro b hb _ hc rfl; exact ha (List.mem_singleton.1 hc ▸ hb)⟩

theorem length_UT_le (I : Input) (sh : Shape) : (UT I sh).length ≤ (Uof I sh).length := by
  refine ((nodup_nub _).subperm fun k hk => ?_).length_le
  simp only [Uof, mem_nub, List.mem_flatMap] at hk ⊢
  exact hk.imp fun e h => ⟨es2T_sub_es2 I sh e h.1, h.2⟩

variable {I : Input} {sh : Shape} {h : Array ℕ} {es : List GEdge}

/-- The retained edges `es` have, in the world `W`, the same gated walks of at most `sh.ℓ` steps between the two
candidate regions as the settled edges. -/
def SameWalks (I : Input) (sh : Shape) (es : List GEdge) (W : World) : Prop :=
  ∀ a ∈ regList I sh sh.x, ∀ z ∈ regList I sh sh.y, ∀ k ≤ sh.ℓ,
    GWalk W I.org.n es k a z ↔ GWalk W I.org.n (es1 I sh) k a z

theorem linkSem_iff_routeG_of_walks {W : World} (hW : Admissible I W)
    (hr1 : ∀ p ∈ subPairs I.org, h.getD p.2 0 < h.getD p.1 0) (hr2 : ∀ a, a < I.org.n → h.getD a 0 ≤ I.org.n)
    (hes : SameWalks I sh es W) (m : ℕ) (cg : Gate → CGate)
    (hg : ∀ e ∈ es, (e.gate.Holds W ↔ cgEval m (cg e.gate) = true)) :
    LinkSem sh.edges sh.ℓ sh.dm I W sh.x sh.y ↔
      ∃ b c, W.ref sh.x = some b ∧ W.ref sh.y = some c ∧ routeG I sh es cg b c m = true := by
  refine exists₂_congr fun b c => and_congr_right fun hb => and_congr_right fun hc => ?_
  have mem {d b : ℕ} (hb : W.ref d = some b) {a : Fin I.org.n} (ha : bget (Reg I sh b) a = true) :
      a ∈ regList I sh d := (mem_regList _ a).2 ⟨b, cb_of_ref hW hb, ha⟩
  have walk {a z : Fin I.org.n} {k : ℕ} (ha : bget (Reg I sh b) a = true) (hz : bget (Reg I sh c) z = true)
      (hk : k ≤ sh.ℓ) :
      GWalk W I.org.n es k a z ↔ GWalk W I.org.n (sh.dm.edgesOf I.org sh.edges) k a z :=
    (hes a (mem hb ha) z (mem hc hz) k hk).trans (gwalk_ctx_iff (known_sound hW))
  rw [routeG, bMeetC_val]
  simp only [reachWithinC_get]
  constructor
  · rintro ⟨a, z, ha, hz, hab, hzc, k, h1, h2, w⟩
    have ha := (reg_iff hr1 hr2 b a).2 ⟨ha, hab⟩
    have hz := (reg_iff hr1 hr2 c z).2 ⟨hz, hzc⟩
    exact ⟨z, z.2, ⟨k, h1, h2, a, ha, gwalk_cwalk_ces (cg := fun e => cg e.gate) (fun e he => (hg e he).1)
      ((walk ha hz h2).2 w)⟩, hz⟩
  · rintro ⟨z, hz, ⟨k, h1, h2, a, ha, w⟩, hzc⟩
    have ha' : a < I.org.n := by have := bget_lt ha; rwa [Reg, regC_size] at this
    obtain ⟨_, w⟩ := cwalk_gwalk_ces (W := W) (cg := fun e => cg e.gate) (fun e he => (hg e he).2) w ha'
    have hA := (reg_iff hr1 hr2 b ⟨a, ha'⟩).1 ha
    have hZ := (reg_iff hr1 hr2 c ⟨z, hz⟩).1 hzc
    exact ⟨⟨a, ha'⟩, ⟨z, hz⟩, hA.1, hZ.1, hA.2, hZ.2, k, h1, h2, (walk (a := ⟨a, ha'⟩) (z := ⟨z, hz⟩) ha hzc h2).1 w⟩

/-- The answer of one choice of the two referents and a mask, from an evaluator `rt` of the route. -/
def ansOf (sh : Shape) (rt : ℕ → ℕ → ℕ → Bool) (rx ry : Option ℕ) (m : ℕ) : Ans :=
  if presupOK sh rx ry then
    (if (match rx, ry with | some b, some c => rt b c m | _, _ => false) then .yes else .no) else .inapplicable

theorem possible_iff_of_view {S : Catalogue} {r : Request} (hshape : shapeOf S r = some sh)
    (hcons : ∀ c ∈ I.constraints, litConj c = true)
    (hr1 : ∀ p ∈ subPairs I.org, h.getD p.2 0 < h.getD p.1 0) (hr2 : ∀ a, a < I.org.n → h.getD a 0 ≤ I.org.n)
    (hes : ∀ W, SameWalks I sh es W) (hfix : ∀ e ∈ es, ∀ d ∈ e.gate.descs, (fb I d).isSome = true)
    (hiso : Isolated I (known I) (es.flatMap fun e => e.gate.descs))
    {U : List (ℕ × ℕ)} (hU : ∀ k, k ∈ U ↔ k ∈ es.flatMap fun e => gateVars I e.gate)
    {rt : ℕ → ℕ → ℕ → Bool} (hrt : ∀ b c m, rt b c m = routeG I sh es (_root_.Ops.compile (fb I) (SLof I) U) b c m)
    (σ : SlotInterp) (hσ : ExtendsAt σ S I) (a : Ans) :
    RPossible σ I r a ↔
      Feasible I (known I) ∧ ∃ rx ∈ allowed I (known I) sh.x, ∃ ry ∈ allowed I (known I) sh.y,
        (sh.x = sh.y → rx = ry) ∧ ∃ m < 2 ^ U.length, ansOf sh rt rx ry m = a := by
  have hvar {e} (he : e ∈ es) {a d v b} (hat : (a, d, v) ∈ e.gate.atoms) (hfb : fb I d = some b)
      (hst : stLookup (SLof I) (a, b) = none) : (a, b) ∈ U :=
    (hU _).2 (List.mem_flatMap.2 ⟨e, he, List.mem_filterMap.2 ⟨_, hat, by simp [hfb, hst]⟩⟩)
  have answer {W} (hW : Admissible I W) (m : ℕ)
      (hg : ∀ e ∈ es, (e.gate.Holds W ↔ cgEval m (_root_.Ops.compile (fb I) (SLof I) U e.gate) = true)) :
      rAnswerOf σ I r W = ansOf sh rt (W.ref sh.x) (W.ref sh.y) m := by
    obtain ⟨hp, ha, hds, hb, hl⟩ := shapeOf_spec hshape
    have hpre : rsem σ I W I.laws [] r.presup ↔ presupOK sh (W.ref sh.x) (W.ref sh.y) = true := by
      rw [hp, rsem, presupAtoms_sem I W I.laws [] sh.φ sh.ds ha]
      exact presupOK_iff hds
    have hbody : rsem σ I W I.laws [] r.body ↔
        (match W.ref sh.x, W.ref sh.y with | some b, some c => rt b c m | _, _ => false) = true := by
      rw [hb, rsem]
      simp only [List.map_cons, List.map_nil, Tm.eval]
      rw [hσ _ _ hl W]
      refine (linkSem_iff_routeG_of_walks hW hr1 hr2 (hes W) m _ hg).trans ?_
      cases W.ref sh.x <;> cases W.ref sh.y <;> simp [hrt]
    simp only [rAnswerOf, ansOf, hpre, hbody]
  constructor
  · rintro ⟨W, hW, rfl⟩
    refine ⟨feasible_of_world hW, _, ref_mem_allowed hW _, _, ref_mem_allowed hW _, fun e => by rw [e], maskW U W,
      maskW_lt _ _, (answer hW _ fun e he => _root_.Ops.compile_correct _ _ _ _ _ _ fun a d v hat => ?_).symm⟩
    obtain ⟨b, hfb⟩ := Option.isSome_iff_exists.1 (hfix e he d (Gate.mem_descs_of_atom hat))
    exact ⟨b, hfb, ref_of_fb hW hfb, fun w hw => stLookup_sound hW hw, fun hst =>
      ⟨hvar he hat hfb hst, (maskW_bit _ W (hvar he hat hfb hst)).symm⟩⟩
  · rintro ⟨hF, rx, hx, ry, hy, hxy, m, -, rfl⟩
    have hW : Admissible I (mkWorld I (known I) (settledList I (known I)) U sh.x sh.y rx ry m) := by
      refine mkWorld_admissible hcons hF hiso (fun k hk => ?_) hx hy hxy
      obtain ⟨e, he, hk⟩ := List.mem_flatMap.1 ((hU k).1 hk)
      obtain ⟨⟨a, d, v⟩, hat, hk⟩ := List.mem_filterMap.1 hk
      dsimp only at hk
      split at hk
      · rename_i b hfb
        obtain ⟨-, hk⟩ := Option.ite_none_right_eq_some.1 hk
        cases hk
        exact List.mem_filterMap.2 ⟨d, List.mem_append_right _ (List.mem_flatMap.2
          ⟨e, he, Gate.mem_descs_of_atom hat⟩), hfb⟩
      · cases hk
    refine ⟨_, hW, ?_⟩
    rw [answer hW m fun e he => _root_.Ops.compile_correct _ _ _ _ _ _ fun a d v hat => ?_, mkWorld_ref_x,
      mkWorld_ref_y hxy]
    obtain ⟨b, hfb⟩ := Option.isSome_iff_exists.1 (hfix e he d (Gate.mem_descs_of_atom hat))
    exact ⟨b, hfb, mkWorld_ref_fixed hF hx hy hxy hfb, fun w hw => mkWorld_val_settled hw, fun hst =>
      ⟨hvar he hat hfb hst, mkWorld_val_var hst (hvar he hat hfb hst)⟩⟩

end Cascade.Ops.RetainedViews

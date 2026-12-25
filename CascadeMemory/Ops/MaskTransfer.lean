import CascadeMemory.Ops.RetainedViews

/-!
# The two finite answer formulas agree without a class hypothesis

A mask over the variables of one retained view is matched by a mask over the variables of any other with the same
gated walks, so that the routes between candidate bearers are the same (`exists_mask`).  Hence the route cone and the
combined cone give the same finite choices for every input and shape (`exists_ansAt_iff`): where only the class of the
combined cone holds, the formula of the route cone also gives the possible answers of the request, by
`Combined.Public.possible_iffT`.  The classes of the two runs differ (`ConeViews.classT_not_classOK`).
-/

set_option autoImplicit false

namespace Cascade.Ops.MaskTransfer

open Prep Reduce Combined Combined.Public RetainedViews
open _root_.Ops hiding Costed

variable {I : Input} {sh : Shape}

theorem holds_iff_cgEval {W : World} {U : List (ℕ × ℕ)} {m : ℕ}
    (hs : ∀ k w, stLookup (SLof I) k = some w → W.val k.1 k.2 = w) (g : Gate)
    (hr : ∀ d ∈ g.descs, W.ref d = fb I d)
    (hu : ∀ k ∈ gateVars I g, W.val k.1 k.2 = m.testBit (U.idxOf k)) :
    g.Holds W ↔ cgEval m (_root_.Ops.compile (fb I) (SLof I) U g) = true := by
  induction g with
  | always => simp [Gate.Holds, _root_.Ops.compile, cgEval]
  | attr a d v =>
    simp only [Gate.Holds, _root_.Ops.compile, hr d (by simp [Gate.descs])]
    cases hb : fb I d with
    | none => simp [cgEval]
    | some b =>
      cases hst : stLookup (SLof I) (a, b) with
      | some w => simp [cgEval, hs _ _ hst, hst]
      | none =>
        have := hu (a, b) (by simp [gateVars, Gate.atoms, hb, hst])
        cases v <;> simp_all [cgEval]
  | not g ih => simp [Gate.Holds, _root_.Ops.compile, cgEval, ih hr hu]
  | and g k hg hk =>
    simp only [gateVars, Gate.descs, Gate.atoms, List.filterMap_append, List.mem_append] at hu hr hg hk
    simp [Gate.Holds, _root_.Ops.compile, cgEval, hg (fun d h => hr d (.inl h)) fun k h => hu k (.inl h),
      hk (fun d h => hr d (.inr h)) fun k h => hu k (.inr h)]
  | or g k hg hk =>
    simp only [gateVars, Gate.descs, Gate.atoms, List.filterMap_append, List.mem_append] at hu hr hg hk
    simp [Gate.Holds, _root_.Ops.compile, cgEval, hg (fun d h => hr d (.inl h)) fun k h => hu k (.inl h),
      hk (fun d h => hr d (.inr h)) fun k h => hu k (.inr h)]

theorem routeG_iff_gwalk {W : World} {es : List GEdge} {cg : Gate → CGate} {m : ℕ}
    (hg : ∀ e ∈ es, (e.gate.Holds W ↔ cgEval m (cg e.gate) = true)) (b c : ℕ) :
    routeG I sh es cg b c m = true ↔ ∃ a z : Fin I.org.n, bget (Reg I sh b) a = true ∧ bget (Reg I sh c) z = true ∧
      ∃ k, 1 ≤ k ∧ k ≤ sh.ℓ ∧ GWalk W I.org.n es k a z := by
  rw [routeG, bMeetC_val]
  simp only [reachWithinC_get]
  constructor
  · rintro ⟨z, hz, ⟨k, h1, h2, a, ha, w⟩, hc⟩
    have ha' : a < I.org.n := by have := bget_lt ha; rwa [Reg, regC_size] at this
    obtain ⟨_, w⟩ := cwalk_gwalk_ces (W := W) (cg := fun e => cg e.gate) (fun e he => (hg e he).2) w ha'
    exact ⟨⟨a, ha'⟩, ⟨z, hz⟩, ha, hc, k, h1, h2, w⟩
  · rintro ⟨a, z, ha, hz, k, h1, h2, w⟩
    exact ⟨z, z.2, ⟨k, h1, h2, a, ha, gwalk_cwalk_ces (cg := fun e => cg e.gate) (fun e he => (hg e he).1) w⟩, hz⟩

theorem exists_mask {es es' : List GEdge} {U U' : List (ℕ × ℕ)} (h : ∀ W, SameWalks I sh es W)
    (h' : ∀ W, SameWalks I sh es' W) (hU : ∀ e ∈ es', ∀ k ∈ gateVars I e.gate, k ∈ U') (m : ℕ) :
    ∃ m' < 2 ^ U'.length, ∀ b ∈ I.bearers sh.x, ∀ c ∈ I.bearers sh.y,
      routeG I sh es (_root_.Ops.compile (fb I) (SLof I) U) b c m =
        routeG I sh es' (_root_.Ops.compile (fb I) (SLof I) U') b c m' := by
  let W : World := ⟨fb I, fun _ => true, fun a b => (stLookup (SLof I) (a, b)).getD (m.testBit (U.idxOf (a, b)))⟩
  have hs k w (hk : stLookup (SLof I) k = some w) : W.val k.1 k.2 = w := by simp [W, hk]
  have hn {g : Gate} {k} (hk : k ∈ gateVars I g) : stLookup (SLof I) k = none := by
    obtain ⟨⟨a, d, v⟩, -, hk⟩ := List.mem_filterMap.1 hk
    dsimp only at hk
    split at hk
    · obtain ⟨hst, hk⟩ := Option.ite_none_right_eq_some.1 hk
      cases hk
      exact Option.isNone_iff_eq_none.1 hst
    · cases hk
  refine ⟨maskW U' W, maskW_lt _ _, fun b hb c hc => Bool.eq_iff_iff.2 ?_⟩
  rw [routeG_iff_gwalk (W := W) fun e _ => holds_iff_cgEval hs _ (fun _ _ => rfl) fun k hk => by simp [W, hn hk],
    routeG_iff_gwalk (W := W) fun e he => holds_iff_cgEval hs _ (fun _ _ => rfl) fun k hk =>
      (maskW_bit _ W (hU e he k hk)).symm]
  refine exists₂_congr fun a z => and_congr_right fun ha => and_congr_right fun hz => exists_congr fun k =>
    and_congr_right fun _ => and_congr_right fun hk => ?_
  have ha := (mem_regList _ a).2 ⟨b, hb, ha⟩
  have hz := (mem_regList _ z).2 ⟨c, hc, hz⟩
  exact (h W a ha z hz k hk).trans (h' W a ha z hz k hk).symm

theorem exists_ansAt_iff (I : Input) (sh : Shape) {rx ry : Option ℕ} (hx : rx ∈ I.candOf sh.x)
    (hy : ry ∈ I.candOf sh.y) (a : Ans) :
    (∃ m < 2 ^ (Uof I sh).length, ansAt I sh rx ry m = a) ↔ ∃ m < 2 ^ (UT I sh).length, ansAtT I sh rx ry m = a := by
  have h W : SameWalks I sh (es2 I sh) W := fun _ ha _ hz _ hk => gwalk_cone_iff ha hz hk
  have h' W : SameWalks I sh (es2T I sh) W := fun _ ha _ hz _ hk => gwalk_tcone_iff ha hz hk
  have mem {d b} (hb : some b ∈ I.candOf d) : b ∈ I.bearers d := List.mem_filterMap.2 ⟨_, hb, rfl⟩
  have key {m m'} (e : ∀ b ∈ I.bearers sh.x, ∀ c ∈ I.bearers sh.y, route I sh b c m = routeT I sh b c m') :
      ansAt I sh rx ry m = ansAtT I sh rx ry m' := by
    unfold ansAt ansAtT routeOpt routeOptT
    cases rx <;> cases ry <;> try rfl
    simp only [e _ (mem hx) _ (mem hy)]
  constructor <;> rintro ⟨m, -, rfl⟩
  · obtain ⟨m', hm, e⟩ := exists_mask (U := Uof I sh) (U' := UT I sh) h h'
      (fun e he k hk => (mem_nub _ _).2 (List.mem_flatMap.2 ⟨e, he, hk⟩)) m
    exact ⟨m', hm, (key fun b hb c hc => (e b hb c hc).trans (routeG_cap ..)).symm⟩
  · obtain ⟨m', hm, e⟩ := exists_mask (U := UT I sh) (U' := Uof I sh) h' h
      (fun e he k hk => (mem_nub _ _).2 (List.mem_flatMap.2 ⟨e, he, hk⟩)) m
    exact ⟨m', hm, key fun b hb c hc => (e b hb c hc).symm.trans (routeG_cap ..)⟩

end Cascade.Ops.MaskTransfer

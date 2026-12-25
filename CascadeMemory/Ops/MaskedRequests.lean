import CascadeMemory.Ops.MaskTransfer

/-!
# Requests of other shapes and uncertain gate references

The finite answer formula of the direct path holds for every request whose presupposition and body are read from the two
referents and a mask of the unsettled variables (`possible_iff_of_reads`).  A link reads its route (`reads_link`), and
what the parts of a negation, conjunction or disjunction read gives what the whole reads (`reads_connectives`).

A gate description with several candidates is handled by cases on its referent (`possible_iff_pinned`).  In each case
it is fixed, or refers to nothing and makes its atoms false (`ref_eq_fb_pinned`), and constraints that only relate the
descriptions so fixed, such as a coreference, are decided and leave the input.
-/

set_option autoImplicit false

namespace Cascade.Ops.MaskedRequests

open Prep Reduce Combined Combined.Public RetainedViews MaskTransfer
open _root_.Ops hiding Costed

variable {I : Input} {sh : Shape} {U : List (ℕ × ℕ)} {σ : SlotInterp} {x y : ℕ}

/-- In every admissible world of `I` the formula `φ` holds iff `F` does of the referents of `x` and `y` and the mask of
the values at `U`. -/
def Reads (σ : SlotInterp) (I : Input) (x y : ℕ) (U : List (ℕ × ℕ)) (φ : RFml)
    (F : Option ℕ → Option ℕ → ℕ → Prop) : Prop :=
  ∀ W, Admissible I W → (rsem σ I W I.laws [] φ ↔ F (W.ref x) (W.ref y) (maskW U W))

theorem maskW_mkWorld {K : List Lit} (hn : U.Nodup) (hs : ∀ k ∈ U, stLookup (settledList I K) k = none)
    {rx ry : Option ℕ} {m : ℕ} (hm : m < 2 ^ U.length) :
    maskW U (mkWorld I K (settledList I K) U x y rx ry m) = m := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < U.length
  · have h := (maskW_bit U (mkWorld I K (settledList I K) U x y rx ry m) (List.getElem_mem hi)).trans
      (mkWorld_val_var (hs _ (List.getElem_mem hi)) (List.getElem_mem hi))
    simpa only [hn.idxOf_getElem] using h
  · have h : 2 ^ U.length ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow ((maskW_lt U _).trans_le h), Nat.testBit_lt_two_pow (hm.trans_le h)]

open Classical in
theorem possible_iff_of_reads {r : Request} {P B : Option ℕ → Option ℕ → ℕ → Prop} (hP : Reads σ I x y U r.presup P)
    (hB : Reads σ I x y U r.body B) (hcons : ∀ c ∈ I.constraints, litConj c = true) {gds : List ℕ}
    (hiso : Isolated I (known I) gds) (hU : ∀ k ∈ U, k.2 ∈ FBS I (known I) gds) (hn : U.Nodup)
    (hs : ∀ k ∈ U, stLookup (SLof I) k = none) (a : Ans) :
    RPossible σ I r a ↔
      Feasible I (known I) ∧ ∃ rx ∈ allowed I (known I) x, ∃ ry ∈ allowed I (known I) y, (x = y → rx = ry) ∧
        ∃ m < 2 ^ U.length, (if P rx ry m then (if B rx ry m then .yes else .no) else .inapplicable) = a := by
  have e {W} (hW : Admissible I W) : rAnswerOf σ I r W = if P (W.ref x) (W.ref y) (maskW U W) then
      (if B (W.ref x) (W.ref y) (maskW U W) then .yes else .no) else .inapplicable := by
    simp only [rAnswerOf, hP W hW, hB W hW]
  constructor
  · rintro ⟨W, hW, rfl⟩
    exact ⟨feasible_of_world hW, _, ref_mem_allowed hW _, _, ref_mem_allowed hW _, fun h => by rw [h], _, maskW_lt U W,
      (e hW).symm⟩
  · rintro ⟨hF, rx, hx, ry, hy, hxy, m, hm, rfl⟩
    have hW := mkWorld_admissible (m := m) hcons hF hiso hU hx hy hxy
    exact ⟨_, hW, by rw [e hW, mkWorld_ref_x, mkWorld_ref_y hxy, maskW_mkWorld hn hs hm]⟩

theorem reads_connectives {φ ψ : RFml} {F H : Option ℕ → Option ℕ → ℕ → Prop} {x y : ℕ} (hφ : Reads σ I x y U φ F)
    (hψ : Reads σ I x y U ψ H) : Reads σ I x y U (.not φ) (fun rx ry m => ¬ F rx ry m) ∧
      Reads σ I x y U (.and φ ψ) (fun rx ry m => F rx ry m ∧ H rx ry m) ∧
        Reads σ I x y U (.or φ ψ) (fun rx ry m => F rx ry m ∨ H rx ry m) :=
  ⟨fun W hW => not_congr (hφ W hW), fun W hW => and_congr (hφ W hW) (hψ W hW), fun W hW => or_congr (hφ W hW) (hψ W hW)⟩

theorem reads_link {h : Array ℕ} {es : List GEdge} (hr1 : ∀ p ∈ subPairs I.org, h.getD p.2 0 < h.getD p.1 0)
    (hr2 : ∀ a, a < I.org.n → h.getD a 0 ≤ I.org.n) (hes : ∀ W, SameWalks I sh es W)
    (hfix : ∀ W, Admissible I W → ∀ e ∈ es, ∀ d ∈ e.gate.descs, W.ref d = fb I d)
    (hU : ∀ e ∈ es, ∀ k ∈ gateVars I e.gate, k ∈ U) {n : ℕ}
    (hσ : ∀ W, σ n I W [sh.x, sh.y] ↔ LinkSem sh.edges sh.ℓ sh.dm I W sh.x sh.y) :
    Reads σ I sh.x sh.y U (.slot n [.d sh.x, .d sh.y]) fun rx ry m => ∃ b c, rx = some b ∧ ry = some c ∧
      routeG I sh es (_root_.Ops.compile (fb I) (SLof I) U) b c m = true := fun W hW =>
  (hσ W).trans <| linkSem_iff_routeG_of_walks hW hr1 hr2 (hes W) _ _ fun e he =>
    holds_iff_cgEval (fun _ _ hk => stLookup_sound hW hk) _ (hfix W hW e he) fun k hk =>
      (maskW_bit _ W (hU e he k hk)).symm

/-- The input `I` with the descriptions of `ds` fixed at the referents `c` and the constraints `cs`. -/
def pinned (I : Input) (ds : List ℕ) (c : ℕ → Option ℕ) (cs : List Fml) : Input :=
  { I with cands := I.cands.mapIdx fun d l => if d ∈ ds then [c d] else l, constraints := cs }

variable {ds : List ℕ} {c : ℕ → Option ℕ} {cs rel : List Fml}

theorem candOf_pinned {d : ℕ} (hd : I.candOf d ≠ []) (hc : d ∈ ds → c d ∈ I.candOf d) :
    (pinned I ds c cs).candOf d = if d ∈ ds then [c d] else I.candOf d := by
  unfold Input.candOf at *
  simp only [pinned, List.getD_eq_getElem?_getD, List.getElem?_mapIdx] at *
  split_ifs at * <;> cases h : I.cands[d]? <;> simp_all

theorem ref_eq_fb_pinned {W : World} (hW : Admissible (pinned I ds c cs) W) {d : ℕ} (hd : d ∈ ds)
    (hc : c d ∈ I.candOf d) : W.ref d = fb (pinned I ds c cs) d := by
  have h := hW.dom d
  have e := (candOf_pinned (ds := ds) (cs := cs) (List.ne_nil_of_mem hc) fun _ => hc).trans (if_pos hd)
  rw [fb, e]
  rw [e, List.mem_singleton] at h
  rw [h]
  cases c d <;> rfl

theorem possible_iff_pinned (hcs : ∀ f, f ∈ I.constraints ↔ f ∈ rel ∨ f ∈ cs)
    (hrel : ∀ f ∈ rel, ∀ W W' : World, (∀ d ∈ ds, W.ref d = W'.ref d) → fsem I W I.laws [] f → fsem I W' I.laws [] f)
    (hσ : ∀ c n W args, σ n (pinned I ds c cs) W args ↔ σ n I W args) (r : Request) (a : Ans) :
    RPossible σ I r a ↔ ∃ c : ℕ → Option ℕ, (∀ d ∈ ds, c d ∈ I.candOf d) ∧
      (∀ f ∈ rel, ∀ W : World, (∀ d ∈ ds, W.ref d = c d) → fsem I W I.laws [] f) ∧
        RPossible σ (pinned I ds c cs) r a := by
  have eb c W env φ : fsem (pinned I ds c cs) W I.laws env φ ↔ fsem I W I.laws env φ :=
    fsem_congr I (pinned I ds c cs) rfl rfl W _ _ φ
  have er c W (φ : RFml) : ∀ env, rsem σ (pinned I ds c cs) W I.laws env φ ↔ rsem σ I W I.laws env φ := by
    induction φ with
    | base φ => exact fun env => eb c W env φ
    | slot n args => exact fun env => hσ c n W _
    | allQ _ _ h h' => intro env; simp only [rsem, h, h']; rfl
    | someQ _ _ h h' => intro env; simp only [rsem, h, h']; rfl
    | _ => simp_all [rsem]
  have ea c W : rAnswerOf σ (pinned I ds c cs) r W = rAnswerOf σ I r W := by
    have h φ : rsem σ (pinned I ds c cs) W (pinned I ds c cs).laws [] φ = rsem σ I W I.laws [] φ :=
      propext (er c W φ [])
    unfold rAnswerOf
    rw [h, h]
  constructor
  · rintro ⟨W, hW, rfl⟩
    refine ⟨W.ref, fun d _ => hW.dom d, fun f hf W' h => hrel f hf W W' (fun d hd => (h d hd).symm)
      (hW.cons f ((hcs f).2 (.inl hf))), W, ⟨fun d => ?_, hW.exist, fun f hf => (eb _ W [] f).2
      (hW.cons f ((hcs f).2 (.inr hf))), hW.rep⟩, ea _ W⟩
    rw [candOf_pinned (List.ne_nil_of_mem (hW.dom d)) fun _ => hW.dom d]
    split_ifs
    · simp
    · exact hW.dom d
  · rintro ⟨c, hc, hT, W, hW, rfl⟩
    have dom d : W.ref d ∈ I.candOf d ∧ (d ∈ ds → W.ref d = c d) := by
      have h := hW.dom d
      by_cases hd : d ∈ ds
      · rw [candOf_pinned (List.ne_nil_of_mem (hc d hd)) (hc d), if_pos hd, List.mem_singleton] at h
        exact ⟨h ▸ hc d hd, fun _ => h⟩
      · by_cases hn : I.candOf d = []
        · unfold Input.candOf at *
          simp only [pinned, List.getD_eq_getElem?_getD, List.getElem?_mapIdx] at *
          split_ifs at *
          cases h : I.cands[d]? <;> simp_all
        · rw [candOf_pinned hn (hc d), if_neg hd] at h
          exact ⟨h, fun h => absurd h hd⟩
    refine ⟨W, ⟨fun d => (dom d).1, hW.exist, fun f hf => ?_, hW.rep⟩, (ea c W).symm⟩
    rcases (hcs f).1 hf with hf | hf
    · exact hT f hf W fun d hd => (dom d).2 hd
    · exact (eb c W [] f).1 (hW.cons f hf)

end Cascade.Ops.MaskedRequests

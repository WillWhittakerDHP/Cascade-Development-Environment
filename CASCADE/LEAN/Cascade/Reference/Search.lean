import Cascade.Frontier
import Cascade.Chain
import Std.Data.HashMap

/-!
# Cascade.Reference.Search — the solving stage of reference evaluation

The parts of the reference evaluator that do not depend on how the structural relations are
supplied: the answer constraint (`ansG`, `ansG_correct`) and attribute literals (`valIs`), the
accumulator-chain form of a qualified quantifier body (`isUnit`, `parts_filter`, `chain_equiv`),
variable orderings for the frontier program — a hash-based ordering whose premises are *checked*
(`fastOK`, `posOK_of_fastOK`) and a fallback ordering whose premises are *proved* (`slowPos`,
`slowLast`, `posOK_slow`) — and the classification of the final states of a run
(`Reference.possOf`, `Reference.finishRun`, `Reference.possOf_has`).

Orderings are heuristics: correctness of the frontier program is proved for every ordering that
satisfies `Frontier.Problem.PosOK`, and nothing here trusts an estimate.
-/

namespace Cascade
open G Frontier Frontier.Problem

/-! ## Attribute literals and the answer constraint -/

/-- `attr a` of bearer `b` has value `v`. -/
def valIs (a b : Nat) (v : Bool) : G := if v then .bit (.val a b) else mkNot (.bit (.val a b))

theorem eval_valIs (w : GV → Nat) (a b : Nat) (v : Bool) :
    (valIs a b v).eval w = true ↔ (decode w).val a b = v := by
  cases v <;> simp [valIs, eval, decode]

/-- The answer constraint: `ans` is the code of the answer in this assignment. -/
def ansG (P B : G) : G :=
  .or (.and (.inSet .ans [0]) (mkAnd P B))
    (.or (.and (.inSet .ans [1]) (mkAnd P (mkNot B))) (.and (.inSet .ans [2]) (mkNot P)))

theorem ansG_correct (w : GV → Nat) (P B : G) (hw : w .ans ∈ [0, 1, 2]) :
    (ansG P B).eval w = true ↔
      w .ans = (if P.eval w then (if B.eval w then Ans.yes else Ans.no) else Ans.inapplicable).code := by
  simp only [ansG, eval, eval_mkAnd, eval_mkNot, List.contains_iff_mem, List.mem_singleton]
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
  cases hP : P.eval w <;> cases hB : B.eval w <;> rcases hw with h | h | h <;>
    simp [h, Ans.code, decide_eq_true_eq]

theorem ansG_eval_congr (w1 w2 : GV → Nat) (P X Y : G) (hP : P.eval w1 = P.eval w2)
    (hXY : X.eval w1 = Y.eval w2) (ha : w1 .ans = w2 .ans) :
    (ansG P X).eval w1 = (ansG P Y).eval w2 := by
  simp only [ansG, eval, eval_mkAnd, eval_mkNot, hP, hXY, ha]

/-! ## The accumulator-chain form of a qualified quantifier body (`Cascade.Chain`) -/

/-- Neutral element of the chain operation (`ff` for ∃, `tt` for ∀). -/
def isUnit (o : Bool) : G → Bool
  | .ff => o
  | .tt => !o
  | _ => false

theorem eval_of_isUnit {o : Bool} {g : G} (h : isUnit o g = true) (w : GV → Nat) :
    g.eval w = Chain.unitB o := by
  cases g <;> cases o <;> simp_all [isUnit, eval, Chain.unitB]

theorem foldl_opB_true (a : Bool) : ∀ bs : List Bool, bs.foldl (Chain.opB true) a = (a || bs.any id)
  | [] => by simp
  | b :: bs => by
    simp only [List.foldl_cons, List.any_cons, id]
    rw [foldl_opB_true]; simp [Chain.opB, Bool.or_assoc]

theorem foldl_opB_false (a : Bool) : ∀ bs : List Bool, bs.foldl (Chain.opB false) a = (a && bs.all id)
  | [] => by simp
  | b :: bs => by
    simp only [List.foldl_cons, List.all_cons, id]
    rw [foldl_opB_false]; simp [Chain.opB, Bool.and_assoc]

theorem parts_filter (o : Bool) (w : GV → Nat) : ∀ gs : List G,
    Chain.accB o (Chain.unitB o) ((gs.filter (fun g => !isUnit o g)).map (·.eval w)) =
      Chain.accB o (Chain.unitB o) (gs.map (·.eval w))
  | [] => rfl
  | g :: gs => by
    have ih := parts_filter o w gs
    by_cases hu : isUnit o g = true
    · simp only [List.filter_cons, hu, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [ih]
      have hg := eval_of_isUnit hu w
      cases o
      · simp only [Chain.accB, List.map_cons, List.foldl_cons, foldl_opB_false] at ih ⊢
        simp [hg, Chain.opB, Chain.unitB]
      · simp only [Chain.accB, List.map_cons, List.foldl_cons, foldl_opB_true] at ih ⊢
        simp [hg, Chain.opB, Chain.unitB]
    · have hu' : isUnit o g = false := by simpa using hu
      simp only [List.filter_cons, hu', Bool.not_false, ite_true, List.map_cons]
      cases o
      · simp only [Chain.accB, List.foldl_cons, foldl_opB_false] at ih ⊢
        simp only [Chain.unitB, Bool.not_false, Chain.opB, Bool.false_eq_true, ite_false,
          Bool.true_and] at ih ⊢
        rw [ih]
      · simp only [Chain.accB, List.foldl_cons, foldl_opB_true] at ih ⊢
        simp only [Chain.unitB, Bool.not_true, Chain.opB, ite_true, Bool.false_or] at ih ⊢
        rw [ih]

theorem eval_orList_any (w : GV → Nat) : ∀ gs : List G, (orList gs).eval w = gs.any (·.eval w)
  | [] => rfl
  | g :: gs => by
    simp only [orList, List.foldr_cons, List.any_cons] at *
    rw [eval_mkOr]; congr 1; exact eval_orList_any w gs

theorem eval_andList_all (w : GV → Nat) : ∀ gs : List G, (andList gs).eval w = gs.all (·.eval w)
  | [] => rfl
  | g :: gs => by
    simp only [andList, List.foldr_cons, List.all_cons] at *
    rw [eval_mkAnd]; congr 1; exact eval_andList_all w gs

/-- **The chain form preserves possible output values.** -/
theorem chain_equiv (vs : List GV) (dom : GV → List Nat) (hdomaux : ∀ j, dom (.aux j) = [0, 1])
    (o : Bool) (P B : G) (gs rest : List G) (hne : gs ≠ [])
    (hP : ∀ u ∈ P.vars, ∀ j, u ≠ .aux j) (hgs : ∀ g ∈ gs, ∀ u ∈ g.vars, ∀ j, u ≠ .aux j)
    (hrest : ∀ c ∈ rest, ∀ u ∈ c.vars, ∀ j, u ≠ .aux j)
    (hB : ∀ w, B.eval w = Chain.accB o (Chain.unitB o) (gs.map (·.eval w))) (k : Nat) :
    (∃ w, (∀ u ∈ vs, w u ∈ dom u) ∧ (∀ c ∈ ansG P B :: rest, c.eval w = true) ∧ w .ans = k) ↔
    (∃ w, (∀ u ∈ vs, w u ∈ dom u) ∧
      (∀ c ∈ ansG P (.bit (.aux (gs.length - 1))) :: (Chain.chain o 0 (Chain.unitG o) gs ++ rest),
        c.eval w = true) ∧ w .ans = k) := by
  have hidx : 0 + gs.length - 1 = gs.length - 1 := by omega
  constructor
  · rintro ⟨w, hd, hc, hk⟩
    let w' := Chain.ext o 0 (Chain.unitG o) gs w
    have hag : ∀ u, (∀ j, u ≠ .aux j) → w' u = w u := fun u hu =>
      Chain.ext_agree o gs 0 _ w u (fun j hj => absurd hj (hu j))
    have hch : ∀ c ∈ Chain.chain o 0 (Chain.unitG o) gs, c.eval w' = true :=
      Chain.ext_chain o gs 0 _ w (fun u hu => by cases o <;> simp [Chain.unitG, G.vars] at hu)
        (fun g hg u hu j hj => absurd hj (hgs g hg u hu j))
    have hgeq : gs.map (·.eval w') = gs.map (·.eval w) := List.map_congr_left (fun g hg =>
      eval_congr g (fun u hu => hag u (hgs g hg u hu)))
    have hlast := Chain.chain_sound o w' gs 0 (Chain.unitG o) hne hch
    rw [hidx, Chain.eval_unitG, hgeq, ← hB] at hlast
    refine ⟨w', ?_, ?_, ?_⟩
    · intro u hu
      by_cases hx : ∃ j, u = .aux j
      · obtain ⟨j, rfl⟩ := hx
        rcases Chain.ext_bit o gs 0 (Chain.unitG o) w (.aux j) with h | h
        · show Chain.ext o 0 (Chain.unitG o) gs w (.aux j) ∈ dom (.aux j)
          rw [h]; exact hd _ hu
        · show Chain.ext o 0 (Chain.unitG o) gs w (.aux j) ∈ dom (.aux j)
          rw [hdomaux]; exact h
      · push_neg at hx; rw [hag u hx]; exact hd u hu
    · intro c hcm
      rcases List.mem_cons.mp hcm with rfl | hcm
      · rw [← hc _ List.mem_cons_self]
        apply ansG_eval_congr
        · exact eval_congr P (fun u hu => hag u (hP u hu))
        · simp only [eval]; exact hlast
        · exact hag .ans (fun j h => by cases h)
      · rcases List.mem_append.mp hcm with h | h
        · exact hch c h
        · rw [eval_congr c (fun u hu => hag u (hrest c h u hu))]
          exact hc c (List.mem_cons_of_mem _ h)
    · rw [hag .ans (fun j h => by cases h)]; exact hk
  · rintro ⟨w, hd, hc, hk⟩
    have hch : ∀ c ∈ Chain.chain o 0 (Chain.unitG o) gs, c.eval w = true := fun c h =>
      hc c (List.mem_cons_of_mem _ (List.mem_append_left _ h))
    have hlast := Chain.chain_sound o w gs 0 (Chain.unitG o) hne hch
    rw [hidx, Chain.eval_unitG, ← hB] at hlast
    refine ⟨w, hd, ?_, hk⟩
    intro c hcm
    rcases List.mem_cons.mp hcm with rfl | hcm
    · rw [← hc _ List.mem_cons_self]
      apply ansG_eval_congr _ _ _ _ _ rfl _ rfl
      simp only [eval]; exact hlast.symm
    · exact hc c (List.mem_cons_of_mem _ (List.mem_append_right _ hcm))

/-! ## Variable orderings: hash-based and checked, or fallback and proved -/

/-- Locality keys of a ground constraint (heuristics): its largest / smallest referenced
description.  Keying by the largest schedules a coupling constraint with the *later* subsystem it
couples (a hub then adds one frontier variable, not all its spokes); keying by the smallest is
sometimes narrower on densely shared local problems.  Correctness never depends on the key. -/
def refKeyMax (c : G) : Nat :=
  c.vars.foldl (fun m u => match u with | .ref d => max m d | _ => m) 0

def refKeyMin (c : G) : Nat :=
  c.vars.foldl (fun m u => match u with | .ref d => min m d | _ => m) (2 ^ 62)

/-- First-occurrence de-duplication with a hash set. -/
def nubFast (l : List GV) : List GV :=
  (l.foldl (fun (acc : Std.HashMap GV Unit × Array GV) u =>
    if acc.1.contains u then acc else (acc.1.insert u (), acc.2.push u)) ({}, #[])).2.toList

def posMap (vs : List GV) : Std.HashMap GV Nat :=
  (vs.foldl (fun (acc : Std.HashMap GV Nat × Nat) u => (acc.1.insert u acc.2, acc.2 + 1))
    ({}, 0)).1

def lastMap (cm : List (G × Nat)) : Std.HashMap GV Nat :=
  cm.foldl (fun m p => p.1.vars.foldl (fun m u => m.insert u (max (m.getD u 0) p.2)) m) {}

def checkPos (pos : GV → Nat) : Nat → List GV → Bool
  | _, [] => true
  | i, u :: l => pos u == i && checkPos pos (i + 1) l

theorem checkPos_spec (pos : GV → Nat) : ∀ (i : Nat) (l : List GV), checkPos pos i l = true →
    ∀ (j : Nat) (h : j < l.length), pos l[j] = i + j
  | _, [], _, j, h => by simp at h
  | i, u :: l, hc, j, h => by
    simp only [checkPos, Bool.and_eq_true, beq_iff_eq] at hc
    cases j with
    | zero => simpa using hc.1
    | succ j =>
      have := checkPos_spec pos (i + 1) l hc.2 j (by simpa using h)
      simp only [List.getElem_cons_succ]; omega

/-- Executable check of the ordering premises (fast path): positions, coverage of the list
`need` of required variables, and last-use bounds. -/
def fastOK (pb : Problem) (need : List GV) (pos lastPos : GV → Nat) : Bool :=
  let arr := pb.vars.toArray
  checkPos pos 0 pb.vars &&
  need.all (fun u => arr[pos u]? == some u) &&
  (pb.annotate pos).all (fun p => p.1.vars.all (fun u => decide (p.2 ≤ lastPos u)))

theorem fastOK_cover {pb : Problem} {need : List GV} {pos lastPos : GV → Nat}
    (h : fastOK pb need pos lastPos = true) : ∀ u ∈ need, u ∈ pb.vars := by
  simp only [fastOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.getElem?_toArray] at h
  intro u hu; exact List.mem_of_getElem? (h.1.2 u hu)

theorem posOK_of_fastOK {pb : Problem} {need : List GV} {pos lastPos : GV → Nat}
    (h : fastOK pb need pos lastPos = true) (hneed : ∀ c ∈ pb.cs, ∀ u ∈ c.vars, u ∈ need) :
    pb.PosOK pos lastPos := by
  have hcov := fastOK_cover h
  simp only [fastOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.getElem?_toArray] at h
  obtain ⟨⟨hpos, -⟩, hlast⟩ := h
  have hpe : ∀ (i : Nat) (h : i < pb.vars.length), pos pb.vars[i] = i := fun i h' => by
    simpa using checkPos_spec pos 0 pb.vars hpos i h'
  refine ⟨?_, fun c hc u hu => hcov u (hneed c hc u hu), hpe, ?_⟩
  · rw [List.nodup_iff_injective_get]
    intro i j hij
    have h1 := hpe i i.2
    have h2 := hpe j j.2
    simp only [List.get_eq_getElem] at hij
    exact Fin.ext (by rw [← h1, ← h2, hij])
  · intro c hc u hu
    exact hlast (c, maxPos pos c) (List.mem_map_of_mem hc) u hu

/-- Fallback ordering, proved correct. -/
def slowPos (vs : List GV) (u : GV) : Nat := vs.idxOf u

def slowLast (pb : Problem) (pos : GV → Nat) (u : GV) : Nat :=
  maxL ((pb.cs.filter (fun c => c.vars.contains u)).map (maxPos pos))

theorem posOK_slow (vs : List GV) (hnd : vs.Nodup) (cs : List G) (dom out)
    (hcov : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ vs) :
    let pb : Problem := ⟨vs, dom, cs, out⟩
    pb.PosOK (slowPos vs) (slowLast pb (slowPos vs)) := by
  intro pb
  refine ⟨hnd, hcov, fun i h => ?_, ?_⟩
  · have hm : vs[i] ∈ vs := List.getElem_mem h
    have hlt : vs.idxOf vs[i] < vs.length := List.idxOf_lt_length_of_mem hm
    have he : vs[vs.idxOf vs[i]] = vs[i] := List.getElem_idxOf hlt
    exact (hnd.getElem_inj_iff).mp he
  intro c hc u hu
  apply le_maxL
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hc, by simpa using hu⟩)

theorem problem_run_none_done (pb : Problem) (pos lastPos : GV → Nat) :
    ∃ F S ops mx, pb.run pos lastPos none = .done F S ops mx := by
  obtain ⟨F, S, ops, mx, h⟩ := pb.loop_done lastPos 0 (pb.sortedAnnot pos) pb.vars [] _ 0 1
  exact ⟨F, S, ops, mx, h⟩

/-! ## Classification of the final states -/

namespace Reference

structure Stats where
  nVars : Nat
  nConstraints : Nat
  constraintSize : Nat
  ops : Nat
  maxStates : Nat
  fastPath : Bool
  deriving Repr

/-- Classify the final states. -/
def possOf (F : List GV) (S : List (List Nat)) : Poss :=
  ⟨S.any (fun s => look .ans F s == 0), S.any (fun s => look .ans F s == 1),
   S.any (fun s => look .ans F s == 2)⟩

def finishRun (budget : Option Nat) (res : Problem.Result) (st : Nat → Nat → Stats) :
    Outcome × Stats :=
  match res with
  | .done F S ops mx => (.verdict (Verdict.ofPoss (possOf F S)), st ops mx)
  | .exhausted i ops => (.exhausted (budget.getD 0) i, st ops 0)

theorem finishRun_verdict {budget res st v x} (h : finishRun budget res st = (.verdict v, x)) :
    ∃ F S ops mx, res = .done F S ops mx ∧ Verdict.ofPoss (possOf F S) = v := by
  unfold finishRun at h
  split at h
  · rename_i F S ops mx
    simp only [Prod.mk.injEq, Outcome.verdict.injEq] at h
    exact ⟨F, S, ops, mx, rfl, h.1⟩
  · simp at h

theorem finishRun_fst_verdict {budget res st v} (h : (finishRun budget res st).1 = .verdict v) :
    ∃ F S ops mx, res = .done F S ops mx ∧ Verdict.ofPoss (possOf F S) = v :=
  finishRun_verdict (x := (finishRun budget res st).2) (by rw [← h])

theorem finishRun_not_unsupported (budget res st r) : (finishRun budget res st).1 ≠ .unsupported r := by
  unfold finishRun; split <;> simp

theorem possOf_has {pb : Problem} {pos lastPos : GV → Nat} (hp : pb.PosOK pos lastPos)
    {budget F S ops mx} (h : pb.run pos lastPos budget = .done F S ops mx)
    (hout : pb.out = fun u => u == .ans) (hans : GV.ans ∈ pb.vars) (a : Ans) :
    (possOf F S).has a = true ↔
      ∃ w, (∀ u ∈ pb.vars, w u ∈ pb.dom u) ∧ (∀ c ∈ pb.cs, c.eval w = true) ∧
        w .ans = a.code := by
  rw [← pb.run_output hp h (by simp [hout]) hans a.code]
  cases a <;> simp [possOf, Poss.has, Ans.code]

end Reference

end Cascade

import Inquiry.Locality

/-!
# Inquiry.Apparent — apparent couplings of the ground problem, and their exact elimination

In the ground problem of a polar question (`Cascade.Input.constraintsG2`) the existence bit
`ex b` of a candidate bearer occurs in one implication `ref d = b+1 → ex b` for every description
that has `b` as a candidate.  Those implications tie every pair of descriptions that share a
candidate bearer into one connected constraint system, even when nothing in the input or the
question can tell whether `b` exists.  Such a coupling is **apparent**: making every such bearer
exist satisfies all the implications at once, whatever the references are.  The same holds for an
attribute bit `val a b` that every report, constraint and the question mention with one polarity
only.  A coupling is **genuine** when the bit occurs with both polarities — a question or
constraint that reads `exists_ b`, two reports with conflicting claims about one attribute of a
shared bearer — and then it stays.

A **fixing** `σ` assigns 0 or 1 to some Boolean variables.  The **polarity certificate**
`monoOK σ true c` checks, by one pass over `c`, that every occurrence of a fixed variable in `c` has
the polarity of its fixed value (positive for 1, negative for 0).  When every constraint passes,
moving the fixed variables to their values never falsifies a constraint (`monoOK_spec`), so the
problem and the problem with the fixed variables substituted (`fixG`) have the same solutions on
every other variable (`fix_iff`).  The certificate is the proof obligation; how `σ` was proposed
(`polarityFixing`, a hash-map pass that is not trusted) does not matter.

The module also gives one-pass forms of the existence constraints (`existFrom`,
`existList_eq_existFrom`, `constraintsFast_eq`) and of the ground domains (`fastDom_eq`): the
definitions in `Cascade.Pipeline` look a candidate list up by its index, which over all
descriptions is quadratic; the forms here read the table once and are proved equal, so replacing
one by the other is a pure cost change.
-/

namespace Inquiry
open Cascade Cascade.G Cascade.Frontier



/-! ## Fixings -/

/-- A partial assignment of fixed values to ground variables. -/
abbrev Fixing := GV → Option Nat

/-- An assignment overridden by a fixing. -/
def over (σ : Fixing) (w : GV → Nat) : GV → Nat := fun u => (σ u).getD (w u)

theorem over_none {σ : Fixing} {u : GV} (h : σ u = none) (w : GV → Nat) : over σ w u = w u := by
  simp [over, h]

theorem over_some {σ : Fixing} {u : GV} {k : Nat} (h : σ u = some k) (w : GV → Nat) :
    over σ w u = k := by
  simp [over, h]

/-- Substitution of the fixed values, with constant folding. -/
def fixG (σ : Fixing) : G → G
  | .tt => .tt
  | .ff => .ff
  | .not g => mkNot (fixG σ g)
  | .and g h => mkAnd (fixG σ g) (fixG σ h)
  | .or g h => mkOr (fixG σ g) (fixG σ h)
  | .inSet v ks => match σ v with
    | some k => if ks.contains k then .tt else .ff
    | none => .inSet v ks
  | .bit v => match σ v with
    | some k => if k != 0 then .tt else .ff
    | none => .bit v

theorem eval_fixG (σ : Fixing) (w : GV → Nat) : ∀ g : G, (fixG σ g).eval w = g.eval (over σ w)
  | .tt => rfl
  | .ff => rfl
  | .not g => by simp only [fixG, eval_mkNot, eval, eval_fixG σ w g]
  | .and g h => by simp only [fixG, eval_mkAnd, eval, eval_fixG σ w g, eval_fixG σ w h]
  | .or g h => by simp only [fixG, eval_mkOr, eval, eval_fixG σ w g, eval_fixG σ w h]
  | .inSet v ks => by
    unfold fixG
    cases hv : σ v with
    | none => simp [eval, over, hv]
    | some k =>
      simp only [eval, over, hv, Option.getD_some]
      split <;> simp_all [eval]
  | .bit v => by
    unfold fixG
    cases hv : σ v with
    | none => simp [eval, over, hv]
    | some k =>
      simp only [eval, over, hv, Option.getD_some]
      split <;> simp_all [eval]

/-- A substituted formula mentions only unfixed variables of the original. -/
theorem vars_fixG (σ : Fixing) : ∀ (g : G) (u : GV), u ∈ (fixG σ g).vars → u ∈ g.vars ∧ σ u = none
  | .tt, u, h => by simp [fixG, vars] at h
  | .ff, u, h => by simp [fixG, vars] at h
  | .not g, u, h => by
    have := vars_fixG σ g u (vars_mkNot _ u h)
    exact ⟨by simpa [vars] using this.1, this.2⟩
  | .and g k, u, h => by
    rcases vars_mkAnd _ _ u h with h' | h'
    · have := vars_fixG σ g u h'; exact ⟨by simp [vars, this.1], this.2⟩
    · have := vars_fixG σ k u h'; exact ⟨by simp [vars, this.1], this.2⟩
  | .or g k, u, h => by
    rcases vars_mkOr _ _ u h with h' | h'
    · have := vars_fixG σ g u h'; exact ⟨by simp [vars, this.1], this.2⟩
    · have := vars_fixG σ k u h'; exact ⟨by simp [vars, this.1], this.2⟩
  | .inSet v ks, u, h => by
    unfold fixG at h
    cases hv : σ v with
    | none => rw [hv] at h; simp only [vars, List.mem_singleton] at h; subst h; exact ⟨by simp [vars], hv⟩
    | some k => simp only [hv] at h; split at h <;> simp [vars] at h
  | .bit v, u, h => by
    unfold fixG at h
    cases hv : σ v with
    | none => rw [hv] at h; simp only [vars, List.mem_singleton] at h; subst h; exact ⟨by simp [vars], hv⟩
    | some k => simp only [hv] at h; split at h <;> simp [vars] at h

/-! ## The polarity certificate -/

/-- `monoOK σ p g`: every occurrence of a fixed variable in `g` under polarity `p` (`true` =
positive) is compatible with its fixed value: raising the formula's truth when the polarity is
positive, lowering it when negative.  One pass over `g`. -/
def monoOK (σ : Fixing) : Bool → G → Bool
  | _, .tt => true
  | _, .ff => true
  | p, .not g => monoOK σ (!p) g
  | p, .and g h => monoOK σ p g && monoOK σ p h
  | p, .or g h => monoOK σ p g && monoOK σ p h
  | p, .bit u => match σ u with
    | none => true
    | some k => if p then k != 0 else k == 0
  | p, .inSet u ks => match σ u with
    | none => true
    | some k => if p then (!(ks.contains 0 || ks.contains 1) || ks.contains k)
      else (!ks.contains k || (ks.contains 0 && ks.contains 1))

/-- **The certificate is sound.**  If the fixed variables hold Boolean values in `w`, then under a
positive polarity the overridden assignment satisfies everything `w` satisfies, and under a
negative polarity the converse. -/
theorem monoOK_spec (σ : Fixing) (w : GV → Nat)
    (hw : ∀ u k, σ u = some k → w u = 0 ∨ w u = 1) :
    ∀ (g : G) (p : Bool), monoOK σ p g = true →
      (p = true → g.eval w = true → g.eval (over σ w) = true) ∧
      (p = false → g.eval (over σ w) = true → g.eval w = true)
  | .tt, _, _ => ⟨fun _ h => h, fun _ h => h⟩
  | .ff, _, _ => ⟨fun _ h => h, fun _ h => h⟩
  | .not g, p, h => by
    have ih := monoOK_spec σ w hw g (!p) h
    refine ⟨fun hp hg => ?_, fun hp hg => ?_⟩
    · subst hp
      simp only [eval, Bool.not_eq_true'] at hg ⊢
      cases e : g.eval (over σ w)
      · rfl
      · have := ih.2 rfl e; rw [this] at hg; cases hg
    · subst hp
      simp only [eval, Bool.not_eq_true'] at hg ⊢
      cases e : g.eval w
      · rfl
      · have := ih.1 rfl e; rw [this] at hg; cases hg
  | .and g k, p, h => by
    simp only [monoOK, Bool.and_eq_true] at h
    have ig := monoOK_spec σ w hw g p h.1
    have ik := monoOK_spec σ w hw k p h.2
    refine ⟨fun hp hgk => ?_, fun hp hgk => ?_⟩
    · simp only [eval, Bool.and_eq_true] at hgk ⊢; exact ⟨ig.1 hp hgk.1, ik.1 hp hgk.2⟩
    · simp only [eval, Bool.and_eq_true] at hgk ⊢; exact ⟨ig.2 hp hgk.1, ik.2 hp hgk.2⟩
  | .or g k, p, h => by
    simp only [monoOK, Bool.and_eq_true] at h
    have ig := monoOK_spec σ w hw g p h.1
    have ik := monoOK_spec σ w hw k p h.2
    refine ⟨fun hp hgk => ?_, fun hp hgk => ?_⟩
    · simp only [eval, Bool.or_eq_true] at hgk ⊢
      exact hgk.elim (fun h1 => Or.inl (ig.1 hp h1)) (fun h1 => Or.inr (ik.1 hp h1))
    · simp only [eval, Bool.or_eq_true] at hgk ⊢
      exact hgk.elim (fun h1 => Or.inl (ig.2 hp h1)) (fun h1 => Or.inr (ik.2 hp h1))
  | .bit u, p, h => by
    unfold monoOK at h
    cases hu : σ u with
    | none =>
      have e : over σ w u = w u := over_none hu w
      exact ⟨fun _ hg => by simpa [eval, e] using hg, fun _ hg => by simpa [eval, e] using hg⟩
    | some k =>
      rw [hu] at h
      have e : over σ w u = k := over_some hu w
      refine ⟨fun hp hg => ?_, fun hp hg => ?_⟩
      · subst hp; simp only [ite_true] at h; simpa [eval, e] using h
      · subst hp
        simp only [Bool.false_eq_true, ite_false, beq_iff_eq] at h
        simp [eval, e, h] at hg
  | .inSet u ks, p, h => by
    unfold monoOK at h
    cases hu : σ u with
    | none =>
      have e : over σ w u = w u := over_none hu w
      exact ⟨fun _ hg => by simpa [eval, e] using hg, fun _ hg => by simpa [eval, e] using hg⟩
    | some k =>
      rw [hu] at h
      have e : over σ w u = k := over_some hu w
      have hb := hw u k hu
      refine ⟨fun hp hg => ?_, fun hp hg => ?_⟩
      · subst hp
        simp only [ite_true, Bool.or_eq_true, Bool.not_eq_true'] at h
        simp only [eval, e] at hg ⊢
        rcases h with h | h
        · rcases hb with hb | hb <;> rw [hb] at hg <;> simp_all
        · exact h
      · subst hp
        simp only [Bool.false_eq_true, ite_false, Bool.or_eq_true, Bool.not_eq_true',
          Bool.and_eq_true] at h
        simp only [eval, e] at hg ⊢
        rcases h with h | h
        · rw [h] at hg; cases hg
        · rcases hb with hb | hb <;> rw [hb] <;> simp_all

/-! ## Exact elimination -/

/-- A fixing that only touches Boolean variables of `dom`, never the output `ans`, with values 0
or 1. -/
structure FixOK (dom : GV → List Nat) (σ : Fixing) : Prop where
  bool : ∀ u k, σ u = some k → dom u = [0, 1] ∧ k ≤ 1
  ans : σ .ans = none

/-- The unfixed variables of a list. -/
def unfixed (σ : Fixing) (vs : List GV) : List GV := vs.filter (fun u => (σ u).isNone)

/-- **Exact elimination of apparent couplings.**  If every constraint passes the polarity
certificate and every constraint variable is among `vs`, the solutions with a given output value
of the original problem and of the substituted problem over the unfixed variables correspond. -/
theorem fix_iff (dom : GV → List Nat) (vs : List GV) (cs : List G) (σ : Fixing)
    (hσ : FixOK dom σ) (hcov : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ vs)
    (hm : ∀ c ∈ cs, monoOK σ true c = true) (x : Nat) :
    (∃ w, Sol vs dom cs w ∧ w .ans = x) ↔
      ∃ w, Sol (unfixed σ vs) dom (cs.map (fixG σ)) w ∧ w .ans = x := by
  classical
  constructor
  · rintro ⟨w0, ⟨hd0, hc0⟩, hx⟩
    -- fixed variables outside `vs` occur in no constraint: give them a Boolean value
    let w : GV → Nat := fun u => if (σ u).isSome ∧ u ∉ vs then 0 else w0 u
    have hagree : ∀ u ∈ vs, w u = w0 u := fun u hu => by simp [w, hu]
    have hd : ∀ u ∈ vs, w u ∈ dom u := fun u hu => by rw [hagree u hu]; exact hd0 u hu
    have hc : ∀ c ∈ cs, c.eval w = true := fun c hc' => by
      rw [eval_congr c (w' := w0) (fun u hu => hagree u (hcov c hc' u hu))]; exact hc0 c hc'
    have hb : ∀ u k, σ u = some k → w u = 0 ∨ w u = 1 := by
      intro u k hu
      by_cases hv : u ∈ vs
      · have h1 := hd u hv
        rw [(hσ.bool u k hu).1] at h1
        simpa using h1
      · left; simp [w, hu, hv]
    have hxw : w .ans = x := by simp [w, hσ.ans, hx]
    refine ⟨w, ⟨fun u hu => hd u (List.mem_filter.mp hu).1, fun c hc' => ?_⟩, hxw⟩
    obtain ⟨c0, hc0', rfl⟩ := List.mem_map.mp hc'
    rw [eval_fixG]
    exact (monoOK_spec σ w hb c0 true (hm c0 hc0')).1 rfl (hc c0 hc0')
  · rintro ⟨w, ⟨hd, hc⟩, hx⟩
    refine ⟨over σ w, ⟨fun u hu => ?_, fun c hc' => ?_⟩, ?_⟩
    · cases hu' : σ u with
      | none =>
        rw [over_none hu' w]
        exact hd u (List.mem_filter.mpr ⟨hu, by simp [hu']⟩)
      | some k =>
        rw [over_some hu' w]
        obtain ⟨hdom, hk⟩ := hσ.bool u k hu'
        rw [hdom]
        rcases Nat.lt_or_ge k 1 with h | h
        · have : k = 0 := by omega
          simp [this]
        · have : k = 1 := by omega
          simp [this]
    · rw [← eval_fixG]; exact hc _ (List.mem_map_of_mem hc')
    · rw [over_none hσ.ans w]; exact hx

/-- The same for satisfiability alone. -/
theorem fix_sat_iff (dom : GV → List Nat) (vs : List GV) (cs : List G) (σ : Fixing)
    (hσ : FixOK dom σ) (hcov : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ vs)
    (hm : ∀ c ∈ cs, monoOK σ true c = true) :
    (∃ w, Sol vs dom cs w) ↔ ∃ w, Sol (unfixed σ vs) dom (cs.map (fixG σ)) w := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨w', hw', -⟩ := (fix_iff dom vs cs σ hσ hcov hm (w .ans)).mp ⟨w, hw, rfl⟩
    exact ⟨w', hw'⟩
  · rintro ⟨w, hw⟩
    obtain ⟨w', hw', -⟩ := (fix_iff dom vs cs σ hσ hcov hm (w .ans)).mpr ⟨w, hw, rfl⟩
    exact ⟨w', hw'⟩

/-! ## Dropping constraints that folded to `tt` -/

def isTT : G → Bool
  | .tt => true
  | _ => false

theorem eval_of_isTT {g : G} (h : isTT g = true) (w : GV → Nat) : g.eval w = true := by
  cases g <;> simp_all [isTT, eval]

theorem sol_dropTT (dom : GV → List Nat) (vs : List GV) (cs : List G) (w : GV → Nat) :
    Sol vs dom (cs.filter (fun c => !isTT c)) w ↔ Sol vs dom cs w := by
  constructor
  · rintro ⟨hd, hc⟩
    refine ⟨hd, fun c hc' => ?_⟩
    by_cases h : isTT c = true
    · exact eval_of_isTT h w
    · exact hc c (List.mem_filter.mpr ⟨hc', by simpa using h⟩)
  · rintro ⟨hd, hc⟩
    exact ⟨hd, fun c hc' => hc c (List.mem_filter.mp hc').1⟩

/-! ## Proposing a fixing (unverified) -/

/-- Existence and attribute bits: the variables whose couplings may be apparent. -/
def apparent : GV → Bool
  | .ex _ => true
  | .val _ _ => true
  | _ => false

/-- Record the polarities of the apparent variables of `g` (`(positive seen, negative seen)`). -/
def polarities (m : Std.HashMap GV (Bool × Bool)) : Bool → G → Std.HashMap GV (Bool × Bool)
  | _, .tt => m
  | _, .ff => m
  | p, .not g => polarities m (!p) g
  | p, .and g h => polarities (polarities m p g) p h
  | p, .or g h => polarities (polarities m p g) p h
  | p, .bit u => if apparent u then
      let (a, b) := m.getD u (false, false)
      m.insert u (if p then (true, b) else (a, true))
    else m
  | _, .inSet u _ => if apparent u then m.insert u (true, true) else m

/-- The proposed fixing: an apparent variable seen with one polarity only is fixed to the value
that satisfies its occurrences.  Unverified; `monoOK` checks it. -/
def polarityFixing (cs : List G) : Std.HashMap GV Nat :=
  let m := cs.foldl (fun m c => polarities m true c) {}
  m.fold (fun acc u pn => match pn with
    | (true, false) => acc.insert u 1
    | (false, true) => acc.insert u 0
    | _ => acc) {}

/-- Read a proposed fixing, keeping only apparent variables with values 0 or 1. -/
def fixingOf (m : Std.HashMap GV Nat) : Fixing := fun u =>
  if apparent u then match m.get? u with
    | some k => if k ≤ 1 then some k else none
    | none => none
  else none

theorem fixingOf_ok (I : Input) (m : Std.HashMap GV Nat) : FixOK I.gdom (fixingOf m) := by
  refine ⟨fun u k h => ?_, by simp [fixingOf, apparent]⟩
  unfold fixingOf at h
  cases u with
  | ex b =>
    simp only [apparent, ite_true] at h
    split at h
    · split at h
      · cases h; exact ⟨rfl, by assumption⟩
      · cases h
    · cases h
  | val a b =>
    simp only [apparent, ite_true] at h
    split at h
    · split at h
      · cases h; exact ⟨rfl, by assumption⟩
      · cases h
    · cases h
  | ref d => simp [apparent] at h
  | ans => simp [apparent] at h
  | aux k => simp [apparent] at h




/-- The existence constraints of one candidate list `c` of description `d`. -/
def existOf (d : Nat) (c : List (Option Nat)) : List G :=
  (c.filterMap id).map (fun b => mkOr (mkNot (mkIn (c.map codeOpt) (.ref d) [b + 1])) (.bit (.ex b)))

/-- The existence constraints of a candidate table from index `k`, in one pass. -/
def existFrom : Nat → List (List (Option Nat)) → List G
  | _, [] => []
  | k, c :: cs => existOf k c ++ existFrom (k + 1) cs

theorem existFrom_eq : ∀ (l : List (List (Option Nat))) (k : Nat),
    existFrom k l = (List.range l.length).flatMap (fun i => existOf (k + i) (l.getD i []))
  | [], k => by simp [existFrom]
  | c :: cs, k => by
    rw [existFrom, existFrom_eq cs (k + 1), List.length_cons, List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map]
    simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    congr 1
    funext i
    rw [Nat.add_assoc, Nat.add_comm 1 i]

theorem existList_eq_existFrom (I : Input) (h : I.cands.length = I.nDesc) :
    I.existList = existFrom 0 I.cands := by
  rw [existFrom_eq, h, Input.existList]
  apply List.flatMap_congr
  intro d hd
  have hd' : d < I.nDesc := List.mem_range.mp hd
  simp [existOf, Input.bearers, Input.existG, refTest, Input.refDom, Input.candOf, hd']

/-- The ground constraints of a polar question with the existence constraints read in one pass
(when the candidate table has its declared length). -/
def constraintsFast (I : Input) (q : Question) : List G :=
  if I.cands.length = I.nDesc then
    let ex := existFrom 0 I.cands
    let rest := ex ++ I.constraints.map (compile I I.laws []) ++ I.reports.map I.reportG
    match I.chainParts q with
    | none => Input.ansG (compile I I.laws [] q.presup) (compile I I.laws [] q.body) :: rest
    | some (o, gs) => Input.ansG (compile I I.laws [] q.presup) (.bit (.aux (gs.length - 1))) ::
        (Chain.chain o 0 (Chain.unitG o) gs ++ rest)
  else I.constraintsG2 q

theorem constraintsFast_eq (I : Input) (q : Question) : constraintsFast I q = I.constraintsG2 q := by
  unfold constraintsFast
  split
  · rename_i h
    rw [← existList_eq_existFrom I h]
    unfold Input.constraintsG2 Input.constraintsG Input.restG
    rcases hcp : I.chainParts q with _ | ⟨o, gs⟩ <;> simp only
  · rfl

/-- The ground domains with the candidate table read once into an array. -/
def fastDom (I : Input) : GV → List Nat :=
  let arr := (I.cands.map (fun c => c.map codeOpt)).toArray
  fun u => match u with
    | .ref d => if d < I.nDesc then (arr[d]?).getD [] else [0]
    | u => I.gdom u

theorem fastDom_eq (I : Input) : fastDom I = I.gdom := by
  funext u
  cases u with
  | ref d =>
    simp only [fastDom, Input.gdom, Input.refDom, Input.candOf]
    split
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_toArray, List.getElem?_map]
      cases I.cands[d]? <;> rfl
    · simp [codeOpt]
  | _ => rfl

/-- The reference variables of the declared descriptions. -/
theorem mem_refVars {I : Input} {d : Nat} (hd : d < I.nDesc) : GV.ref d ∈ I.refVars := by
  simp [Input.refVars, hd]

/-- A variable that is not the reference variable of a declared description has a nonempty
ground domain. -/
theorem gdom_ne_nil_of_undeclared (I : Input) {u : GV} (h : ∀ d, u = .ref d → ¬ d < I.nDesc) :
    I.gdom u ≠ [] := by
  cases u with
  | ref d => simp [Input.gdom, Input.refDom, Input.candOf, h d rfl]
  | ex b => simp [Input.gdom]
  | val a b => simp [Input.gdom]
  | ans => simp [Input.gdom]
  | aux k => simp [Input.gdom]


end Inquiry

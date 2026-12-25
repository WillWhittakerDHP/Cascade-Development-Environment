import CascadeMemory.Support.Separation.Gluing
import Organization.Supplier

/-!
# The relevance closure over a supplier of the structural relations

`Inquiry.closureRunW` reads its input only through the ground constraints, the reference variables and the domains.
`groundRunW` is the same procedure on those three, so it runs over any decider of the structural relations.  When the
decider decides a supplier `A`, every verdict is `semanticAnswerA A I q` (`supplied_sound`), and without allowances
there always is one (`supplied_complete`).  At an organization's own decider it is `closureRunW` (`closureRunW_eq`).

The part kept with the answer contains every variable that a chain of shared constraints links to the answer
(`partOf_of_linked`).  When the search of the rest finishes, it has a state left exactly when
`Cascade.Support.Separation.ReducedOutsideSat` holds (`remainder_search_iff`); for any part, the closure's check of the
rest is that statement (`remainder_iff`).  Then the original constraints whose reduced form lies in the part are
gluable, with no acyclicity (`remainder_gluable`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Closure

open Cascade G Frontier Frontier.Problem Reference _root_.Inquiry

/-- Two variables occur in one constraint. -/
def Shares (cs : List G) (u v : GV) : Prop := ∃ c ∈ cs, u ∈ c.vars ∧ v ∈ c.vars

theorem partOf_of_linked {cs : List G} {u : GV} (h : Relation.ReflTransGen (Shares cs) .ans u) :
    partOf cs u = true := by
  induction h with
  | refl => exact (partOf_sep cs).2
  | tail _ h ih =>
    obtain ⟨c, hc, hu, hv⟩ := h
    rcases (partOf_sep cs).1 c hc with h | h
    · exact h _ hv
    · simp [h _ hu] at ih

theorem solveBlock_sol {dom : GV → List ℕ} {cs : List G} {need pref : List GV} {keep out : GV → Bool} {b : Option ℕ}
    (hcov : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ need) (hn : ∀ u, keep u = true → u ∉ need → dom u ≠ []) {F S ops mx}
    (h : solveBlock dom cs need pref keep out b = .done F S ops mx) :
    (S ≠ [] ↔ ∃ w, Sol need dom cs w) ∧ (out = (· == .ans) → .ans ∈ need → ∀ a : Ans,
      (possOf F S).has a = true ↔ ∃ w, Sol need dom cs w ∧ w .ans = a.code) := by
  obtain ⟨vs, hsub, hext, pos, last, hpos, hrun⟩ := solveBlock_spec dom cs need pref keep out b hcov h
  have hd u (hu : u ∈ vs) (h : u ∉ need) : dom u ≠ [] := hn u ((hext u hu).resolve_left h) h
  refine ⟨?_, fun ho ha a => ?_⟩
  · rw [← sat_list_iff dom cs need vs hcov hsub hd]
    have hS := (run_spec hpos hrun).2
    constructor
    · intro hne
      obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil S hne
      obtain ⟨w, h1, h2, -⟩ := (hS s).1 hs
      exact ⟨w, h1, h2⟩
    · rintro ⟨w, h1, h2⟩
      exact List.ne_nil_of_mem ((hS _).2 ⟨w, h1, h2, rfl⟩)
  · rw [possOf_has hpos hrun ho (hsub _ ha), ← sol_list_iff dom cs need vs hcov hsub hd _ ha]
    simp only [Sol, blockProblem, and_assoc]

theorem outside_cover {cs : List G} {P : GV → Bool} {V : List GV} (hsep : Separated P cs)
    (hV : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ V) : ∀ c ∈ cs.filter (!inside P ·), ∀ u ∈ c.vars, u ∈ V.filter (!P ·) := by
  intro c hc u hu
  obtain ⟨hc, hi⟩ := List.mem_filter.1 hc
  rcases hsep c hc with h | h
  · simp [inside, List.all_eq_true.2 h] at hi
  · exact List.mem_filter.2 ⟨hV c hc u hu, by simp [h u hu]⟩

theorem closureCore_sol {σ : Fixing} {cs : List G} {P : GV → Bool} {V : List GV} {dom : GV → List ℕ} {b : Option ℕ}
    {v : Verdict} (hsep : Separated P cs) (hP : P .ans = true) (hV : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ V) (ha : .ans ∈ V)
    (hn : ∀ u, σ u = none → u ∉ V → dom u ≠ []) {p : Poss}
    (hp : ∀ a : Ans, p.has a = true ↔ ∃ w, Sol V dom cs w ∧ w .ans = a.code)
    (h : (closureCore σ cs P V dom b).1 = .verdict v) : v = .ofPoss p := by
  have hA : ∀ c ∈ cs.filter (inside P), ∀ u ∈ c.vars, u ∈ V.filter P := fun c hc u hu =>
    have ⟨hc, hi⟩ := List.mem_filter.1 hc
    List.mem_filter.2 ⟨hV c hc u hu, List.all_eq_true.1 hi u hu⟩
  have hR := outside_cover hsep hV
  have hk (Q : GV → Bool) u (hu : (Q u && (σ u).isNone) = true) (h : u ∉ V.filter Q) : dom u ≠ [] := by
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hu
    exact hn u hu.2 fun hv => h (List.mem_filter.2 ⟨hv, hu.1⟩)
  have hp a := (hp a).trans (sol_split V dom cs P hsep .ans hP a.code)
  unfold closureCore at h
  simp only at h
  split at h
  · simp at h
  · rename_i F S _ _ eA
    replace eA := (solveBlock_sol hA (hk P) eA).2 rfl (List.mem_filter.2 ⟨ha, hP⟩)
    have key {q : Poss} (hq : ∀ a, p.has a = q.has a) : p = q := by
      have h1 := hq .yes; have h2 := hq .no; have h3 := hq .inapplicable
      cases p; cases q; simp_all [Poss.has]
    have none (hq : ∀ a, p.has a = false) : Verdict.noAdmissible = .ofPoss p := by
      rw [key (q := ⟨false, false, false⟩) fun a => (hq a).trans (by cases a <;> rfl)]; rfl
    split at h
    · rename_i h0
      cases h
      refine none fun a => Bool.eq_false_iff.2 fun ha => ?_
      have := (eA a).2 ((hp a).1 ha).1
      cases a <;> simp_all [Poss.has]
    · split at h
      · simp at h
      · rename_i S' _ _ eR
        replace eR := (solveBlock_sol hR (hk (!P ·)) eR).1
        split at h
        · rename_i h0
          cases h
          exact none fun a => Bool.eq_false_iff.2 fun ha => eR.2 ((hp a).1 ha).2 (List.isEmpty_iff.1 h0)
        · rename_i h0
          cases h
          have hr := eR.1 (by simpa using h0)
          rw [key fun a => Bool.eq_iff_iff.2 ((hp a).trans ((and_iff_left hr).trans (eA a).symm))]

/-- The closure of a ground problem: constraints `cs`, reference variables `refs` and domains `dom`, under a state
allowance `b` and a counted-work allowance `w`, with the operations its two searches counted. -/
def groundRunW (cs : List G) (refs : List GV) (dom : GV → List ℕ) (b w : Option ℕ) : Outcome × ℕ :=
  let σ := (certifiedFixing cs).1
  let cs' := reduceG σ cs
  let r := closureCoreW σ cs' (partOf cs') (.ans :: (cs'.flatMap G.vars ++ refs)) dom b w
  (r.1, r.2.1 + r.2.2.1)

theorem closureRunW_eq (I : Input) (q : Question) (b w : Option ℕ) :
    closureRunW I q b w = groundRunW (Supplied.constraintsG2 I.toA I.org.decider q) (Supplied.refVars I.toA)
      (Supplied.gdom I.toA) b w := by
  rw [← Organization.Supplier.constraintsG2_eq, ← constraintsFast_eq]
  change _ = groundRunW _ _ I.gdom b w
  rw [← fastDom_eq]
  rfl

theorem varsOf_unfixed (I : Input) {σ : Fixing} {cs : List G} {L : List GV} (hr : ∀ d, σ (.ref d) = none)
    (ha : σ .ans = none) (hcov : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ L) (hans : .ans ∈ L) (hrefs : ∀ u ∈ I.refVars, u ∈ L) :
    ∀ u ∈ varsOf I (reduceG σ cs), u ∈ unfixed σ L := by
  intro u hu
  refine List.mem_filter.2 ⟨?_, by simp [(varsOf_spec I σ cs hr ha).2.2.1 u hu]⟩
  simp only [varsOf, List.mem_cons, List.mem_append, List.mem_flatMap] at hu
  rcases hu with rfl | ⟨c, hc, hu⟩ | hu
  · exact hans
  · obtain ⟨c, hc', rfl⟩ := List.mem_map.1 (List.mem_filter.1 hc).1
    exact hcov c hc' u (vars_fixG _ c u hu).1
  · exact hrefs u hu

theorem remainder_iff (I : Input) (q : Question) (P : GV → Bool) :
    let cs := I.constraintsG2 q
    let σ := (certifiedFixing cs).1
    ((∃ w, Sol ((varsOf I (reduceG σ cs)).filter (!P ·)) I.gdom ((reduceG σ cs).filter (!inside P ·)) w) ↔
      Support.Separation.ReducedOutsideSat (I.allVars2 q) I.gdom cs P σ) := by
  classical
  intro cs σ
  have hr := certifiedFixing_ref cs
  have ha := certifiedFixing_ans cs
  obtain ⟨hV, -, -, hd⟩ := varsOf_spec I σ cs hr ha
  have hsub := varsOf_unfixed I hr ha (allVars2_cover I q) (by simp [Input.allVars2])
    fun u hu => by simp [Input.allVars2, hu]
  constructor
  · rintro ⟨w, h1, h2⟩
    refine ⟨fun u => if u ∈ varsOf I (reduceG σ cs) then w u else (I.gdom u).headD 0, fun u _ hP _ => ?_,
      fun c hc hi => ?_⟩
    · by_cases h : u ∈ varsOf I (reduceG σ cs)
      · simpa [h] using h1 u (List.mem_filter.2 ⟨h, by simp [hP]⟩)
      · have := gdom_ne_nil_of_undeclared I (u := u) fun d e hlt => h (e ▸ hd d hlt)
        simp only [h, if_false]
        cases e : I.gdom u with
        | nil => exact absurd e this
        | cons y l => simp
    · have hm : fixG σ c ∈ reduceG σ cs := by
        refine List.mem_filter.2 ⟨List.mem_map_of_mem hc, ?_⟩
        cases h : fixG σ c <;> simp_all [isTT, inside, G.vars]
      rw [eval_congr (w' := w) _ (fun u hu => by simp [hV _ hm u hu])]
      exact h2 _ (List.mem_filter.2 ⟨hm, by simp [hi]⟩)
  · rintro ⟨w, h1, h2⟩
    refine ⟨w, fun u hu => ?_, fun c hc => ?_⟩
    · obtain ⟨hu, hP⟩ := List.mem_filter.1 hu
      have := List.mem_filter.1 (hsub u hu)
      exact h1 u this.1 (by simpa using hP) (by simpa using this.2)
    · obtain ⟨hc, hi⟩ := List.mem_filter.1 hc
      obtain ⟨c, hc', rfl⟩ := List.mem_map.1 (List.mem_filter.1 hc).1
      exact h2 c hc' (by simpa using hi)

theorem remainder_search_iff (I : Input) (q : Question) {pref : List GV} {out : GV → Bool} {b : Option ℕ} {F S ops mx} :
    let cs := I.constraintsG2 q
    let σ := (certifiedFixing cs).1
    let cs' := reduceG σ cs
    let P := partOf cs'
    solveBlock I.gdom (cs'.filter (!inside P ·)) ((varsOf I cs').filter (!P ·)) pref
      (fun u => !P u && (σ u).isNone) out b = .done F S ops mx →
    (S ≠ [] ↔ Support.Separation.ReducedOutsideSat (I.allVars2 q) I.gdom cs P σ) := by
  intro cs σ cs' P h
  have hs := (partOf_sep cs').1
  obtain ⟨hV, -, -, hr⟩ := varsOf_spec I σ cs (certifiedFixing_ref cs) (certifiedFixing_ans cs)
  refine (solveBlock_sol (outside_cover hs hV) (fun u hu hn => ?_) h).1.trans (remainder_iff I q P)
  exact gdom_ne_nil_of_undeclared I fun d e hd =>
    hn (List.mem_filter.2 ⟨e ▸ hr d hd, (Bool.and_eq_true_iff.1 hu).1⟩)

theorem remainder_gluable (I : Input) (q : Question) :
    let cs := I.constraintsG2 q
    let σ := (certifiedFixing cs).1
    let P := partOf (reduceG σ cs)
    Support.Separation.ReducedOutsideSat (I.allVars2 q) I.gdom cs P σ →
    Support.Separation.Gluable (Support.Separation.base (I.allVars2 q) I.gdom) Support.Separation.prem
      (Support.Separation.qv .ans) (Support.Separation.cat cs) (Support.Separation.insFix P σ) := by
  intro cs σ P h
  obtain ⟨hσ, hm⟩ := certifiedFixing_ok I cs
  refine Support.Separation.gluable_fix _ _ _ P σ (fun u k h => hσ.1 u k h) (allVars2_cover I q)
    (fun c hc _ => hm c hc) ?_ .ans (partOf_sep _).2 (certifiedFixing_ans cs) h
  intro c hc
  by_cases ht : isTT c = true
  · left; intro u hu; cases c <;> simp_all [isTT, G.vars]
  · exact (partOf_sep (reduceG σ cs)).1 c (List.mem_filter.2 ⟨hc, by simpa using ht⟩)

section Supplied
variable {A : Atoms} {D : Decider}

theorem supplied_sound (hD : D.Decides A) (I : InputA) (q : Question) {b w : Option ℕ} {v : Verdict}
    (h : (groundRunW (Supplied.constraintsG2 I D q) (Supplied.refVars I) (Supplied.gdom I) b w).1 = .verdict v) :
    v = semanticAnswerA A I q := by
  -- the domains and the fixing do not look at the organization, so any organization gives their properties
  let J : Input := ⟨I.nDesc, I.cands, ⟨0, ⟨(·.elim0), (·.elim0), []⟩, (·.elim0)⟩, I.reports, I.policy, I.constraints,
    I.laws⟩
  set cs := Supplied.constraintsG2 I D q
  obtain ⟨hσ, hm⟩ := certifiedFixing_ok J cs
  obtain ⟨hV, ha, -, hr⟩ := varsOf_spec J _ cs (certifiedFixing_ref cs) (certifiedFixing_ans cs)
  obtain ⟨hsep, hP⟩ := partOf_sep (reduceG (certifiedFixing cs).1 cs)
  have hn u (h : u ∉ varsOf J (reduceG (certifiedFixing cs).1 cs)) : J.gdom u ≠ [] :=
    gdom_ne_nil_of_undeclared J fun d e hd => h (e ▸ hr d hd)
  have hcov := Supplied.allVars2_cover I D q
  have hsub := varsOf_unfixed J (certifiedFixing_ref cs) (certifiedFixing_ans cs) hcov List.mem_cons_self
    fun u hu => List.mem_cons_of_mem _ (List.mem_append_right _ hu)
  refine closureCore_sol hsep hP hV ha (fun u _ => hn u) (p := possSemA A I q) (fun a => ?_) (closureCoreW_verdict h)
  rw [possSemA_has, ← Supplied.ground2_iff_semantic I D hD q _ fun _ h => h]
  simp only [← and_assoc]
  refine (fix_iff J.gdom _ cs _ hσ hcov hm a.code).trans ?_
  rw [← sol_list_iff J.gdom _ _ _ hV hsub (fun u _ => hn u) _ ha]
  simp only [reduceG, sol_dropTT]

theorem supplied_complete (hD : D.Decides A) (I : InputA) (q : Question) :
    (groundRunW (Supplied.constraintsG2 I D q) (Supplied.refVars I) (Supplied.gdom I) none none).1 =
      .verdict (semanticAnswerA A I q) := by
  suffices h : ∃ v, (groundRunW (Supplied.constraintsG2 I D q) (Supplied.refVars I) (Supplied.gdom I) none none).1 =
      .verdict v by
    obtain ⟨v, hv⟩ := h
    rw [hv, supplied_sound hD I q hv]
  have e dom cs need pref keep out : solveBlockW dom cs need pref keep out none none =
      solveBlock dom cs need pref keep out none := by
    simp only [solveBlockW, solveBlock, runW_none]
  unfold groundRunW closureCoreW
  simp only [Option.map_none, e]
  exact closureCore_none_verdict _ _ _ _ _

end Supplied

end Cascade.Inquiry.Closure

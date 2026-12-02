import Inquiry.Inspect

/-!
# Inquiry.Countermodels — finite examples and countermodels (kernel-checked, semantic)

The declarations live in namespace `Inquiry.Examples`.  Every statement here is about the
**declarative semantics** (`Admissible`, `answerOf`, `semanticAnswer`, `Field`, `WhichHolds`);
none is about compiled execution.  The examples are deliberately tiny and domain-neutral; the
furnace/breaker names are labels only, and every physical relation is an explicitly supplied
constraint or report, never part of the theory.

| statement | shows |
|---|---|
| `same_verdict_different_field` | the 3-bit `Poss` record cannot carry the answer–outcome field |
| `volt_resolves`, `spin_splits_two_live`, `thermo_neutral_but_restricts` | the four discrimination grades are different |
| `hum_overlaps` | relational outcome classes need not partition |
| `thermo_indistinguishable` | an offered observation that cannot separate two answer-relevant interpretations |
| `determined_no_split`, `free_unresolved_undiscriminable`, `revision_reopens` | no single linear "phase" order |
| `revision_not_conditioning` | revision is a separate operation, not a conditioning |
| `which_marginals_lose_joint` | statuses + disjunction lose the joint answer family (and a co-reference correlation) |
| `drop_remote_unsound`, `slice_drops_supply_path` | naive slices lose a remote inconsistency / an off-hierarchy supply path |
| `leak_needs`, `leak_supplied` | a missing meaning supply is reported as a composable request |
-/

namespace Inquiry.Examples
open Cascade Inquiry

def H0 : Cascade.FinHigraph 0 := ⟨fun x => x.elim0, fun x => x.elim0, []⟩
def O0 : Org := ⟨0, H0, fun x => x.elim0⟩

/-- A one-description example: description `0` ("the blower motor") has the single candidate
bearer `0`. -/
def fx1 (cs : List Fml) : Input where
  nDesc := 1
  cands := [[some 0]]
  org := O0
  reports := []
  policy := []
  constraints := cs
  laws := []

abbrev d0 : Tm := .d 0
abbrev d1 : Tm := .d 1

/-- attributes: `0` energized, `1` shaft free, `2` thermostat display on -/
abbrev E (v : Bool) : Fml := .attrIs 0 d0 v
abbrev F (v : Bool) : Fml := .attrIs 1 d0 v
abbrev T (v : Bool) : Fml := .attrIs 2 d0 v

/-- Supplied law applied to the received observation "the fan is not rotating": not (energized
and free).  (A supplied law; here it is used only as a constraint.) -/
abbrev fanStill : Fml := .not (.and (E true) (F true))

abbrev Ifan : Input := fx1 [fanStill]
abbrev Ifree : Input := fx1 []

/-- "Is the blower motor energized?" (presupposition: the description refers). -/
abbrev qE : Question := ⟨.denotes d0, E true⟩

abbrev obsVolt : Obs := ⟨"voltage at motor terminals", [E true, E false]⟩
abbrev obsSpin : Obs := ⟨"spin shaft by hand", [F true, F false]⟩
abbrev obsThermo : Obs := ⟨"thermostat display", [T true, T false]⟩
/-- relational: an energized motor may hum or be silent; an unenergized one is silent -/
abbrev obsHum : Obs := ⟨"listen for hum", [E true, .tt]⟩

def w1 (e f t : Bool) : World :=
  ⟨fun d => if d = 0 then some 0 else none, fun _ => true,
   fun a b => if b = 0 then (if a = 0 then e else if a = 1 then f else t) else false⟩

theorem ref0 {cs : List Fml} {W : World} (h : Admissible (fx1 cs) W) : W.ref 0 = some 0 := by
  have := h.dom 0
  simpa [Input.candOf, fx1] using this

theorem fsem_attr0 (I : Input) {W : World} (L : List Law) (env : List Nat) (hr : W.ref 0 = some 0)
    (a : Nat) (v : Bool) : fsem I W L env (.attrIs a d0 v) ↔ W.val a 0 = v := by
  rw [fsem]; simp [d0, Tm.eval, hr]

theorem fsem_den0 (I : Input) {W : World} (L : List Law) (env : List Nat) (hr : W.ref 0 = some 0) :
    fsem I W L env (.denotes d0) := by
  rw [fsem]; simp [d0, Tm.eval, hr]

theorem answerOf_congr (I I' : Input) (hn : I'.nDesc = I.nDesc) (ho : I'.org = I.org)
    (hl : I'.laws = I.laws) (q : Question) (W : World) : answerOf I' q W = answerOf I q W := by
  unfold answerOf
  rw [hl]
  have e1 := fsem_congr I I' hn ho W I.laws [] q.presup
  have e2 := fsem_congr I I' hn ho W I.laws [] q.body
  by_cases h1 : fsem I W I.laws [] q.presup <;> by_cases h2 : fsem I W I.laws [] q.body <;>
    simp [h1, h2, e1, e2]

theorem adm_w1 (cs : List Fml) (e f t : Bool)
    (hc : ∀ c ∈ cs, fsem (fx1 cs) (w1 e f t) [] [] c) : Admissible (fx1 cs) (w1 e f t) := by
  refine ⟨fun d => ?_, fun d b hd hb => rfl, hc, fun r hr => by simp [fx1] at hr⟩
  by_cases h : d = 0
  · subst h; simp [w1, Input.candOf, fx1]
  · have hd : ¬ d < 1 := by omega
    simp [w1, Input.candOf, fx1, h, hd]

theorem fanStill_w1 (I : Input) (L : List Law) (env : List Nat) (e f t : Bool) :
    fsem I (w1 e f t) L env fanStill ↔ ¬ (e = true ∧ f = true) := by
  unfold fanStill
  rw [fsem, fsem, fsem_attr0 I L env rfl, fsem_attr0 I L env rfl]
  simp [w1, E, F]

theorem adm_fan (e f t : Bool) (h : ¬ (e = true ∧ f = true)) : Admissible Ifan (w1 e f t) :=
  adm_w1 _ e f t (fun c hc => by
    simp only [List.mem_singleton] at hc; subst hc; exact (fanStill_w1 _ _ _ e f t).mpr h)

theorem adm_free (e f t : Bool) : Admissible Ifree (w1 e f t) :=
  adm_w1 _ e f t (fun c hc => by simp at hc)

theorem answer_qE {cs : List Fml} {W : World} (hr : W.ref 0 = some 0) :
    answerOf (fx1 cs) qE W = if W.val 0 0 = true then .yes else .no := by
  unfold answerOf
  classical
  show (if fsem (fx1 cs) W [] [] (Fml.denotes d0) then
      (if fsem (fx1 cs) W [] [] (E true) then Ans.yes else Ans.no) else Ans.inapplicable) = _
  rw [if_pos (fsem_den0 _ _ _ hr)]
  by_cases h : W.val 0 0 = true
  · rw [if_pos ((fsem_attr0 _ _ _ hr 0 true).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((fsem_attr0 _ _ _ hr 0 true).mp h')), if_neg h]

theorem fan_cons {W : World} (h : Admissible Ifan W) : ¬ (W.val 0 0 = true ∧ W.val 1 0 = true) := by
  have hc := h.cons fanStill (by simp [Ifan, fx1])
  have hr := ref0 h
  unfold fanStill at hc
  rw [fsem, fsem, fsem_attr0 _ _ _ hr, fsem_attr0 _ _ _ hr] at hc
  exact hc

/-! ## The verdicts -/

theorem possSem_eq (I : Input) (q : Question) (y n i : Bool)
    (hy : PossibleAns I q .yes ↔ y = true) (hn : PossibleAns I q .no ↔ n = true)
    (hi : PossibleAns I q .inapplicable ↔ i = true) : possSem I q = ⟨y, n, i⟩ := by
  unfold possSem
  cases y <;> cases n <;> cases i <;> simp_all

theorem never_inap {cs : List Fml} : ¬ PossibleAns (fx1 cs) qE .inapplicable := by
  rintro ⟨W, hW, ha⟩
  rw [answer_qE (ref0 hW)] at ha
  split at ha <;> cases ha

theorem fan_verdict : semanticAnswer Ifan qE = .underdetermined ⟨true, true, false⟩ := by
  rw [semanticAnswer, possSem_eq Ifan qE true true false]
  · rfl
  · simp only [iff_true]
    exact ⟨w1 true false false, adm_fan _ _ _ (by simp), by rw [answer_qE rfl]; rfl⟩
  · simp only [iff_true]
    exact ⟨w1 false false false, adm_fan _ _ _ (by simp), by rw [answer_qE rfl]; rfl⟩
  · simp only [Bool.false_eq_true, iff_false]; exact never_inap

theorem free_verdict : semanticAnswer Ifree qE = .underdetermined ⟨true, true, false⟩ := by
  rw [semanticAnswer, possSem_eq Ifree qE true true false]
  · rfl
  · simp only [iff_true]
    exact ⟨w1 true false false, adm_free _ _ _, by rw [answer_qE rfl]; rfl⟩
  · simp only [iff_true]
    exact ⟨w1 false false false, adm_free _ _ _, by rw [answer_qE rfl]; rfl⟩
  · simp only [Bool.false_eq_true, iff_false]; exact never_inap

/-! ## Same verdict, different field -/

theorem spin_out0 (I : Input) (L : List Law) (env : List Nat) {W : World} (hr : W.ref 0 = some 0) :
    fsem I W L env (obsSpin.out 0) ↔ W.val 1 0 = true := fsem_attr0 I L env hr 1 true

theorem spin_out1 (I : Input) (L : List Law) (env : List Nat) {W : World} (hr : W.ref 0 = some 0) :
    fsem I W L env (obsSpin.out 1) ↔ W.val 1 0 = false := fsem_attr0 I L env hr 1 false

/-- **Same verdict, different field.** `Ifan` and `Ifree` have the *same* verdict for `qE`, but the
outcome "shaft spins freely" of the spin test excludes `yes` in `Ifan` and not in `Ifree`. -/
theorem same_verdict_different_field :
    semanticAnswer Ifan qE = semanticAnswer Ifree qE ∧
    ¬ Field Ifan qE obsSpin .yes 0 ∧ Field Ifree qE obsSpin .yes 0 := by
  refine ⟨fan_verdict.trans free_verdict.symm, ?_, ?_⟩
  · rintro ⟨W, hW, ha, _, hp⟩
    have hr := ref0 hW
    rw [answer_qE hr] at ha
    have hf := (spin_out0 _ _ _ hr).mp hp
    split at ha
    · exact fan_cons hW ⟨by assumption, hf⟩
    · cases ha
  · exact ⟨w1 true true false, adm_free _ _ _, by rw [answer_qE rfl]; rfl, by decide,
      (spin_out0 _ _ _ rfl).mpr rfl⟩

/-! ## Discrimination grades -/

/-- The voltage test resolves: after either outcome one answer remains. -/
theorem volt_resolves : ∀ o a a', Field Ifan qE obsVolt a o → Field Ifan qE obsVolt a' o → a = a' := by
  rintro o a a' ⟨W, hW, ha, ho, hp⟩ ⟨W', hW', ha', _, hp'⟩
  have hr := ref0 hW; have hr' := ref0 hW'
  rw [answer_qE hr] at ha; rw [answer_qE hr'] at ha'
  have : o = 0 ∨ o = 1 := by simp [obsVolt] at ho; omega
  rcases this with rfl | rfl
  · have h1 := (fsem_attr0 _ _ _ hr 0 true).mp hp
    have h2 := (fsem_attr0 _ _ _ hr' 0 true).mp hp'
    rw [if_pos h1] at ha; rw [if_pos h2] at ha'; rw [← ha, ← ha']
  · have h1 := (fsem_attr0 _ _ _ hr 0 false).mp hp
    have h2 := (fsem_attr0 _ _ _ hr' 0 false).mp hp'
    rw [if_neg (by simp [h1])] at ha; rw [if_neg (by simp [h2])] at ha'; rw [← ha, ← ha']

/-- The spin test splits but does not resolve: "free" leaves only `no`; "stuck" leaves two live
answers (`yes` and `no`). -/
theorem spin_splits_two_live :
    ¬ Field Ifan qE obsSpin .yes 0 ∧ Field Ifan qE obsSpin .no 0 ∧
    Field Ifan qE obsSpin .yes 1 ∧ Field Ifan qE obsSpin .no 1 := by
  refine ⟨same_verdict_different_field.2.1, ?_, ?_, ?_⟩
  · exact ⟨w1 false true false, adm_fan _ _ _ (by simp), by rw [answer_qE rfl]; rfl, by decide,
      (spin_out0 _ _ _ rfl).mpr rfl⟩
  · exact ⟨w1 true false false, adm_fan _ _ _ (by simp), by rw [answer_qE rfl]; rfl, by decide,
      (spin_out1 _ _ _ rfl).mpr rfl⟩
  · exact ⟨w1 false false false, adm_fan _ _ _ (by simp), by rw [answer_qE rfl]; rfl, by decide,
      (spin_out1 _ _ _ rfl).mpr rfl⟩

/-- The thermostat display is answer-neutral (both answers survive both outcomes) yet it *does*
exclude admissible interpretations: it reduces a world count, not the inquiry. -/
theorem thermo_neutral_but_restricts :
    (∀ o < 2, Field Ifan qE obsThermo .yes o ∧ Field Ifan qE obsThermo .no o) ∧
    (∃ W, Admissible Ifan W ∧ ¬ obsThermo.Predicts Ifan W 0) := by
  refine ⟨fun o ho => ?_, ⟨w1 true false false, adm_fan _ _ _ (by simp), fun h => ?_⟩⟩
  · have : o = 0 ∨ o = 1 := by omega
    rcases this with rfl | rfl
    · exact ⟨⟨w1 true false true, adm_fan _ _ _ (by simp), by rw [answer_qE rfl]; rfl, by decide,
        (fsem_attr0 _ _ _ rfl 2 true).mpr rfl⟩,
        ⟨w1 false false true, adm_fan _ _ _ (by simp), by rw [answer_qE rfl]; rfl, by decide,
        (fsem_attr0 _ _ _ rfl 2 true).mpr rfl⟩⟩
    · exact ⟨⟨w1 true false false, adm_fan _ _ _ (by simp), by rw [answer_qE rfl]; rfl, by decide,
        (fsem_attr0 _ _ _ rfl 2 false).mpr rfl⟩,
        ⟨w1 false false false, adm_fan _ _ _ (by simp), by rw [answer_qE rfl]; rfl, by decide,
        (fsem_attr0 _ _ _ rfl 2 false).mpr rfl⟩⟩
  · have := (fsem_attr0 _ _ _ rfl 2 true).mp h.2
    simp [w1] at this

/-! ## Relational outcomes and non-identifiability -/

/-- The hum test's outcome classes overlap (an energized motor may hum or be silent): no
partition.  "Hum" resolves to `yes`; "silent" leaves both answers. -/
theorem hum_overlaps :
    (∃ W, Admissible Ifan W ∧ obsHum.Predicts Ifan W 0 ∧ obsHum.Predicts Ifan W 1) ∧
    ¬ Field Ifan qE obsHum .no 0 ∧ Field Ifan qE obsHum .yes 1 ∧ Field Ifan qE obsHum .no 1 := by
  have htt : ∀ W, fsem Ifan W [] [] (obsHum.out 1) := fun W => by
    show fsem Ifan W [] [] .tt; rw [fsem]; trivial
  refine ⟨⟨w1 true false false, adm_fan _ _ _ (by simp), ⟨by decide,
      (fsem_attr0 _ _ _ rfl 0 true).mpr rfl⟩, ⟨by decide, htt _⟩⟩, ?_, ?_, ?_⟩
  · rintro ⟨W, hW, ha, _, hp⟩
    have hr := ref0 hW
    rw [answer_qE hr, if_pos ((fsem_attr0 _ _ _ hr 0 true).mp hp)] at ha
    cases ha
  · exact ⟨w1 true false false, adm_fan _ _ _ (by simp), by rw [answer_qE rfl]; rfl, by decide, htt _⟩
  · exact ⟨w1 false false false, adm_fan _ _ _ (by simp), by rw [answer_qE rfl]; rfl, by decide, htt _⟩

/-- Two admissible interpretations with different answers and identical predictions under the
thermostat schema: that observation cannot distinguish them. -/
theorem thermo_indistinguishable :
    Admissible Ifan (w1 true false false) ∧ Admissible Ifan (w1 false false false) ∧
    answerOf Ifan qE (w1 true false false) ≠ answerOf Ifan qE (w1 false false false) ∧
    ∀ o, obsThermo.Predicts Ifan (w1 true false false) o ↔
      obsThermo.Predicts Ifan (w1 false false false) o := by
  refine ⟨adm_fan _ _ _ (by simp), adm_fan _ _ _ (by simp), by
    rw [answer_qE rfl, answer_qE rfl]; decide, fun o => ?_⟩
  unfold Obs.Predicts
  refine and_congr_right fun ho => ?_
  have : o = 0 ∨ o = 1 := by simp [obsThermo] at ho; omega
  rcases this with rfl | rfl
  · show fsem _ _ _ _ (T true) ↔ fsem _ _ _ _ (T true)
    rw [fsem_attr0 _ _ _ rfl, fsem_attr0 _ _ _ rfl]; simp [w1]
  · show fsem _ _ _ _ (T false) ↔ fsem _ _ _ _ (T false)
    rw [fsem_attr0 _ _ _ rfl, fsem_attr0 _ _ _ rfl]; simp [w1]

/-! ## No single linear phase order -/

/-- **A resolved inquiry has nothing to discriminate**: when the verdict is determined, no schema
splits.  So "discriminable" is not a stage *on the way to* "resolved". -/
theorem determined_no_split (I : Input) (q : Question) (a : Ans)
    (h : semanticAnswer I q = .determined a) (m : Obs) :
    ¬ ∃ o, Feasible I m o ∧ ∃ a', PossibleAns I q a' ∧ ¬ Field I q m a' o := by
  rw [semanticAnswer_determined_iff] at h
  rintro ⟨o, ⟨W, hW, hp⟩, a', ⟨W', hW', ha'⟩, hn⟩
  apply hn
  have e1 := h.2 W hW; have e2 := h.2 W' hW'
  exact ⟨W, hW, by rw [e1, ← e2, ha'], hp⟩

/-- An unresolved inquiry need not be discriminable by the supplied catalogue: in `Ifree` the
spin test cannot exclude any answer under any outcome. -/
theorem free_unresolved_undiscriminable :
    semanticAnswer Ifree qE = .underdetermined ⟨true, true, false⟩ ∧
    ∀ o < 2, Field Ifree qE obsSpin .yes o ∧ Field Ifree qE obsSpin .no o := by
  refine ⟨free_verdict, fun o ho => ?_⟩
  have : o = 0 ∨ o = 1 := by omega
  rcases this with rfl | rfl
  · exact ⟨⟨w1 true true false, adm_free _ _ _, by rw [answer_qE rfl]; rfl, by decide,
      (spin_out0 _ _ _ rfl).mpr rfl⟩, ⟨w1 false true false, adm_free _ _ _,
      by rw [answer_qE rfl]; rfl, by decide, (spin_out0 _ _ _ rfl).mpr rfl⟩⟩
  · exact ⟨⟨w1 true false false, adm_free _ _ _, by rw [answer_qE rfl]; rfl, by decide,
      (spin_out1 _ _ _ rfl).mpr rfl⟩, ⟨w1 false false false, adm_free _ _ _,
      by rw [answer_qE rfl]; rfl, by decide, (spin_out1 _ _ _ rfl).mpr rfl⟩⟩

/-! ## Revision reopens; revision is not conditioning -/

/-- Source 0 (strict) reported "motor not energized". -/
abbrev Irep : Input :=
  { fx1 [] with reports := [⟨0, 0, 0, false⟩], policy := [(0, .strict)] }

theorem rep_holds {W : World} (h : Admissible Irep W) : W.val 0 0 = false := by
  have := h.rep ⟨0, 0, 0, false⟩ (by simp [Irep])
  simp only [Input.policyOf, Irep, List.find?, beq_self_eq_true, Option.map_some,
    Option.getD_some, reportHolds] at this
  obtain ⟨b, hb, hv⟩ := this
  have hr : W.ref 0 = some 0 := by
    have := h.dom 0; simpa [Input.candOf, Irep, fx1] using this
  rw [hr] at hb; cases hb; exact hv

theorem rep_verdict : semanticAnswer Irep qE = .determined .no := by
  rw [semanticAnswer_determined_iff]
  have hr : ∀ W, Admissible Irep W → W.ref 0 = some 0 := fun W h => by
    have := h.dom 0; simpa [Input.candOf, Irep, fx1] using this
  refine ⟨⟨w1 false false false, ?_⟩, fun W hW => ?_⟩
  · refine ⟨fun d => ?_, fun _ _ _ _ => rfl, fun c hc => by simp [Irep, fx1] at hc,
      fun r hr => ?_⟩
    · by_cases h : d = 0
      · subst h; simp [w1, Input.candOf, Irep, fx1]
      · have hd : ¬ d < 1 := by omega
        simp [w1, Input.candOf, Irep, fx1, h, hd]
    · simp only [Irep, List.mem_singleton] at hr; subst hr
      simp [Input.policyOf, reportHolds, w1]
  · have : answerOf Irep qE W = answerOf (fx1 []) qE W :=
      answerOf_congr (fx1 []) Irep rfl rfl rfl qE W
    rw [this, answer_qE (hr W hW), if_neg (by simp [rep_holds hW])]

theorem retract_verdict :
    semanticAnswer (retractSource Irep 0) qE = .underdetermined ⟨true, true, false⟩ := by
  have hadm : ∀ e, Admissible (retractSource Irep 0) (w1 e false false) := fun e => by
    refine ⟨fun d => ?_, fun _ _ _ _ => rfl, fun c hc => by simp [retractSource, Irep, fx1] at hc,
      fun r hr => ?_⟩
    · by_cases h : d = 0
      · subst h; simp [w1, Input.candOf, retractSource, Irep, fx1]
      · have hd : ¬ d < 1 := by omega
        simp [w1, Input.candOf, retractSource, Irep, fx1, h, hd]
    · simp only [retractSource, Irep, List.mem_singleton] at hr; subst hr
      simp [Input.policyOf, reportHolds, retractSource]
  have hr : ∀ W, Admissible (retractSource Irep 0) W → W.ref 0 = some 0 := fun W h => by
    have := h.dom 0; simpa [Input.candOf, retractSource, Irep, fx1] using this
  have ans : ∀ W, answerOf (retractSource Irep 0) qE W = answerOf (fx1 []) qE W :=
    fun W => answerOf_congr (fx1 []) (retractSource Irep 0) rfl rfl rfl qE W
  rw [semanticAnswer, possSem_eq _ qE true true false]
  · rfl
  · simp only [iff_true]; exact ⟨w1 true false false, hadm true, by rw [ans, answer_qE rfl]; rfl⟩
  · simp only [iff_true]; exact ⟨w1 false false false, hadm false, by rw [ans, answer_qE rfl]; rfl⟩
  · simp only [Bool.false_eq_true, iff_false]
    rintro ⟨W, hW, ha⟩
    rw [ans, answer_qE (hr W hW)] at ha
    split at ha <;> cases ha

/-- **Revision reopens.**  A determined verdict is reopened by a revision (retracting a source). -/
theorem revision_reopens :
    semanticAnswer Irep qE = .determined .no ∧
    semanticAnswer (retractSource Irep 0) qE = .underdetermined ⟨true, true, false⟩ :=
  ⟨rep_verdict, retract_verdict⟩

theorem determined_persists_all (I : Input) (q : Question) (φs : List Fml) (a : Ans)
    (h : semanticAnswer I q = .determined a) :
    semanticAnswer (condAll I φs) q = .determined a ∨
      semanticAnswer (condAll I φs) q = .noAdmissible := by
  rw [semanticAnswer_determined_iff] at h
  by_cases hne : ∃ W, Admissible (condAll I φs) W
  · left
    rw [semanticAnswer_determined_iff]
    refine ⟨hne, fun W hW => ?_⟩
    rw [answerOf_condAll]
    exact h.2 W ((admissible_condAll_iff I φs W).mp hW).1
  · right; exact (semanticAnswer_noAdmissible_iff _ q).mpr hne

/-- **Revision is not conditioning.** No conditioning — no list of accepted observation formulas
whatsoever — turns `Irep` into the revised state: revision is a different operation. -/
theorem revision_not_conditioning (φs : List Fml) :
    semanticAnswer (condAll Irep φs) qE ≠ semanticAnswer (retractSource Irep 0) qE := by
  rw [retract_verdict]
  rcases determined_persists_all Irep qE φs .no rep_verdict with h | h <;> rw [h] <;> decide

/-! ## `which`: statuses and disjunction lose the joint family -/

def fx2 (cs : List Fml) : Input where
  nDesc := 2
  cands := [[some 0, some 1], [some 0, some 1]]
  org := O0
  reports := []
  policy := []
  constraints := cs
  laws := []

abbrev r0 (t : Tm) : Fml := .refIs t 0
/-- exactly one of the two descriptions refers to bearer 0 -/
abbrev consA : Fml := .or (.and (r0 d0) (.not (r0 d1))) (.and (.not (r0 d0)) (r0 d1))
/-- at least one refers to bearer 0 -/
abbrev consB : Fml := .or (r0 d0) (r0 d1)
abbrev IA : Input := fx2 [consA]
abbrev IB : Input := fx2 [consB]
abbrev κw : Fml := .tt
abbrev pw : Fml := r0 (.v 0)

def w2 (x y : Nat) : World :=
  ⟨fun d => if d = 0 then some x else if d = 1 then some y else none, fun _ => true,
   fun _ _ => false⟩

theorem adm_w2 (cs : List Fml) (x y : Nat) (hx : x < 2) (hy : y < 2)
    (hc : ∀ c ∈ cs, fsem (fx2 cs) (w2 x y) [] [] c) : Admissible (fx2 cs) (w2 x y) := by
  refine ⟨fun d => ?_, fun _ _ _ _ => rfl, hc, fun r hr => by simp [fx2] at hr⟩
  by_cases h0 : d = 0
  · subst h0; simp [w2, Input.candOf, fx2] <;> omega
  · by_cases h1 : d = 1
    · subst h1; simp [w2, Input.candOf, fx2] <;> omega
    · have hd : ¬ d < 2 := by omega
      simp [w2, Input.candOf, fx2, h0, h1, hd]

theorem fsem_r0 (I : Input) (W : World) (L : List Law) (env : List Nat) (t : Tm) :
    fsem I W L env (r0 t) ↔ W.ref (t.eval env) = some 0 := by
  unfold r0; rw [fsem]

theorem which_iff (cs : List Fml) (W : World) (x : Nat) :
    WhichHolds (fx2 cs) κw pw W x ↔ x < 2 ∧ W.ref x = some 0 := by
  unfold WhichHolds κw pw
  rw [fsem, fsem_r0]
  simp [fx2, Tm.eval]

theorem consA_w2 (x y : Nat) : fsem IA (w2 x y) [] [] consA ↔ ((x = 0) ≠ (y = 0)) := by
  unfold consA
  simp only [fsem, fsem_r0, d0, d1, Tm.eval, w2]
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]

theorem consB_w2 (x y : Nat) : fsem IB (w2 x y) [] [] consB ↔ (x = 0 ∨ y = 0) := by
  unfold consB
  simp only [fsem, fsem_r0, d0, d1, Tm.eval, w2]
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]

/-- **Marginals lose the joint family.** `IA` and `IB` have the same per-description statuses (each
of the two descriptions is possibly, not certainly, an answer) and the same definite disjunction (in
every admissible interpretation *some* description is an answer, though neither is certainly one) —
yet their joint answer families differ: in `IB` both descriptions can be answers *together*
(co-referring to bearer 0), in `IA` never. -/
theorem which_marginals_lose_joint :
    (∀ x < 2, (∃ W, Admissible IA W ∧ WhichHolds IA κw pw W x) ∧
               (∃ W, Admissible IA W ∧ ¬ WhichHolds IA κw pw W x) ∧
               (∃ W, Admissible IB W ∧ WhichHolds IB κw pw W x) ∧
               (∃ W, Admissible IB W ∧ ¬ WhichHolds IB κw pw W x)) ∧
    (∀ W, Admissible IA W → ∃ x, WhichHolds IA κw pw W x) ∧
    (∀ W, Admissible IB W → ∃ x, WhichHolds IB κw pw W x) ∧
    (∀ x < 2, ¬ ∀ W, Admissible IA W → WhichHolds IA κw pw W x) ∧
    (∃ W, Admissible IB W ∧ WhichHolds IB κw pw W 0 ∧ WhichHolds IB κw pw W 1 ∧
       fsem IB W [] [] (.coref d0 d1)) ∧
    ¬ ∃ W, Admissible IA W ∧ WhichHolds IA κw pw W 0 ∧ WhichHolds IA κw pw W 1 := by
  have aA : ∀ x y, x < 2 → y < 2 → ((x = 0) ≠ (y = 0)) → Admissible IA (w2 x y) :=
    fun x y hx hy h => adm_w2 _ x y hx hy (fun c hc => by
      simp only [IA, List.mem_singleton] at hc; subst hc; exact (consA_w2 x y).mpr h)
  have aB : ∀ x y, x < 2 → y < 2 → (x = 0 ∨ y = 0) → Admissible IB (w2 x y) :=
    fun x y hx hy h => adm_w2 _ x y hx hy (fun c hc => by
      simp only [IB, List.mem_singleton] at hc; subst hc; exact (consB_w2 x y).mpr h)
  have consOf : ∀ {cs : List Fml} {c : Fml} {W}, Admissible (fx2 cs) W → c ∈ cs →
      fsem (fx2 cs) W [] [] c := fun h hc => h.cons _ hc
  refine ⟨fun x hx => ?_, fun W hW => ?_, fun W hW => ?_, fun x hx hall => ?_, ?_, ?_⟩
  · have : x = 0 ∨ x = 1 := by omega
    rcases this with rfl | rfl
    · refine ⟨⟨w2 0 1, aA 0 1 (by decide) (by decide) (by decide), (which_iff _ _ _).mpr ⟨by decide, rfl⟩⟩,
        ⟨w2 1 0, aA 1 0 (by decide) (by decide) (by decide), fun h => by
          simp [which_iff, w2] at h⟩,
        ⟨w2 0 1, aB 0 1 (by decide) (by decide) (by decide), (which_iff _ _ _).mpr ⟨by decide, rfl⟩⟩,
        ⟨w2 1 0, aB 1 0 (by decide) (by decide) (by decide), fun h => by
          simp [which_iff, w2] at h⟩⟩
    · refine ⟨⟨w2 1 0, aA 1 0 (by decide) (by decide) (by decide), (which_iff _ _ _).mpr ⟨by decide, rfl⟩⟩,
        ⟨w2 0 1, aA 0 1 (by decide) (by decide) (by decide), fun h => by
          simp [which_iff, w2] at h⟩,
        ⟨w2 1 0, aB 1 0 (by decide) (by decide) (by decide), (which_iff _ _ _).mpr ⟨by decide, rfl⟩⟩,
        ⟨w2 0 1, aB 0 1 (by decide) (by decide) (by decide), fun h => by
          simp [which_iff, w2] at h⟩⟩
  · have hc := consOf hW (show consA ∈ [consA] from List.mem_singleton_self _)
    unfold consA at hc
    simp only [fsem, fsem_r0, d0, d1, Tm.eval] at hc
    rcases hc with ⟨h, _⟩ | ⟨_, h⟩
    · exact ⟨0, (which_iff _ _ _).mpr ⟨by decide, h⟩⟩
    · exact ⟨1, (which_iff _ _ _).mpr ⟨by decide, h⟩⟩
  · have hc := consOf hW (show consB ∈ [consB] from List.mem_singleton_self _)
    unfold consB at hc
    simp only [fsem, fsem_r0, d0, d1, Tm.eval] at hc
    rcases hc with h | h
    · exact ⟨0, (which_iff _ _ _).mpr ⟨by decide, h⟩⟩
    · exact ⟨1, (which_iff _ _ _).mpr ⟨by decide, h⟩⟩
  · have : x = 0 ∨ x = 1 := by omega
    rcases this with rfl | rfl
    · have := hall (w2 1 0) (aA 1 0 (by decide) (by decide) (by decide))
      simp [which_iff, w2] at this
    · have := hall (w2 0 1) (aA 0 1 (by decide) (by decide) (by decide))
      simp [which_iff, w2] at this
  · refine ⟨w2 0 0, aB 0 0 (by decide) (by decide) (by decide),
      (which_iff _ _ _).mpr ⟨by decide, rfl⟩, (which_iff _ _ _).mpr ⟨by decide, rfl⟩, ?_⟩
    rw [fsem]; exact ⟨0, rfl, rfl⟩
  · rintro ⟨W, hW, h0, h1⟩
    rw [which_iff] at h0 h1
    have hc := consOf hW (show consA ∈ [consA] from List.mem_singleton_self _)
    unfold consA at hc
    simp only [fsem, fsem_r0, d0, d1, Tm.eval] at hc
    rcases hc with ⟨_, h⟩ | ⟨h, _⟩
    · exact h h1.2
    · exact h h0.2

/-! ## Naive slices are unsound -/

/-- Description 1 is remote; a supplied record about it is self-contradictory. -/
def Iremote (cs : List Fml) : Input where
  nDesc := 2
  cands := [[some 0], [some 1, none]]
  org := O0
  reports := []
  policy := []
  constraints := cs
  laws := []

abbrev remoteBad : Fml := .and (.denotes d1) (.not (.denotes d1))
abbrev qDen : Question := ⟨.tt, .denotes d0⟩

/-- **A remote inconsistency.** Dropping the constraint outside the question's component changes the
verdict from `noAdmissible` to `determined yes`: a sufficient view needs the global guard. -/
theorem drop_remote_unsound :
    semanticAnswer (Iremote [remoteBad]) qDen = .noAdmissible ∧
    semanticAnswer (Iremote []) qDen = .determined .yes := by
  constructor
  · rw [semanticAnswer_noAdmissible_iff]
    rintro ⟨W, hW⟩
    have := hW.cons remoteBad (by simp [Iremote])
    unfold remoteBad at this
    rw [fsem, fsem] at this
    exact this.2 this.1
  · rw [semanticAnswer_determined_iff]
    let W : World := ⟨fun d => if d = 0 then some 0 else none, fun _ => true, fun _ _ => false⟩
    refine ⟨⟨W, fun d => ?_, fun _ _ _ _ => rfl, fun c hc => by simp [Iremote] at hc,
      fun r hr => by simp [Iremote] at hr⟩, fun W' hW' => ?_⟩
    · by_cases h0 : d = 0
      · subst h0; simp [W, Input.candOf, Iremote]
      · by_cases h1 : d = 1
        · subst h1; simp [W, Input.candOf, Iremote]
        · have hd : ¬ d < 2 := by omega
          simp [W, Input.candOf, Iremote, h0, h1, hd]
    · have hr : W'.ref 0 = some 0 := by have := hW'.dom 0; simpa [Input.candOf, Iremote] using this
      unfold answerOf
      have ht : fsem (Iremote []) W' [] [] qDen.presup := by show fsem _ _ _ _ .tt; rw [fsem]; trivial
      have hb : fsem (Iremote []) W' [] [] qDen.body := by
        show fsem _ _ _ _ (.denotes d0); rw [fsem]; simp [d0, Tm.eval, hr]
      exact (if_pos ht).trans (if_pos hb)

/-- Motor (description 0) and breaker (description 1, outside the furnace hierarchy).  The
supplied law: the motor is energized iff the breaker is on.  Source 0 (strict) reports the
breaker off. -/
abbrev supplyLaw : Fml :=
  .or (.and (.attrIs 0 d0 true) (.attrIs 0 d1 true)) (.and (.attrIs 0 d0 false) (.attrIs 0 d1 false))

def Ipanel (reps : List Report) : Input where
  nDesc := 2
  cands := [[some 0], [some 1]]
  org := O0
  reports := reps
  policy := [(0, .strict)]
  constraints := [supplyLaw]
  laws := []

abbrev breakerOff : Report := ⟨0, 1, 0, false⟩

def wp (e br : Bool) : World :=
  ⟨fun d => if d = 0 then some 0 else if d = 1 then some 1 else none, fun _ => true,
   fun a b => if a = 0 then (if b = 0 then e else if b = 1 then br else false) else false⟩

theorem panel_refs {reps : List Report} {W : World} (h : Admissible (Ipanel reps) W) :
    W.ref 0 = some 0 ∧ W.ref 1 = some 1 :=
  ⟨by have := h.dom 0; simpa [Input.candOf, Ipanel] using this,
   by have := h.dom 1; simpa [Input.candOf, Ipanel] using this⟩

theorem supplyLaw_iff (I : Input) (W : World) (L : List Law) (env : List Nat)
    (h0 : W.ref 0 = some 0) (h1 : W.ref 1 = some 1) :
    fsem I W L env supplyLaw ↔ W.val 0 0 = W.val 0 1 := by
  unfold supplyLaw
  simp only [fsem, d0, d1, Tm.eval, h0, h1, Option.some.injEq, exists_eq_left']
  cases W.val 0 0 <;> cases W.val 0 1 <;> simp

theorem adm_wp (reps : List Report) (e : Bool) (hr : ∀ r ∈ reps, reportHolds (wp e e) r
    ((Ipanel reps).policyOf r.source)) : Admissible (Ipanel reps) (wp e e) := by
  refine ⟨fun d => ?_, fun _ _ _ _ => rfl, fun c hc => ?_, hr⟩
  · by_cases h0 : d = 0
    · subst h0; simp [wp, Input.candOf, Ipanel]
    · by_cases h1 : d = 1
      · subst h1; simp [wp, Input.candOf, Ipanel]
      · have hd : ¬ d < 2 := by omega
        simp [wp, Input.candOf, Ipanel, h0, h1, hd]
  · simp only [Ipanel, List.mem_singleton] at hc; subst hc
    rw [supplyLaw_iff _ _ _ _ rfl rfl]; simp [wp]

theorem answer_panel {reps : List Report} {W : World} (h : Admissible (Ipanel reps) W) :
    answerOf (Ipanel reps) qE W = if W.val 0 0 = true then .yes else .no := by
  have hr := (panel_refs h).1
  unfold answerOf
  classical
  show (if fsem (Ipanel reps) W [] [] (Fml.denotes d0) then
      (if fsem (Ipanel reps) W [] [] (E true) then Ans.yes else Ans.no) else Ans.inapplicable) = _
  rw [if_pos (fsem_den0 _ _ _ hr)]
  by_cases hv : W.val 0 0 = true
  · rw [if_pos ((fsem_attr0 _ _ _ hr 0 true).mpr hv), if_pos hv]
  · rw [if_neg (fun h' => hv ((fsem_attr0 _ _ _ hr 0 true).mp h')), if_neg hv]

/-- **An off-hierarchy supply path.** With the panel's report the motor question is determined
(`no`); a slice that keeps only the furnace side (drops the breaker's record) leaves it
underdetermined. -/
theorem slice_drops_supply_path :
    semanticAnswer (Ipanel [breakerOff]) qE = .determined .no ∧
    semanticAnswer (Ipanel []) qE = .underdetermined ⟨true, true, false⟩ := by
  constructor
  · rw [semanticAnswer_determined_iff]
    refine ⟨⟨wp false false, adm_wp _ false fun r hr => ?_⟩, fun W hW => ?_⟩
    · simp only [List.mem_singleton] at hr; subst hr
      simp [Input.policyOf, Ipanel, breakerOff, reportHolds, wp]
    · rw [answer_panel hW]
      obtain ⟨h0, h1⟩ := panel_refs hW
      have hl := (supplyLaw_iff _ _ _ _ h0 h1).mp (hW.cons supplyLaw (by simp [Ipanel]))
      have hrep := hW.rep breakerOff (by simp [Ipanel])
      simp [Input.policyOf, Ipanel, reportHolds, h1] at hrep
      rw [if_neg (by rw [hl, hrep]; decide)]
  · rw [semanticAnswer, possSem_eq _ qE true true false]
    · rfl
    · simp only [iff_true]
      exact ⟨wp true true, adm_wp _ true (by simp), by
        rw [answer_panel (adm_wp _ true (by simp))]; rfl⟩
    · simp only [iff_true]
      exact ⟨wp false false, adm_wp _ false (by simp), by
        rw [answer_panel (adm_wp _ false (by simp))]; rfl⟩
    · simp only [Bool.false_eq_true, iff_false]
      rintro ⟨W, hW, ha⟩
      rw [answer_panel hW] at ha
      split at ha <;> cases ha

/-! ## A missing meaning supply -/

/-- "There is a leak here": predicate slot 0 (a supplied "leak at location" law) applied to
the stain description.  No law is supplied. -/
abbrev Ileak : Input := fx1 []
abbrev qLeak : Question := ⟨.denotes d0, .law 0 [d0]⟩

theorem leak_needs : questionNeeds Ileak qLeak = [.law 0 1] := by decide

/-- Supplying a law of the right arity (any body) removes the need. -/
theorem leak_supplied (body : Fml) :
    questionNeeds (appendLaws Ileak [⟨1, body⟩]) qLeak = [] := by
  simp [questionNeeds, needs, needsT, lawNeed, appendLaws, Ileak, fx1, qLeak, d0]

end Inquiry.Examples

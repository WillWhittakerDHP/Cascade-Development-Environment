import Cascade.Core
import Cascade.Examples.Listed
import Cascade.Decomposition
import Inquiry.Countermodels
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# Cascade.Examples.Inference — inference patterns through the general core

Every statement `Reference.run I (.polar q) none = .verdict v` below is **kernel-checked**: it is obtained
from the declarative answer by `Cascade.Reference.run_eq_semanticAnswer`, with `checkWF`/`checkQ` decided
in the kernel.  (`Reference.run` does not reduce in the kernel — `compile` and `mergeSort` are
well-founded recursions — so no statement relies on evaluating it by `decide`; the case bank
`tests/CaseBank.lean` executes the compiled procedure on the inputs of the first nine rows below.)
Declarative answers are computed from finite answer-exact lists (`Cascade.semanticAnswer_of_exact`)
or obtained from a listed model through an answer-exact encoding (`Cascade.Translates`).

| example | input | verdicts |
|---|---|---|
| `conflict_run` | conflicting testimony about two descriptions | co-reference open under `record`, `no` under `strict` |
| `pairwise_joint_run` | three descriptions, two constraint families | pairwise co-reference open in both, joint `yes`/`no` |
| `disjunction_run` | one description, Gas or Electric (`Hx`) | disjunction `yes`, each disjunct open |
| `testimony_run` | reference and testimony under three policies | `{yes,no,inap}`, `{yes,inap}`, `yes` |
| `cycle_run` | odd cycle against chain | closed cycle `noAdmissible`, chain open |
| `annihilation_run` | Heater with an emptied Vent | support `yes`, atom membership `no` on both models |
| `motor_breaker_run` | a report about another bearer through a supplied law | `no` with the report, open without |
| `revision_run` | retracting a source | `no` → open |
| `qualification_filter_run` | qualification as parameter or filter | parameter open, filter `yes` |
| `coref_certain_bearer_open` | two descriptions constrained to co-refer | co-reference `yes`, the bearer open |
| `response_translate` | supplied response laws | the response is a definitional law |
-/

namespace Cascade.Examples.Inference
open Cascade Cascade.FinHigraph Cascade.Examples.Organization Cascade.Examples

/-! ## Helpers -/

theorem adm_of {I : Input} {W : World}
    (hdom : ∀ d < I.nDesc, W.ref d ∈ I.cands.getD d [])
    (hout : ∀ d, I.nDesc ≤ d → W.ref d = none)
    (hex : ∀ b, W.ex b = true)
    (hcons : ∀ c ∈ I.constraints, fsem I W I.laws [] c)
    (hrep : ∀ r ∈ I.reports, reportHolds W r (I.policyOf r.source)) : Admissible I W := by
  refine ⟨fun d => ?_, fun d b _ _ => hex b, hcons, hrep⟩
  unfold Input.candOf
  by_cases hd : d < I.nDesc
  · simp only [hd, ↓reduceIte]; exact hdom d hd
  · simp only [hd, ↓reduceIte]; rw [hout d (by omega)]; simp

/-- The organization with no blobs. -/
abbrev O0 : Org := Inquiry.Examples.O0

/-! ## Conflicting testimony and identity -/

/-- Two descriptions: d0 refers to bearer 0, d1 to bearer 0 or 1.  Sources 0 and 1 report
attribute 0 of d0 true and of d1 false, both under policy `p`. -/
def Iconf (p : Policy) : Input :=
  ⟨2, [[some 0], [some 0, some 1]], O0, [⟨0, 0, 0, true⟩, ⟨1, 1, 0, false⟩], [(0, p), (1, p)],
   [], []⟩

/-- Do d0 and d1 co-refer? -/
def qCo : Question := ⟨.tt, .coref (.d 0) (.d 1)⟩

/-- Both descriptions refer to bearer 0, which has attribute 0. -/
def wCo : World := ⟨fun d => if d < 2 then some 0 else none, fun _ => true,
  fun a b => a == 0 && b == 0⟩

/-- Description `d` refers to bearer `d`; only bearer 0 has attribute 0. -/
def wSep : World := ⟨fun d => if d < 2 then some d else none, fun _ => true,
  fun a b => a == 0 && b == 0⟩

theorem iconf_policy (p : Policy) (r : Report) (hr : r ∈ (Iconf p).reports) :
    (Iconf p).policyOf r.source = p := by
  simp only [Iconf, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> simp [Input.policyOf, Iconf]

theorem fsem_qCo (p : Policy) (W : World) (L : List Law) (env : List Nat) :
    fsem (Iconf p) W L env (.coref (.d 0) (.d 1)) ↔ ∃ b, W.ref 0 = some b ∧ W.ref 1 = some b := by
  rw [fsem]; rfl

theorem adm_conf (p : Policy) (W : World) (hW : W = wCo ∨ W = wSep)
    (hrep : ∀ r ∈ (Iconf p).reports, reportHolds W r p) : Admissible (Iconf p) W :=
  adm_of (fun d hd => by
      simp only [Iconf] at hd
      rcases hW with rfl | rfl <;> interval_cases d <;> simp [Iconf, wCo, wSep])
    (fun d hd => by
      simp only [Iconf] at hd
      rcases hW with rfl | rfl <;> simp [wCo, wSep] <;> omega)
    (fun b => by rcases hW with rfl | rfl <;> rfl)
    (fun c hc => by simp [Iconf] at hc)
    (fun r hr => by rw [iconf_policy p r hr]; exact hrep r hr)

theorem wSep_strict : ∀ r ∈ (Iconf .strict).reports, reportHolds wSep r .strict := by
  intro r hr
  simp only [Iconf, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨0, rfl, rfl⟩
  · exact ⟨1, rfl, rfl⟩

/-- Under `record` the reports constrain nothing, and the co-reference question is open. -/
theorem conflict_record :
    semanticAnswer (Iconf .record) qCo = .underdetermined ⟨true, true, false⟩ := by
  have hco : fsem (Iconf .record) wCo (Iconf .record).laws [] (.coref (.d 0) (.d 1)) :=
    (fsem_qCo _ _ _ _).mpr ⟨0, rfl, rfl⟩
  have hsep : ¬ fsem (Iconf .record) wSep (Iconf .record).laws [] (.coref (.d 0) (.d 1)) := by
    rw [fsem_qCo]; rintro ⟨b, h1, h2⟩
    simp only [wSep] at h1 h2
    rw [← h1] at h2; simp at h2
  have ex : AnswerExact (Iconf .record) qCo [wCo, wSep] :=
    { adm := by
        intro W hW
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
        exact adm_conf _ W hW (fun _ _ => trivial)
      cover := cover_tt ⟨wCo, by simp, hco⟩ ⟨wSep, by simp, hsep⟩ }
  have h1 : answerOf (Iconf .record) qCo wCo = boolAns true :=
    answerOf_tt_of _ _ wCo true (by simp [hco])
  have h2 : answerOf (Iconf .record) qCo wSep = boolAns false :=
    answerOf_tt_of _ _ wSep false (by simp [hsep])
  rw [semanticAnswer_of_exact ex]
  simp only [List.map_cons, List.map_nil, h1, h2]
  decide

/-- **Strict testimony decides identity.**  Under `strict` both reports are accurate of the
bearers of their descriptions; conflicting claims force distinct bearers, so the descriptions
certainly do not co-refer. -/
theorem conflict_strict : semanticAnswer (Iconf .strict) qCo = .determined .no := by
  have hsep : ¬ fsem (Iconf .strict) wSep (Iconf .strict).laws [] (.coref (.d 0) (.d 1)) := by
    rw [fsem_qCo]; rintro ⟨b, h1, h2⟩
    simp only [wSep] at h1 h2
    rw [← h1] at h2; simp at h2
  have ex : AnswerExact (Iconf .strict) qCo [wSep] :=
    { adm := by
        intro W hW
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
        subst hW
        exact adm_conf _ _ (Or.inr rfl) wSep_strict
      cover := cover_tt_const false
        (fun W hW => by
          simp only [Bool.false_eq_true, iff_false]
          intro h
          rw [fsem_coref_iff] at h
          exact strict_conflict_forbids_coref (r := ⟨0, 0, 0, true⟩) (s := ⟨1, 1, 0, false⟩)
            hW (by simp [Iconf]) (by simp [Iconf])
            (iconf_policy _ _ (by simp [Iconf])) (iconf_policy _ _ (by simp [Iconf]))
            rfl (by decide) h)
        ⟨wSep, by simp, adm_conf _ _ (Or.inr rfl) wSep_strict⟩ }
  have h2 : answerOf (Iconf .strict) qCo wSep = boolAns false :=
    answerOf_tt_of _ _ wSep false (by simp [hsep])
  rw [semanticAnswer_of_exact ex]
  simp only [List.map_cons, List.map_nil, h2]
  decide

theorem conflict_run :
    Reference.run (Iconf .record) (.polar qCo) none = .verdict (.underdetermined ⟨true, true, false⟩) ∧
      Reference.run (Iconf .strict) (.polar qCo) none = .verdict (.determined .no) := by
  rw [Reference.run_eq_semanticAnswer _ _ (by decide) (by decide),
    Reference.run_eq_semanticAnswer _ _ (by decide) (by decide), conflict_record, conflict_strict]
  exact ⟨rfl, rfl⟩

/-! ## Pairwise co-reference does not determine joint answers -/

def w3 (x y z : Nat) : World :=
  ⟨fun d => if d = 0 then some x else if d = 1 then some y else if d = 2 then some z else none,
   fun _ => true, fun _ _ => false⟩

/-- A co-reference pattern as an interpretation (class labels used as bearers). -/
def encPat (p : Listed.Pat) : World := w3 (p 0).val (p 1).val (p 2).val

def co (i j : Fin 3) : Fml := .coref (.d i.val) (.d j.val)

def exactlyTwoF : Fml :=
  .or (.or (.and (co 0 1) (.not (co 1 2))) (.and (co 1 2) (.not (co 0 1))))
    (.and (co 0 2) (.not (co 0 1)))

def allOrNoneF : Fml :=
  .or (.and (co 0 1) (.and (co 1 2) (co 0 2)))
    (.and (.not (co 0 1)) (.and (.not (co 1 2)) (.not (co 0 2))))

def Ijoint (c : Fml) : Input :=
  ⟨3, [[some 0, some 1, some 2], [some 0, some 1, some 2], [some 0, some 1, some 2]], O0, [], [],
   [c], []⟩

/-- Family F1 (exactly one pair co-refers) and F2 (all or none), as world-restricting
constraints. -/
abbrev IF1 : Input := Ijoint exactlyTwoF
abbrev IF2 : Input := Ijoint allOrNoneF

def qco (i j : Fin 3) : Question := ⟨.tt, co i j⟩
def qTwo : Question := ⟨.tt, exactlyTwoF⟩

theorem w3_out (x y z : Nat) {d : Nat} (hd : 3 ≤ d) : (w3 x y z).ref d = none := by
  simp only [w3]; split_ifs <;> first | rfl | omega

theorem w3_ref (x y z : Nat) (i : Fin 3) : (w3 x y z).ref i.val = some (![x, y, z] i) := by
  fin_cases i <;> rfl

theorem fsem_co_encPat (I : Input) (L : List Law) (env : List Nat) (p : Listed.Pat)
    (i j : Fin 3) : fsem I (encPat p) L env (co i j) ↔ p i = p j := by
  unfold co encPat
  rw [fsem]
  simp only [Tm.eval, w3_ref]
  fin_cases i <;> fin_cases j <;> simp [Fin.val_inj] <;> exact eq_comm

theorem fsem_two_encPat (I : Input) (L : List Law) (env : List Nat) (p : Listed.Pat) :
    fsem I (encPat p) L env exactlyTwoF ↔ Listed.exactlyTwo p = true := by
  simp only [exactlyTwoF, fsem_or, fsem_and, fsem_not, fsem_co_encPat,
    Listed.exactlyTwo, Listed.same, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]

theorem fsem_aon_encPat (I : Input) (L : List Law) (env : List Nat) (p : Listed.Pat) :
    fsem I (encPat p) L env allOrNoneF ↔
      ((p 0 = p 1 ∧ p 1 = p 2 ∧ p 0 = p 2) ∨ (p 0 ≠ p 1 ∧ p 1 ≠ p 2 ∧ p 0 ≠ p 2)) := by
  simp only [allOrNoneF, fsem_or, fsem_and, fsem_not, fsem_co_encPat, ne_eq]

theorem encPat_dom (p : Listed.Pat) (c : Fml) :
    ∀ d < (Ijoint c).nDesc, (encPat p).ref d ∈ (Ijoint c).cands.getD d [] := by
  intro d hd
  have hv : ∀ x : Fin 3, some x.val ∈ [some 0, some 1, some 2] := by decide
  simp only [Ijoint] at hd
  interval_cases d
  · exact hv (p 0)
  · exact hv (p 1)
  · exact hv (p 2)

theorem adm_encPat (c : Fml) (p : Listed.Pat) (hc : fsem (Ijoint c) (encPat p) [] [] c) :
    Admissible (Ijoint c) (encPat p) :=
  adm_of (encPat_dom p c)
    (fun d hd => by
      simp only [Ijoint] at hd
      exact w3_out _ _ _ hd)
    (fun _ => rfl)
    (fun c' hc' => by simp only [Ijoint, List.mem_singleton] at hc'; subst hc'; exact hc)
    (fun r hr => by simp [Ijoint] at hr)

/-- Generic pairwise translation for a family whose members satisfy the constraint. -/
theorem tr_pair (c : Fml) (fam : List Listed.Pat)
    (hfam : ∀ p ∈ fam, fsem (Ijoint c) (encPat p) [] [] c) (i j : Fin 3)
    (hyes : ∃ p ∈ fam, p i = p j) (hno : ∃ p ∈ fam, p i ≠ p j) :
    Translates (Ijoint c) (qco i j) fam encPat (fun p => Listed.same p i j) where
  exact :=
    { adm := by
        intro W hW
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hW
        exact adm_encPat c p (hfam p hp)
      cover := by
        obtain ⟨p1, hp1, e1⟩ := hyes
        obtain ⟨p2, hp2, e2⟩ := hno
        exact cover_tt ⟨encPat p1, List.mem_map_of_mem hp1, (fsem_co_encPat _ _ _ _ i j).mpr e1⟩
          ⟨encPat p2, List.mem_map_of_mem hp2, fun h => e2 ((fsem_co_encPat _ _ _ _ i j).mp h)⟩ }
  ans := fun p _ => answerOf_tt_of _ _ _ _ (by
    rw [fsem_co_encPat]; simp [Listed.same])

theorem F1_sat : ∀ p ∈ Listed.F1, fsem IF1 (encPat p) [] [] exactlyTwoF := by
  intro p hp
  rw [fsem_two_encPat]
  revert p; decide

theorem F2_sat : ∀ p ∈ Listed.F2, fsem IF2 (encPat p) [] [] allOrNoneF := by
  intro p hp
  rw [fsem_aon_encPat]
  simp only [Listed.F2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> decide

theorem tr_two_F1 : Translates IF1 qTwo Listed.F1 encPat Listed.exactlyTwo where
  exact :=
    { adm := by
        intro W hW
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hW
        exact adm_encPat _ p (F1_sat p hp)
      cover := cover_tt_const true
        (fun W hW => by simp only [iff_true]; exact hW.cons _ (by simp [Ijoint]))
        ⟨encPat ![0, 0, 1], List.mem_map_of_mem (by simp [Listed.F1]),
          adm_encPat _ _ (F1_sat _ (by simp [Listed.F1]))⟩ }
  ans := fun p _ => answerOf_tt_of _ _ _ _ (fsem_two_encPat _ _ _ p)

theorem tr_two_F2 : Translates IF2 qTwo Listed.F2 encPat Listed.exactlyTwo where
  exact :=
    { adm := by
        intro W hW
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hW
        exact adm_encPat _ p (F2_sat p hp)
      cover := cover_tt_const false
        (fun W hW => by
          have hc : fsem IF2 W IF2.laws [] allOrNoneF := hW.cons _ (by simp [Ijoint])
          simp only [Bool.false_eq_true, iff_false]
          simp only [allOrNoneF, exactlyTwoF, fsem_or, fsem_and, fsem_not] at hc ⊢
          tauto)
        ⟨encPat ![0, 0, 0], List.mem_map_of_mem (by simp [Listed.F2]),
          adm_encPat _ _ (F2_sat _ (by simp [Listed.F2]))⟩ }
  ans := fun p _ => answerOf_tt_of _ _ _ _ (fsem_two_encPat _ _ _ p)

theorem F1_pairs : ∀ i j : Fin 3, i ≠ j →
    (∃ p ∈ Listed.F1, p i = p j) ∧ (∃ p ∈ Listed.F1, p i ≠ p j) := by
  decide

theorem F2_pairs : ∀ i j : Fin 3, i ≠ j →
    (∃ p ∈ Listed.F2, p i = p j) ∧ (∃ p ∈ Listed.F2, p i ≠ p j) := by
  decide

/-- **Pairwise co-reference does not determine joint answers**, in the core: the verdicts are
obtained from the listed model `Listed.pairwise_same_joint_differs` through answer-exact
encodings. -/
theorem pairwise_joint_core :
    (∀ i j : Fin 3, i ≠ j → (∃ p, semanticAnswer IF1 (qco i j) = .underdetermined p) ∧
        (∃ p, semanticAnswer IF2 (qco i j) = .underdetermined p)) ∧
      semanticAnswer IF1 qTwo = .determined .yes ∧ semanticAnswer IF2 qTwo = .determined .no := by
  obtain ⟨hpair, h1, h2⟩ := Listed.pairwise_same_joint_differs
  refine ⟨fun i j hij => ⟨?_, ?_⟩, (translate_determined tr_two_F1 true).mp h1,
    (translate_determined tr_two_F2 false).mp h2⟩
  · obtain ⟨hy, hn⟩ := F1_pairs i j hij
    exact (translate_underdetermined (tr_pair _ _ F1_sat i j hy hn)).mp (hpair i j hij).1
  · obtain ⟨hy, hn⟩ := F2_pairs i j hij
    exact (translate_underdetermined (tr_pair _ _ F2_sat i j hy hn)).mp (hpair i j hij).2

theorem pairwise_joint_run :
    Reference.run IF1 (.polar qTwo) none = .verdict (.determined .yes) ∧
      Reference.run IF2 (.polar qTwo) none = .verdict (.determined .no) ∧
      (∃ p, Reference.run IF1 (.polar (qco 0 1)) none = .verdict (.underdetermined p)) ∧
      (∃ p, Reference.run IF2 (.polar (qco 0 1)) none = .verdict (.underdetermined p)) := by
  obtain ⟨hpair, h1, h2⟩ := pairwise_joint_core
  obtain ⟨⟨p1, e1⟩, ⟨p2, e2⟩⟩ := hpair 0 1 (by decide)
  rw [Reference.run_eq_semanticAnswer _ _ (by decide) (by decide),
    Reference.run_eq_semanticAnswer _ _ (by decide) (by decide),
    Reference.run_eq_semanticAnswer _ _ (by decide) (by decide),
    Reference.run_eq_semanticAnswer _ _ (by decide) (by decide), h1, h2, e1, e2]
  exact ⟨rfl, rfl, ⟨p1, rfl⟩, ⟨p2, rfl⟩⟩

/-! ## Reference and testimony under the three report policies -/

/-- Description 0 may fail to refer or refer to bearer 0; source 0 reports attribute 0 of its
bearer true, under policy `p`. -/
def Itest (p : Policy) : Input :=
  ⟨1, [[none, some 0]], O0, [⟨0, 0, 0, true⟩], [(0, p)], [], []⟩

/-- "Does attribute 0 hold of d0's bearer?", presupposing that d0 refers. -/
def qT : Question := ⟨.denotes (.d 0), .attrIs 0 (.d 0) true⟩

def wN : World := ⟨fun _ => none, fun _ => true, fun _ _ => false⟩
def wV (v : Bool) : World := ⟨fun d => if d = 0 then some 0 else none, fun _ => true, fun _ _ => v⟩

theorem answer_qT (I : Input) (W : World) :
    answerOf I qT W = match W.ref 0 with
      | none => .inapplicable
      | some b => if W.val 0 b = true then .yes else .no := by
  unfold answerOf qT
  rw [fsem, fsem]
  simp only [Tm.eval]
  obtain h | ⟨b, h⟩ : W.ref 0 = none ∨ ∃ b, W.ref 0 = some b := by
    cases W.ref 0 <;> simp
  · simp [h]
  · cases hv : W.val 0 b <;> simp [h, hv]

theorem itest_dom {p : Policy} {W : World} (h : Admissible (Itest p) W) :
    W.ref 0 = none ∨ W.ref 0 = some 0 := by
  have := h.dom 0
  simpa [Input.candOf, Itest] using this

theorem itest_rep {p : Policy} {W : World} (h : Admissible (Itest p) W) :
    reportHolds W ⟨0, 0, 0, true⟩ p := by
  have := h.rep ⟨0, 0, 0, true⟩ (by simp [Itest])
  simpa [Input.policyOf, Itest] using this

theorem adm_itest (p : Policy) (W : World) (hd : W.ref 0 = none ∨ W.ref 0 = some 0)
    (hout : ∀ d, 1 ≤ d → W.ref d = none) (hex : ∀ b, W.ex b = true)
    (hr : reportHolds W ⟨0, 0, 0, true⟩ p) : Admissible (Itest p) W :=
  adm_of (fun d hd' => by
      simp only [Itest] at hd'
      have : d = 0 := by omega
      subst this
      rcases hd with h | h <;> simp [Itest, h])
    hout hex (fun c hc => by simp [Itest] at hc)
    (fun r hr' => by
      simp only [Itest, List.mem_singleton] at hr'; subst hr'
      simpa [Input.policyOf, Itest] using hr)

theorem wV_out (v : Bool) : ∀ d, 1 ≤ d → (wV v).ref d = none := by
  intro d hd; simp only [wV]; split_ifs <;> first | rfl | omega

theorem testimony_record :
    semanticAnswer (Itest .record) qT = .underdetermined ⟨true, true, true⟩ := by
  have ex : AnswerExact (Itest .record) qT [wN, wV true, wV false] :=
    { adm := by
        intro W hW
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
        rcases hW with rfl | rfl | rfl
        · exact adm_itest _ _ (Or.inl rfl) (fun _ _ => rfl) (fun _ => rfl) trivial
        · exact adm_itest _ _ (Or.inr rfl) (wV_out _) (fun _ => rfl) trivial
        · exact adm_itest _ _ (Or.inr rfl) (wV_out _) (fun _ => rfl) trivial
      cover := by
        intro W hW
        rcases itest_dom hW with h | h
        · exact ⟨wN, by simp, by rw [answer_qT, answer_qT, h]; rfl⟩
        · cases hv : W.val 0 0
          · exact ⟨wV false, by simp, by rw [answer_qT, answer_qT, h]; simp [wV, hv]⟩
          · exact ⟨wV true, by simp, by rw [answer_qT, answer_qT, h]; simp [wV, hv]⟩ }
  rw [semanticAnswer_of_exact ex]
  simp only [List.map_cons, List.map_nil, answer_qT, wN, wV]
  decide

theorem testimony_ifDenotes :
    semanticAnswer (Itest .ifDenotes) qT = .underdetermined ⟨true, false, true⟩ := by
  have ex : AnswerExact (Itest .ifDenotes) qT [wN, wV true] :=
    { adm := by
        intro W hW
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
        rcases hW with rfl | rfl
        · exact adm_itest _ _ (Or.inl rfl) (fun _ _ => rfl) (fun _ => rfl)
            (fun b hb => by simp [wN] at hb)
        · exact adm_itest _ _ (Or.inr rfl) (wV_out _) (fun _ => rfl) (fun b _ => rfl)
      cover := by
        intro W hW
        rcases itest_dom hW with h | h
        · exact ⟨wN, by simp, by rw [answer_qT, answer_qT, h]; rfl⟩
        · have hv : W.val 0 0 = true := itest_rep hW 0 h
          exact ⟨wV true, by simp, by rw [answer_qT, answer_qT, h]; simp [wV, hv]⟩ }
  rw [semanticAnswer_of_exact ex]
  simp only [List.map_cons, List.map_nil, answer_qT, wN, wV]
  decide

theorem testimony_strict : semanticAnswer (Itest .strict) qT = .determined .yes := by
  have ex : AnswerExact (Itest .strict) qT [wV true] :=
    { adm := by
        intro W hW
        simp only [List.mem_singleton] at hW; subst hW
        exact adm_itest _ _ (Or.inr rfl) (wV_out _) (fun _ => rfl) ⟨0, rfl, rfl⟩
      cover := by
        intro W hW
        obtain ⟨b, hb, hv⟩ := itest_rep hW
        exact ⟨wV true, by simp, by rw [answer_qT, answer_qT, hb]; simp [wV, hv]⟩ }
  rw [semanticAnswer_of_exact ex]
  simp only [List.map_cons, List.map_nil, answer_qT, wV]
  decide

/-- **Reference + testimony through `Cascade.Reference.run`.** `record`: the report is inert (all three
answers); `ifDenotes`: accurate *if* d0 refers (no `no`); `strict`: d0 refers and the report is
accurate (`yes`). -/
theorem testimony_run :
    Reference.run (Itest .record) (.polar qT) none = .verdict (.underdetermined ⟨true, true, true⟩) ∧
      Reference.run (Itest .ifDenotes) (.polar qT) none = .verdict (.underdetermined ⟨true, false, true⟩) ∧
      Reference.run (Itest .strict) (.polar qT) none = .verdict (.determined .yes) := by
  rw [Reference.run_eq_semanticAnswer _ _ (by decide) (by decide),
    Reference.run_eq_semanticAnswer _ _ (by decide) (by decide),
    Reference.run_eq_semanticAnswer _ _ (by decide) (by decide),
    testimony_record, testimony_ifDenotes, testimony_strict]
  exact ⟨rfl, rfl, rfl⟩

/-! ## Odd cycle versus chain -/

/-- Three descriptions over two bearers; adjacent ones may not co-refer; `closed` adds the
closing pair (an odd cycle). -/
def Icyc (closed : Bool) : Input :=
  ⟨3, [[some 0, some 1], [some 0, some 1], [some 0, some 1]], O0, [], [],
   [.not (co 0 1), .not (co 1 2)] ++ (if closed then [.not (co 0 2)] else []), []⟩

def qc0 : Question := ⟨.tt, .refIs (.d 0) 0⟩

theorem cycle_noAdmissible : semanticAnswer (Icyc true) qc0 = .noAdmissible := by
  rw [semanticAnswer_noAdmissible_iff]
  rintro ⟨W, hW⟩
  have d0 := hW.dom 0
  have d1 := hW.dom 1
  have d2 := hW.dom 2
  simp [Input.candOf, Icyc] at d0 d1 d2
  have c1 := hW.cons (.not (co 0 1)) (by simp [Icyc])
  have c2 := hW.cons (.not (co 1 2)) (by simp [Icyc])
  have c3 := hW.cons (.not (co 0 2)) (by simp [Icyc])
  simp only [co, fsem, Tm.eval, Fin.val_zero, Fin.val_one, Fin.val_two] at c1 c2 c3
  rcases d0 with h0 | h0 <;> rcases d1 with h1 | h1 <;> rcases d2 with h2 | h2 <;>
    simp_all

theorem chain_open : semanticAnswer (Icyc false) qc0 = .underdetermined ⟨true, true, false⟩ := by
  have hadm : ∀ x y z, x < 2 → y < 2 → z < 2 → x ≠ y → y ≠ z → Admissible (Icyc false) (w3 x y z) :=
    fun x y z hx hy hz hxy hyz => adm_of
      (fun d hd => by
        simp only [Icyc] at hd
        interval_cases d <;> simp [w3, Icyc] <;> omega)
      (fun d hd => by
        simp only [Icyc] at hd
        exact w3_out _ _ _ hd)
      (fun _ => rfl)
      (fun c hc => by
        simp only [Icyc, Bool.false_eq_true, ite_false, List.append_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> simp [co, fsem, Tm.eval, w3] <;> omega)
      (fun r hr => by simp [Icyc] at hr)
  have ex : AnswerExact (Icyc false) qc0 [w3 0 1 0, w3 1 0 1] :=
    { adm := by
        intro W hW
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
        rcases hW with rfl | rfl
        · exact hadm 0 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact hadm 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      cover := cover_tt ⟨w3 0 1 0, by simp, by rw [fsem]; simp [w3, Tm.eval]⟩
        ⟨w3 1 0 1, by simp, by rw [fsem]; simp [w3, Tm.eval]⟩ }
  rw [semanticAnswer_of_exact ex]
  simp only [List.map_cons, List.map_nil, qc0]
  rw [answerOf_tt_of _ _ (w3 0 1 0) true (by rw [fsem]; simp [w3, Tm.eval]),
    answerOf_tt_of _ _ (w3 1 0 1) false (by rw [fsem]; simp [w3, Tm.eval])]
  decide

/-- **Odd cycle through `Cascade.Reference.run`.**  The general core sees the closing constraint
(`noAdmissible`); the chain without it is open.  A procedure that sees only chain coupling would
answer the closed cycle as the open chain (`Cascade.Decomposition.odd_cycle_not_chain`). -/
theorem cycle_run :
    Reference.run (Icyc true) (.polar qc0) none = .verdict .noAdmissible ∧
      Reference.run (Icyc false) (.polar qc0) none = .verdict (.underdetermined ⟨true, true, false⟩) := by
  rw [Reference.run_eq_semanticAnswer _ _ (by decide) (by decide),
    Reference.run_eq_semanticAnswer _ _ (by decide) (by decide), cycle_noAdmissible, chain_open]
  exact ⟨rfl, rfl⟩

/-! ## Motor and breaker, revision, qualification -/

/-- **Cross-bearer consequence through `Cascade.Reference.run`.** The motor question is settled by a
report about a *different* bearer (the breaker) through a supplied law; without the report it is
open (`Inquiry.Examples.slice_drops_supply_path`). -/
theorem motor_breaker_run :
    Reference.run (Inquiry.Examples.Ipanel [Inquiry.Examples.breakerOff]) (.polar Inquiry.Examples.qE) none =
        .verdict (.determined .no) ∧
      Reference.run (Inquiry.Examples.Ipanel []) (.polar Inquiry.Examples.qE) none =
        .verdict (.underdetermined ⟨true, true, false⟩) := by
  rw [Reference.run_eq_semanticAnswer _ _ (by decide) (by decide),
    Reference.run_eq_semanticAnswer _ _ (by decide) (by decide),
    Inquiry.Examples.slice_drops_supply_path.1, Inquiry.Examples.slice_drops_supply_path.2]
  exact ⟨rfl, rfl⟩

/-- **Revision through `Cascade.Reference.run`** (`Inquiry.Examples.revision_reopens`). -/
theorem revision_run :
    Reference.run Inquiry.Examples.Irep (.polar Inquiry.Examples.qE) none = .verdict (.determined .no) ∧
      Reference.run (Inquiry.retractSource Inquiry.Examples.Irep 0) (.polar Inquiry.Examples.qE) none =
        .verdict (.underdetermined ⟨true, true, false⟩) := by
  rw [Reference.run_eq_semanticAnswer _ _ (by decide) (by decide),
    Reference.run_eq_semanticAnswer _ _ (by decide) (by decide),
    Inquiry.Examples.revision_reopens.1, Inquiry.Examples.revision_reopens.2]
  exact ⟨rfl, rfl⟩

/-- **Qualification as parameter versus filter through `Cascade.Reference.run`**
(`Cascade.filter_changes_answer`; the listed form is `Inquiry.Resolution.qualification_not_filter`). -/
theorem qualification_filter_run :
    Reference.run Cascade.I0 (.polar Cascade.qDen) none = .verdict (.underdetermined ⟨true, true, false⟩) ∧
      Reference.run Cascade.I0f (.polar Cascade.qDen) none = .verdict (.determined .yes) := by
  rw [Reference.run_eq_semanticAnswer _ _ (by decide) (by decide),
    Reference.run_eq_semanticAnswer _ _ (by decide) (by decide), semantic_I0, semantic_I0f]
  exact ⟨rfl, rfl⟩

/-! ## Definite disjunction without a fixed witness, over the organization `Hx` -/

/-- `μx` with bearers as natural numbers (Gas 0, Electric 1, Atm 2, Power 3, …). -/
def μxN : Fin 11 → List Nat := fun x => (μx x).map Fin.val

def OHx : Org := ⟨11, Hx, μxN⟩

theorem constituent_atomic {n : Nat} {D : Type} (H : FinHigraph n) (μ : Fin n → List D)
    {x : Fin n} (hx : H.sub x = []) (b : D) :
    ConstituentOf H μ x b ↔ b ∈ μ x := by
  constructor
  · rintro ⟨a, ha, -, hb⟩
    have ha' : Relation.ReflTransGen H.SubRel x a := ha
    rcases Relation.ReflTransGen.cases_head ha' with rfl | ⟨c, hc, -⟩
    · exact hb
    · exact absurd hc (by simp [FinHigraph.SubRel, hx])
  · intro hb; exact ⟨x, Relation.ReflTransGen.refl, hx, hb⟩

/-- Description 0 is the Gas bearer or the Electric bearer. -/
def Idisj : Input := ⟨1, [[some 0, some 1]], OHx, [], [], [], []⟩

def gasF : Fml := .constituent 3 (.d 0)
def elF : Fml := .constituent 4 (.d 0)
def qGE : Question := ⟨.tt, .or gasF elF⟩
def qGas : Question := ⟨.tt, gasF⟩
def qEl : Question := ⟨.tt, elF⟩

theorem fsem_gasF (W : World) (L : List Law) (env : List Nat) :
    fsem Idisj W L env gasF ↔ W.ref 0 = some 0 := by
  unfold gasF; rw [fsem]
  simp only [Tm.eval]
  have hμ : μxN 3 = [0] := by decide
  constructor
  · rintro ⟨b, hb, h, hc⟩
    have := (constituent_atomic Hx μxN (x := 3) (by decide) b).mp hc
    rw [hμ, List.mem_singleton] at this
    subst this; exact hb
  · intro hb
    exact ⟨0, hb, by decide, (constituent_atomic Hx μxN (x := 3) (by decide) 0).mpr
      (by rw [hμ]; simp)⟩

theorem fsem_elF (W : World) (L : List Law) (env : List Nat) :
    fsem Idisj W L env elF ↔ W.ref 0 = some 1 := by
  unfold elF; rw [fsem]
  simp only [Tm.eval]
  have hμ : μxN 4 = [1] := by decide
  constructor
  · rintro ⟨b, hb, h, hc⟩
    have := (constituent_atomic Hx μxN (x := 4) (by decide) b).mp hc
    rw [hμ, List.mem_singleton] at this
    subst this; exact hb
  · intro hb
    exact ⟨1, hb, by decide, (constituent_atomic Hx μxN (x := 4) (by decide) 1).mpr
      (by rw [hμ]; simp)⟩

/-- A bearer (domain element of `Hx`) as the referent of description 0. -/
def encE (e : Fin 8) : World :=
  ⟨fun d => if d = 0 then some e.val else none, fun _ => true, fun _ _ => false⟩

theorem idisj_dom {W : World} (h : Admissible Idisj W) : W.ref 0 = some 0 ∨ W.ref 0 = some 1 := by
  have := h.dom 0
  simpa [Input.candOf, Idisj] using this

theorem adm_encE (e : Fin 8) (he : e = 0 ∨ e = 1) : Admissible Idisj (encE e) :=
  adm_of (fun d hd => by
      simp only [Idisj] at hd
      have : d = 0 := by omega
      subst this
      rcases he with rfl | rfl <;> decide)
    (fun d hd => by
      simp only [Idisj] at hd
      simp only [encE]; split_ifs <;> first | rfl | omega)
    (fun _ => rfl) (fun c hc => by simp [Idisj] at hc) (fun r hr => by simp [Idisj] at hr)

theorem encE_mem {W : World} (h : W ∈ Listed.Fd.map encE) :
    W = encE 0 ∨ W = encE 1 := by
  simpa [Listed.Fd] using h

theorem exact_encE_adm : ∀ W ∈ Listed.Fd.map encE, Admissible Idisj W := by
  intro W hW
  rcases encE_mem hW with rfl | rfl
  · exact adm_encE 0 (Or.inl rfl)
  · exact adm_encE 1 (Or.inr rfl)

theorem tr_GE : Translates Idisj qGE Listed.Fd encE
    (fun e => Listed.underBlob 3 e || Listed.underBlob 4 e) where
  exact :=
    { adm := exact_encE_adm
      cover := cover_tt_const true
        (fun W hW => by
          simp only [iff_true]
          rw [fsem_or, fsem_gasF, fsem_elF]
          exact idisj_dom hW)
        ⟨encE 0, by simp [Listed.Fd], adm_encE 0 (Or.inl rfl)⟩ }
  ans := fun e he => answerOf_tt_of _ _ _ _ (by
    rw [fsem_or, fsem_gasF, fsem_elF]
    simp only [Listed.Fd, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp only [encE, ite_true] <;> decide)

theorem tr_Gas : Translates Idisj qGas Listed.Fd encE (Listed.underBlob 3) where
  exact :=
    { adm := exact_encE_adm
      cover := cover_tt ⟨encE 0, by simp [Listed.Fd], by rw [fsem_gasF]; rfl⟩
        ⟨encE 1, by simp [Listed.Fd], by rw [fsem_gasF]; simp [encE]⟩ }
  ans := fun e he => answerOf_tt_of _ _ _ _ (by
    rw [fsem_gasF]
    simp only [Listed.Fd, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp only [encE, ite_true] <;> decide)

theorem tr_El : Translates Idisj qEl Listed.Fd encE (Listed.underBlob 4) where
  exact :=
    { adm := exact_encE_adm
      cover := cover_tt ⟨encE 1, by simp [Listed.Fd], by rw [fsem_elF]; rfl⟩
        ⟨encE 0, by simp [Listed.Fd], by rw [fsem_elF]; simp [encE]⟩ }
  ans := fun e he => answerOf_tt_of _ _ _ _ (by
    rw [fsem_elF]
    simp only [Listed.Fd, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp only [encE, ite_true] <;> decide)

/-- **Definite disjunction without a fixed witness**, in the core: "Gas or Electric" is
determined `yes` while neither disjunct is.  Obtained from the listed model
`Listed.disjunction_certain_no_witness` through answer-exact encodings. -/
theorem disjunction_core :
    semanticAnswer Idisj qGE = .determined .yes ∧
      (∃ p, semanticAnswer Idisj qGas = .underdetermined p) ∧
      (∃ p, semanticAnswer Idisj qEl = .underdetermined p) := by
  obtain ⟨h1, h2, h3⟩ := Listed.disjunction_certain_no_witness
  exact ⟨(translate_determined tr_GE true).mp h1, (translate_underdetermined tr_Gas).mp h2,
    (translate_underdetermined tr_El).mp h3⟩

theorem disjunction_run :
    Reference.run Idisj (.polar qGE) none = .verdict (.determined .yes) ∧
      (∃ p, Reference.run Idisj (.polar qGas) none = .verdict (.underdetermined p)) ∧
      (∃ p, Reference.run Idisj (.polar qEl) none = .verdict (.underdetermined p)) := by
  obtain ⟨h1, ⟨p2, h2⟩, ⟨p3, h3⟩⟩ := disjunction_core
  rw [Reference.run_eq_semanticAnswer _ _ (by decide) (by decide),
    Reference.run_eq_semanticAnswer _ _ (by decide) (by decide),
    Reference.run_eq_semanticAnswer _ _ (by decide) (by decide), h1, h2, h3]
  exact ⟨rfl, ⟨p2, rfl⟩, ⟨p3, rfl⟩⟩

/-! ## Annihilation: present in the meaning, not askable in the formula language -/

/-- `Listed.μv` (Vent emptied) with natural-number bearers. -/
def μvN : Fin 11 → List Nat := fun x => (Listed.μv x).map Fin.val

def OHv : Org := ⟨11, Hx, μvN⟩

/-- **Annihilation in the meaning**: with the Vent emptied the Heater has no configuration. -/
theorem ann_meaning_empty : ∀ v, ¬ OrdMeans Hx μvN 1 v := by
  intro v
  rw [← mem_ordMeaning _ _ (by decide)]
  have : ordMeaning Hx μvN 1 = [] := by decide
  rw [this]; simp

/-- Configuration membership: "bearer `e` occurs in some configuration". -/
def hasAtomN (e : Nat) : Value Nat → Bool
  | .tup es => es.contains (.atom e)
  | .atom d => d == e

theorem config_full : ∃ v, OrdMeans Hx μxN 1 v ∧ hasAtomN 0 v = true := by
  have h : (ordMeaning Hx μxN 1).filter (hasAtomN 0) ≠ [] := by decide
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ h
  rw [List.mem_filter] at hv
  exact ⟨v, (mem_ordMeaning _ _ (by decide) 1 v).mp hv.1, hv.2⟩

theorem config_annihilated : ¬ ∃ v, OrdMeans Hx μvN 1 v ∧ hasAtomN 0 v = true :=
  fun ⟨v, hv, _⟩ => ann_meaning_empty v hv

/-- Description 0 refers to the Gas bearer 0, in organization `O`. -/
def Iann (O : Org) : Input := ⟨1, [[some 0]], O, [], [], [], []⟩

def qCon : Question := ⟨.tt, .constituent 1 (.d 0)⟩
def qMem : Question := ⟨.tt, .member 1 (.d 0)⟩

theorem iann_ref {O : Org} {W : World} (h : Admissible (Iann O) W) : W.ref 0 = some 0 := by
  have := h.dom 0
  simpa [Input.candOf, Iann] using this

theorem adm_iann (O : Org) : Admissible (Iann O) wR0 :=
  adm_of (fun d hd => by
      simp only [Iann] at hd
      have : d = 0 := by omega
      subst this; simp [Iann, wR0])
    (fun d hd => by
      simp only [Iann] at hd
      simp only [wR0]; split_ifs <;> first | rfl | omega)
    (fun _ => rfl) (fun c hc => by simp [Iann] at hc) (fun r hr => by simp [Iann] at hr)

theorem ann_con (μ : Fin 11 → List Nat) (h3 : 0 ∈ μ 3) :
    semanticAnswer (Iann ⟨11, Hx, μ⟩) qCon = .determined .yes := by
  rw [semanticAnswer_determined_iff]
  refine ⟨⟨wR0, adm_iann _⟩, fun W hW => answerOf_tt_of _ _ _ true ?_⟩
  simp only [iff_true]
  rw [fsem]
  dsimp only [Iann]
  refine ⟨0, iann_ref hW, by decide, ?_⟩
  exact ⟨3, Relation.ReflTransGen.single (show (3 : Fin 11) ∈ Hx.sub 1 by decide),
    by decide, h3⟩

theorem ann_mem (μ : Fin 11 → List Nat) :
    semanticAnswer (Iann ⟨11, Hx, μ⟩) qMem = .determined .no := by
  rw [semanticAnswer_determined_iff]
  refine ⟨⟨wR0, adm_iann _⟩, fun W hW => answerOf_tt_of _ _ _ false ?_⟩
  simp only [Bool.false_eq_true, iff_false]
  rw [fsem]
  rintro ⟨b, -, h, hm⟩
  exact not_means_atom_of_partitioned Hx μ (x := 1) (by decide) b hm

/-- **Annihilation through `Cascade.Reference.run`.**  On the full model and on the annihilated one, the
support question (`constituent`) answers `yes` and the atom-membership question (`member`) answers
`no` — identical verdicts — while configuration membership separates them (`config_full`,
`config_annihilated`).  The meaning *has* annihilation (`ann_meaning_empty`); the formula language
has no configuration atom with which to ask about it. -/
theorem annihilation_run :
    Reference.run (Iann OHx) (.polar qCon) none = .verdict (.determined .yes) ∧
      Reference.run (Iann OHv) (.polar qCon) none = .verdict (.determined .yes) ∧
      Reference.run (Iann OHx) (.polar qMem) none = .verdict (.determined .no) ∧
      Reference.run (Iann OHv) (.polar qMem) none = .verdict (.determined .no) := by
  rw [Reference.run_eq_semanticAnswer _ _ (by decide) (by decide),
    Reference.run_eq_semanticAnswer _ _ (by decide) (by decide),
    Reference.run_eq_semanticAnswer _ _ (by decide) (by decide),
    Reference.run_eq_semanticAnswer _ _ (by decide) (by decide),
    OHx, OHv, ann_con _ (by decide), ann_con _ (by decide), ann_mem, ann_mem]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Co-reference certain, bearer open -/

/-- Two descriptions, each referring to bearer 0 or bearer 1, constrained to co-refer. -/
def Isame : Input :=
  ⟨2, [[some 0, some 1], [some 0, some 1]], O0, [], [], [.coref (.d 0) (.d 1)], []⟩

/-- Both descriptions refer to bearer `b`. -/
def wBoth (b : Nat) : World := ⟨fun d => if d < 2 then some b else none, fun _ => true,
  fun _ _ => false⟩

theorem adm_wBoth (b : Nat) (hb : b < 2) : Admissible Isame (wBoth b) :=
  adm_of (fun d hd => by
      simp only [Isame] at hd
      interval_cases d <;> interval_cases b <;> simp [Isame, wBoth])
    (fun d hd => by simp only [Isame] at hd; simp [wBoth]; omega)
    (fun _ => rfl)
    (fun c hc => by
      simp only [Isame, List.mem_singleton] at hc; subst hc
      rw [fsem]; exact ⟨b, by simp [wBoth, Tm.eval], by simp [wBoth, Tm.eval]⟩)
    (fun r hr => by simp [Isame] at hr)

/-- **Certainty of co-reference without a selected bearer.**  That the two descriptions co-refer
is determined; which bearer they refer to is open. -/
theorem coref_certain_bearer_open :
    semanticAnswer Isame ⟨.tt, .coref (.d 0) (.d 1)⟩ = .determined .yes ∧
      ∃ p, semanticAnswer Isame ⟨.tt, .refIs (.d 0) 0⟩ = .underdetermined p := by
  constructor
  · rw [semanticAnswer_determined_iff]
    refine ⟨⟨wBoth 0, adm_wBoth 0 (by decide)⟩, fun W hW => answerOf_tt_of _ _ _ true ?_⟩
    simp only [iff_true]
    exact hW.cons _ (by simp [Isame])
  · have h0 : fsem Isame (wBoth 0) Isame.laws [] (.refIs (.d 0) 0) := by
      rw [fsem]; simp [wBoth, Tm.eval]
    have h1 : ¬ fsem Isame (wBoth 1) Isame.laws [] (.refIs (.d 0) 0) := by
      rw [fsem]; simp [wBoth, Tm.eval]
    have ex : AnswerExact Isame ⟨.tt, .refIs (.d 0) 0⟩ [wBoth 0, wBoth 1] :=
      { adm := by
          intro W hW
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
          rcases hW with rfl | rfl
          · exact adm_wBoth 0 (by decide)
          · exact adm_wBoth 1 (by decide)
        cover := cover_tt ⟨wBoth 0, by simp, h0⟩ ⟨wBoth 1, by simp, h1⟩ }
    refine ⟨⟨true, true, false⟩, ?_⟩
    rw [semanticAnswer_of_exact ex]
    simp only [List.map_cons, List.map_nil]
    rw [answerOf_tt_of _ _ (wBoth 0) true (by simp [h0]),
      answerOf_tt_of _ _ (wBoth 1) false (by simp [h1])]
    decide

/-! ## Supplied response laws as definitional laws -/

def cst : Bool → Fml
  | true => .tt
  | false => .ff

/-- The response law `L : Kind → Bool` as a one-parameter definitional law body: attribute 0 is
participation, attribute 1 is "kind A". -/
def respBody (L : Listed.Law) : Fml :=
  .and (.attrIs 0 (.v 0) true)
    (.or (.and (.attrIs 1 (.v 0) true) (cst (L .kindA)))
      (.and (.attrIs 1 (.v 0) false) (cst (L .kindB))))

/-- A situation (participation, kind) as an interpretation of one description. -/
def encLW (w : Listed.LW) : World :=
  ⟨fun d => if d = 0 then some 0 else none, fun _ => true,
   fun a b => if b = 0 then (if a = 0 then w.participates
     else if a = 1 then decide (w.kind = .kindA) else false) else false⟩

theorem fsem_cst (I : Input) (W : World) (L : List Law) (env : List Nat) (b : Bool) :
    fsem I W L env (cst b) ↔ b = true := by
  cases b <;> simp [cst, fsem]

/-- **Response laws are definitional laws.**  The response under any supplied law is the
definitional law `respBody L` applied to the description. -/
theorem response_translate (I : Input) (L : Listed.Law) (w : Listed.LW) :
    Listed.response L w = true ↔
      fsem I (encLW w) [⟨1, respBody L⟩] [] (.law 0 [.d 0]) := by
  rw [fsem]
  simp only [List.getElem?_cons_zero, List.take_zero, List.map_cons, List.map_nil, Tm.eval]
  simp only [respBody, fsem, fsem_cst, Tm.eval, List.getD_cons_zero, encLW, ite_true,
    Option.some.injEq, exists_eq_left', Listed.response]
  rcases w with ⟨p, kd⟩
  cases p <;> cases kd <;> cases L .kindA <;> cases L .kindB <;> simp


end Cascade.Examples.Inference

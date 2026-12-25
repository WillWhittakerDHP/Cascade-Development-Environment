import Cascade.Ask
import Form.JointDemo

/-!
# Which searching routes answer under every large enough allowance

An unbudgeted frontier search finishes; from its largest frontier and its operation count on, a budgeted one is the
same run.  So the relevance closure and the reference search return the semantic answer above allowances that depend on
the question.  For the covering claims of the settings that search (policies ordered by `SearchPolicy.le`):

* on every validated polar question of an answering or covering class, every validated `which` question and every
  validated question about listed organizations, the claimed route answers above some policy;
* on a validated request the prepared closure does so exactly when the preparation is ready, and on a validated
  stand-in question the union route does so exactly when the gates' meaning is supplied;
* the joint routes have no allowance, and each of their two classes has a validated question that no route answers
  (`ask_joint_answers_iff` says which are answered).

`preparedClosureWorkRoute` gives the prepared closure one counted-work allowance for its two searches together.
-/

set_option autoImplicit false

namespace Cascade.Frontier.Problem

theorem loopW_some_of_none (pb : Problem) (lastPos : GV → Nat) {b w : Nat} :
    ∀ (i : Nat) (pend : List (G × Nat)) (rest F : List GV) (S : List (List Nat)) (ops mx : Nat)
      {F' S' ops' mx'}, pb.loop lastPos none i pend rest F S ops mx = .done F' S' ops' mx' → mx' ≤ b → ops' ≤ w →
      ops ≤ ops' ∧ pb.loopW lastPos (some b) (some w) i pend rest F S ops mx = .done F' S' ops' mx'
  | _, _, [], F, S, ops, mx, F', S', ops', mx', h, _, _ => by
    simp only [loop, Result.done.injEq] at h
    simp [loopW, h]
  | i, pend, v :: rest, F, S, ops, mx, F', S', ops', mx', h, hb, hw => by
    simp only [loop] at h
    obtain ⟨h1, h2⟩ := loopW_some_of_none pb lastPos _ _ rest _ _ _ _ h hb hw
    have := loop_none_mx_le pb lastPos _ _ rest _ _ _ _ h
    simp only [loopW, Option.any_some, decide_eq_true_eq]
    rw [if_neg (by omega), if_neg (by omega)]
    exact ⟨by omega, h2⟩

end Cascade.Frontier.Problem

namespace Inquiry
open Cascade Cascade.Frontier

theorem solveBlockW_enough (dom : GV → List Nat) (cs : List G) (need pref : List GV) (keep out : GV → Bool) :
    ∃ F S ops mx, ∀ b w, mx ≤ b → ops ≤ w →
      solveBlockW dom cs need pref keep out (some b) (some w) = .done F S ops mx := by
  unfold solveBlockW
  simp only
  split <;>
  · obtain ⟨F, S, ops, mx, h⟩ := problem_run_none_done _ _ _
    exact ⟨F, S, ops, mx, fun b w hb hw => (Problem.loopW_some_of_none _ _ _ _ _ _ _ _ _ h hb hw).2⟩

theorem closureRunW_enough (I : Input) (q : Question) (hc : I.org.H.acyclicCheck = true) :
    ∃ B, ∀ b w, B ≤ b → B ≤ w → (closureRunW I q (some b) (some w)).1 = .verdict (semanticAnswer I q) := by
  suffices h : ∃ B, ∀ b w, B ≤ b → B ≤ w → ∃ v, (closureRunW I q (some b) (some w)).1 = .verdict v by
    obtain ⟨B, h⟩ := h
    refine ⟨B, fun b w hb hw => ?_⟩
    obtain ⟨v, hv⟩ := h b w hb hw
    rw [hv, closureRunW_sound I q _ _ hc hv]
  unfold closureRunW closureCoreW
  simp only [Option.map_some]
  obtain ⟨F, S, ops, mx, hA⟩ := solveBlockW_enough _ _ _ _ _ _
  obtain ⟨F', S', ops', mx', hR⟩ := solveBlockW_enough _ _ _ _ _ _
  refine ⟨mx + mx' + ops + ops', fun b w hb hw => ?_⟩
  rw [hA b w (by omega) (by omega)]
  simp only
  split
  · exact ⟨_, rfl⟩
  · rw [hR b (w - ops) (by omega) (by omega)]
    simp only
    split <;> exact ⟨_, rfl⟩

end Inquiry

namespace Cascade

theorem Reference.run_enough (I : Input) (q : Question) (hwf : I.checkWF = true) (hq : I.checkQ q = true) :
    ∃ B, ∀ b, B ≤ b → Reference.run I (.polar q) (some b) = .verdict (semanticAnswer I q) := by
  have key : ∃ B, ∀ b, B ≤ b → Reference.run I (.polar q) (some b) = Reference.run I (.polar q) none := by
    simp only [run, runStats, hwf, hq, ite_true, runPolar]
    split <;>
    · obtain ⟨B, h⟩ := Supplied.finishRun_budget_enough _ _ _ _
      exact ⟨B, fun b hb => congrArg Prod.fst (h b hb)⟩
  simpa only [Reference.run_eq_semanticAnswer I q hwf hq] using key

namespace Answer

/-- `p'` allows at least the states, the counted work and the alternatives that `p` allows. -/
def SearchPolicy.le (p p' : SearchPolicy) : Prop :=
  p.states ≤ p'.states ∧ p.work ≤ p'.work ∧ p.alternatives ≤ p'.alternatives

private theorem common {α : Type} {P : α → ℕ → Prop} : ∀ l : List α, (∀ x ∈ l, ∃ B, ∀ b, B ≤ b → P x b) →
    ∃ B, ∀ b, B ≤ b → ∀ x ∈ l, P x b
  | [], _ => ⟨0, by simp⟩
  | x :: l, h => by
    obtain ⟨B, h1⟩ := h x (by simp)
    obtain ⟨B', h2⟩ := common l fun y hy => h y (by simp [hy])
    exact ⟨max B B', fun b hb => List.forall_mem_cons.2 ⟨h1 b (by omega), h2 b (by omega)⟩⟩

private theorem closure_above {a : PolarAsk} (hv : validatePolar a = none) :
    ∃ p₀ : SearchPolicy, ∀ p, p₀.le p → Setting.polar.AnswersAt p .closure a := by
  have hc := checkWF_acyclic (validatePolar_none hv).1
  obtain ⟨B, h⟩ := Inquiry.closureRunW_enough a.I a.q hc
  refine ⟨⟨B, B, 0, true, true⟩, fun p hp => ⟨hv, closureRoute p.states p.work, closure_mem_polarRoutes p, rfl, hc,
    fun d hd => ?_⟩⟩
  have e := h p.states p.work hp.1 hp.2.1
  change closureExec _ _ a = _ at hd
  unfold closureExec at hd
  rw [show Inquiry.closureRunW a.I a.q (some p.states) (some p.work) = (_, _) from Prod.ext e rfl] at hd
  simp [ofWorkOutcome, ofOutcome] at hd

theorem polar_answers_above (a : PolarAsk) {r : PolarRoute}
    (h : (Setting.Account.polar.claim (Setting.Account.polar.classify a)).route? = some r) :
    ∃ p₀ : SearchPolicy, ∀ p, p₀.le p → Setting.polar.AnswersAt p r a := by
  obtain ⟨k, hk⟩ : ∃ k, Setting.polar.classifyValid polarKind a = k := ⟨_, rfl⟩
  have never : ∀ {r}, (∀ p, Setting.polar.CoversAt p r a) → ∀ rt : Route PolarRoute PolarAsk Verdict PolarCorrect,
      rt.id = r → (∀ p, rt ∈ polarRoutes p) → (rt.cls a = true → ∃ v, rt.exec a = .answer v) →
      ∃ p₀ : SearchPolicy, ∀ p, p₀.le p → Setting.polar.AnswersAt p r a := by
    refine fun hc rt hid hm hx => ⟨.default, fun p _ => ?_⟩
    obtain ⟨hv, rt', hm', hid', hcl, -⟩ := hc p
    obtain rfl := Setting.registry_id_inj (S := Setting.polar) (hm p) hm' (hid.trans hid'.symm)
    obtain ⟨v, e⟩ := hx hcl
    exact ⟨hv, rt, hm', hid, hcl, by simp [e]⟩
  have mentioned : Setting.polar.classifyValid polarKind a = some (true, .fragment) →
      ∃ p₀ : SearchPolicy, ∀ p, p₀.le p → Setting.polar.AnswersAt p .mentioned a := by
    intro hk
    obtain ⟨hv, hwf, hq, hf, hs⟩ := polar_classify_some hk
    have hqf := polarShape_fragment hs
    obtain ⟨B, h⟩ := Reference.run_enough _ a.q (mentionView_checkWF hwf a.q) (mentionView_checkQ hq hqf)
    refine ⟨⟨B, 0, 0, true, true⟩, fun p hp => ⟨hv, mentionedRoute p.states, mem_polarRoutes_free p (by simp), rfl,
      by simp [mentionedRoute, mentionedCls, hf, hqf], fun d hd => ?_⟩⟩
    simp only [mentionedRoute, mentionedExec, h p.states hp.1, ofOutcome] at hd
    split at hd <;> cases hd
  simp only [Setting.Account.polar] at h
  rw [hk] at h
  rcases k with _ | ⟨f, s⟩
  · cases h
  have hv := (polar_classify_some hk).1
  cases f <;> cases s <;> cases h <;> first
    | exact closure_above hv
    | exact never (covers_polar_single · hk) oneDescriptionRoute rfl
        (fun p => mem_polarRoutes_free p (by simp)) (oneDescription_answers a)
    | exact never (covers_polar_quant · hk) unaryQuantifierRoute rfl
        (fun p => mem_polarRoutes_free p (by simp)) (unaryQuantifier_answers a)
    | exact never (covers_polar_qualified · hk) qualifiedRoute rfl
        (fun p => mem_polarRoutes_free p (by simp)) (qualified_answers a)
    | exact mentioned hk

theorem which_answers_above (a : WhichAsk) (hv : validateWhich a = none) :
    ∃ p₀ : SearchPolicy, ∀ p, p₀.le p → Setting.which.AnswersAt p .status a := by
  have hw : a.I.checkWF = true ∧ Inquiry.whichOK a.I a.qual a.body = true := by
    unfold validateWhich at hv
    split at hv <;> [split at hv; skip] <;> simp_all
  obtain ⟨B, h⟩ := common (P := fun x b => ∃ v, closureStatus a.I a.qual a.body (some b) x = .verdict v)
    (List.range a.I.nDesc) fun x _ => by
      obtain ⟨B, h⟩ := Inquiry.closureRunW_enough (Inquiry.withWhich a.I a.qual a.body) (Inquiry.whichQ a.I x)
        (checkWF_acyclic (I := a.I) hw.1)
      exact ⟨B, fun b hb => ⟨_, Inquiry.closureRunW_verdict (h b b hb hb)⟩⟩
  refine ⟨⟨B, 0, 0, true, true⟩, fun p hp => ⟨hv, whichStatusRoute p.states, by simp [whichRoutes], rfl,
    by simpa [whichStatusRoute] using hw, fun d hd => ?_⟩⟩
  have hn : firstStop (statusList a.I a.qual a.body (some p.states)) = none := by
    refine List.find?_eq_none.2 fun e he => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨v, e⟩ := h p.states hp.1 x hx
    simp [e, Inquiry.isVerdict]
  simp [whichStatusRoute, whichExec, statusExec, hn] at hd

theorem orgs_answers_above (a : OrgsAsk) (hv : validateOrgs a = none) :
    ∃ p₀ : SearchPolicy, ∀ p, p₀.le p → Setting.orgs.AnswersAt p .listed a := by
  have hc : orgsCls a = true := by by_contra hne; simp [validateOrgs, hne] at hv
  have hp := hc
  simp only [orgsCls, Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  obtain ⟨B, h⟩ := common a.alternatives fun O hO => Reference.run_enough _ a.q (h3 O hO).1 (h3 O hO).2
  refine ⟨⟨B, 0, 0, true, true⟩, fun p hp => ⟨hv, listedOrganizationsRoute p.states, List.mem_singleton_self _, rfl, hc,
    fun d hd => ?_⟩⟩
  have e : Alternatives.runF a.I a.alternatives a.ports a.q (some p.states) =
      Alternatives.runF a.I a.alternatives a.ports a.q none := by
    unfold Alternatives.runF
    rw [List.map_congr_left fun O hO => (h p.states hp.1 O hO).trans
      (Reference.run_eq_semanticAnswer _ a.q (h3 O hO).1 (h3 O hO).2).symm]
  rw [Alternatives.runF_eq _ _ _ _ (List.all_eq_true.2 h1) (List.all_eq_true.2 h2) h3] at e
  simp [listedOrganizationsRoute, orgsExec, e, ofOutcome] at hd

theorem request_answers_above_iff (a : RequestAsk) (hv : validateRequest a = none) :
    (∃ p₀ : SearchPolicy, ∀ p, p₀.le p → Setting.request.AnswersAt p .preparedClosure a) ↔
      ∃ q, Prep.prepare a.S a.I a.r = .ready q := by
  constructor
  · rintro ⟨p₀, h⟩
    obtain ⟨-, rt, hm, hid, -, hd⟩ := h p₀ ⟨le_rfl, le_rfl, le_rfl⟩
    have hm' : preparedClosureRoute p₀.states ∈ Setting.request.registry p₀ := by simp [requestRoutes]
    obtain rfl := Setting.registry_id_inj hm hm' hid
    refine (Prep.prepare_blocked_or_ready a.S a.I a.r).resolve_right fun ⟨ns, hb, _⟩ => ?_
    exact hd (.missingMeaning s!"Prep.prepare blocked: {reprStr ns}")
      (by simp [preparedClosureRoute, preparedClosureExec, (preparedClosureRun_blocked ..).2 hb])
  · rintro ⟨q, hq⟩
    have hc := checkWF_acyclic (Prep.prepare_ready_checks hq).1
    obtain ⟨B, h⟩ := Inquiry.closureRunW_enough a.I q hc
    refine ⟨⟨B, 0, 0, true, true⟩, fun p hp => ⟨hv, preparedClosureRoute p.states, by simp [requestRoutes], rfl, rfl,
      fun d hd => ?_⟩⟩
    simp [preparedClosureRoute, preparedClosureExec, preparedClosureRun_eq, hq,
      Inquiry.closureRunW_verdict (h p.states p.states hp.1 hp.1), ofOutcome] at hd

private theorem worldPart_enough {n : ℕ} (w : Option Standin.Worlds) (hw : worldsWF w = true) (p : Standin n)
    (hg : w = none → p.ungated = true) (S T : List (Fin n)) (ℓ k : ℕ) :
    ∃ B, ∀ b, B ≤ b → ∃ r, Standin.worldPart w k p S T ℓ b = .ok r := by
  rcases w with _ | wd
  · exact ⟨0, fun b _ => by simp [Standin.worldPart, hg rfl]⟩
  have run := fun q => Inquiry.closureRunW_enough wd.I q (worldsWF_acyclic hw wd rfl)
  have run := fun q => (run q).imp fun B h b hb => Inquiry.closureRunW_verdict (h b b hb hb)
  by_cases hu : p.ungated = true
  · obtain ⟨B, h⟩ := run ⟨wd.cond k, .tt⟩
    exact ⟨B, fun b hb => by simp [Standin.worldPart, hu, h b hb]⟩
  · obtain ⟨B, h⟩ := run (Standin.worldQ n ℓ S T (wd.cond k) p.hiN)
    obtain ⟨B', h'⟩ := run (Standin.worldQ n ℓ S T (wd.cond k) p.known)
    exact ⟨max B B', fun b hb => by
      simp [Standin.worldPart, hu, h b (by omega), h' b (by omega)]⟩

private theorem unionWitnesses_enough {n : ℕ} (w : Option Standin.Worlds) (hw : worldsWF w = true) (S T : List (Fin n))
    (ℓ : ℕ) : ∀ (ps : List (Standin n)) (k : ℕ), (w = none → ∀ p ∈ ps, p.ungated = true) →
      ∃ B, ∀ b, B ≤ b → (∃ t, Standin.unionWitnesses w S T ℓ b k ps = .ok t) ∧
        ∃ t, Standin.unionWitnessesCandidates w S T ℓ b k ps = .ok t
  | [], _, _ => ⟨0, fun _ _ => ⟨⟨_, rfl⟩, _, rfl⟩⟩
  | p :: ps, k, hg => by
    obtain ⟨B, h⟩ := worldPart_enough w hw p (fun e => hg e p (by simp)) S T ℓ k
    obtain ⟨B', h'⟩ := unionWitnesses_enough w hw S T ℓ ps (k + 1) fun e q hq => hg e q (by simp [hq])
    refine ⟨max B B', fun b hb => ?_⟩
    obtain ⟨⟨y, no, ne⟩, e⟩ := h b (by omega)
    obtain ⟨⟨t, e1⟩, u, e2⟩ := h' b (by omega)
    simp only [Standin.unionWitnesses, Standin.unionWitnessesCandidates, e, e1, e2]
    split <;> simp

theorem standins_answers_above_iff {n : ℕ} (a : StandinAsk n) (hv : validateStandins a = none) :
    ((∃ p₀ : SearchPolicy, ∀ p, p₀.le p → (Setting.standins n).AnswersAt p .union a) ↔
      Standin.gatesSupplied a.ps a.worlds = true) ∧
    ((∃ p₀ : SearchPolicy, ∀ p, p₀.le p → (Setting.standinCandidates n).AnswersAt p .candidates a) ↔
      Standin.gatesSupplied a.ps a.worlds = true) := by
  have hw := validateStandins_none hv
  refine ⟨⟨fun ⟨p₀, h⟩ => ?_, fun hg => ?_⟩, fun ⟨p₀, h⟩ => ?_, fun hg => ?_⟩
  · obtain ⟨-, rt, hm, -, -, hd⟩ := h p₀ ⟨le_rfl, le_rfl, le_rfl⟩
    obtain rfl := List.mem_singleton.1 hm
    by_contra hne
    exact hd _ (by simp [standinUnionRoute, standinExec, Standin.askUnion, hne]; rfl)
  · obtain ⟨B, h⟩ := unionWitnesses_enough a.worlds hw a.S a.T a.ℓ a.ps 0 (by
      rintro e; simpa [e, Standin.gatesSupplied, Standin.allUngated] using hg)
    refine ⟨⟨B, 0, a.ps.length, true, true⟩, fun p hp => ⟨hv, _, List.mem_singleton_self _, rfl, hw, fun d hd => ?_⟩⟩
    obtain ⟨⟨t, e⟩, -⟩ := h p.states hp.1
    have : ¬ p.alternatives < a.ps.length := not_lt.2 hp.2.2
    simp [standinUnionRoute, standinExec, Standin.askUnion, hg, e, this] at hd
  · obtain ⟨-, rt, hm, -, -, hd⟩ := h p₀ ⟨le_rfl, le_rfl, le_rfl⟩
    obtain rfl := List.mem_singleton.1 hm
    by_contra hne
    exact hd _ (by simp [standinCandidatesRoute, standinCandidatesExec, Standin.askUnionCandidates, hne]; rfl)
  · obtain ⟨B, h⟩ := unionWitnesses_enough a.worlds hw a.S a.T a.ℓ a.ps 0 (by
      rintro e; simpa [e, Standin.gatesSupplied, Standin.allUngated] using hg)
    refine ⟨⟨B, 0, a.ps.length, true, true⟩, fun p hp => ⟨hv, _, List.mem_singleton_self _, rfl, hw, fun d hd => ?_⟩⟩
    obtain ⟨-, t, e⟩ := h p.states hp.1
    have : ¬ p.alternatives < a.ps.length := not_lt.2 hp.2.2
    simp [standinCandidatesRoute, standinCandidatesExec, Standin.askUnionCandidates, hg, e, this] at hd

theorem joint_not_answered (s : Bool) : ∃ a, validateJoint a = none ∧ jointSlotFree a = s ∧
    ∀ p r, ¬ Setting.joint.AnswersAt p r a := by
  have key : ∀ a : JointAsk, ∀ ns as, a.J.slotAdequacy a.q = .unresolvedMeaning ns as →
      ∀ p r, ¬ Setting.joint.AnswersAt p r a := by
    intro a ns as ha p r h
    obtain ⟨v, n, e⟩ := h.reply
    exact absurd (((jointRoutes_reply a).1 v).1 ⟨n, e⟩) (by simp [ha])
  cases s
  · exact ⟨⟨{ Form.JointDemo.JA 2 1 3 with constraints := [.slot "vents outdoors" [0]] }, Form.JointDemo.qOut⟩,
      by decide, by decide, key _ [("vents outdoors", [2])] [.yes] (by decide)⟩
  · exact ⟨⟨Form.JointDemo.JA 2 1 3, Form.JointDemo.qOut⟩, by decide, by decide,
      key _ [("vents outdoors", [2])] [.yes, .no] (by decide)⟩

/-- The prepared closure with state allowance `n` for each search and one counted-work allowance `w` for both searches
together.  Preparation, grounding, the elimination of couplings and ordering are not counted. -/
def preparedClosureWorkRoute (n w : ℕ) : Route RequestRoute RequestAsk Verdict RequestCorrect where
  id := .preparedClosure
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec a := match Combined.Public.prepareW a.S a.I a.r with
    | .ready q => ofWorkOutcome "closure search on the prepared question" n w
        (Inquiry.closureRunW a.I q (some n) (some w))
    | .blocked ns => .decline (.missingMeaning s!"Prep.prepare blocked: {reprStr ns}")
  agree := fun a v _ h σ hσ => by
    split at h
    · rename_i q hq
      rw [Combined.Public.prepareW_eq] at hq
      rw [Inquiry.closureRunW_sound a.I q _ _ (checkWF_acyclic (Prep.prepare_ready_checks hq).1)
          (ofWorkOutcome_answer h),
        Prep.prepare_fidelity hq σ hσ]
    · cases h

theorem preparedClosureWork_ops {n w : ℕ} {a : RequestAsk} {v : Verdict}
    (h : (preparedClosureWorkRoute n w).exec a = .answer v) :
    ∃ q, Prep.prepare a.S a.I a.r = .ready q ∧ (Inquiry.closureRunW a.I q (some n) (some w)).2 ≤ w := by
  simp only [preparedClosureWorkRoute, Combined.Public.prepareW_eq] at h
  split at h
  · exact ⟨_, ‹_›, Inquiry.closureRunW_done_ops (ofWorkOutcome_answer h)⟩
  · cases h

theorem preparedClosureWork_enough {a : RequestAsk} {q : Question} (hq : Prep.prepare a.S a.I a.r = .ready q) :
    ∃ B, ∀ n w, B ≤ n → B ≤ w → (preparedClosureWorkRoute n w).exec a = .answer (semanticAnswer a.I q) := by
  obtain ⟨B, h⟩ := Inquiry.closureRunW_enough a.I q (checkWF_acyclic (Prep.prepare_ready_checks hq).1)
  refine ⟨B, fun n w hn hw => ?_⟩
  simp only [preparedClosureWorkRoute, Combined.Public.prepareW_eq, hq]
  rw [show Inquiry.closureRunW a.I q (some n) (some w) = (_, _) from Prod.ext (h n w hn hw) rfl]
  rfl

end Answer
end Cascade

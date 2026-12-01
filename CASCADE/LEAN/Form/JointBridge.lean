import Form.Joint
import Cascade.Pipeline

/-!
# Form.JointBridge — recovering the core and open presentations on their overlaps with the joint
family

The joint family of `Form.Joint` has two overlaps with simpler settings: open presentations
(`Form.Pres`) and the core (`Cascade`).  On each, that setting's answers are recovered by theorem,
with the identity and attribution information carried — not only a route question.

* **Open presentations.**  Descriptions that each name one settled referent, with no
  reports: the joint verdict of a route question is the presentation's own exact verdict
  (`form_overlap`), and where `Form.Pres.ask` decides, it agrees (`ask_agrees_determined`,
  `ask_agrees_underdetermined`, `ask_agrees_noAdmissible`).
* **The core.**  A core input with no constraints (laws only define predicates outside the
  fragment), questions in the reference/attribute fragment (`denotes`, `refIs`, `coref`, `attrIs`,
  connectives), and a presentation that can realize every candidate's existence at once
  (`Realizable`): the joint verdict is `Cascade.semanticAnswer` (`core_bridge`), hence what
  `Cascade.Reference.run` computes on admitted inputs (`core_bridge_run`).  The candidate lists, co-reference and the three report
  policies carry over unchanged.  (`core_bridge` is stated on the joint verdict.  The joint
  *procedure* additionally requires an explicit policy for every report source, where the core
  defaults an unlisted source to `record`: such a core input is answered by `Cascade.Reference.run` and
  refused as malformed by `jointAsk` until the policy is supplied.)  The core example "reference +
  testimony under the three policies" (`Cascade.Examples.Inference.testimony_run`) is recovered
  verdict for verdict in `Form.JointDemo` (`Form.Joint.testimony_recovered`).

The bridge does not claim that the core's Harel organization, constraints or laws embed into the
joint family; they are outside the fragment.  A core input whose candidates the presentation
cannot all realize (`Realizable` fails) has the core's free existence and the joint family's
structural existence apart — that difference is a semantic one, not a translation error.

**Not recovered.**  Each overlap carries one side of the joint family: the presentation side has
single settled candidates and no reports, and on the core side the presentation is irrelevant to
the fragment's formulas.  No case in which uncertain reference and structure *interact* is
recovered by theorem from another procedure: the core's `reaches` under uncertain reference (over
a Harel organization) and the route stand-ins of `Cascade.Standin` / `Cascade.Standin.Handoff` are outside both
overlaps.  For such inquiries the joint family's correctness rests on its own declarative
semantics and the exactness theorem `JInput.jointAsk_eq`, not on agreement with another
procedure.
-/

namespace Form
namespace Joint

/-! ## Open presentations -/

/-- A presentation read through descriptions that each name one referent. -/
def ofPres (P : Pres) (xs : List Nat) : JInput :=
  { pres := P, nDesc := xs.length, cands := xs.map (fun x => [some x]) }

def xsOf (xs : List Nat) (d : Nat) : Nat := xs.getD d 0

def rho0 (xs : List Nat) (d : Nat) : Option Nat := if d < xs.length then some (xsOf xs d) else none

theorem candOf_ofPres_in {P : Pres} {xs : List Nat} {d : Nat} (hd : d < xs.length) :
    (ofPres P xs).candOf d = [some (xsOf xs d)] := by
  simp only [JInput.candOf, ofPres, hd, ite_true]
  rw [Pres.getD_in (by simpa using hd)]
  simp only [List.getElem_map, List.cons.injEq, Option.some.injEq, and_true]
  unfold xsOf; rw [Pres.getD_in hd]

theorem candOf_ofPres_out {P : Pres} {xs : List Nat} {d : Nat} (hd : ¬ d < xs.length) :
    (ofPres P xs).candOf d = [none] := by
  simp [JInput.candOf, ofPres, hd]

theorem ofPres_ref {P : Pres} {xs : List Nat} {ρ : Nat → Option Nat}
    (h : ∀ d, ρ d ∈ (ofPres P xs).candOf d) : ρ = rho0 xs := by
  funext d
  have := h d
  unfold rho0
  by_cases hd : d < xs.length
  · rw [candOf_ofPres_in hd, List.mem_singleton] at this; rw [ite_eq_left hd, this]
  · rw [candOf_ofPres_out hd, List.mem_singleton] at this; rw [ite_eq_right hd, this]

theorem filterMap_rho0 {xs : List Nat} {ds : List Nat} (hd : ∀ d ∈ ds, d < xs.length) :
    ds.filterMap (rho0 xs) = ds.map (xsOf xs) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.filterMap_cons, List.map_cons]
    rw [show rho0 xs d = some (xsOf xs d) by simp [rho0, hd d (List.mem_cons_self ..)]]
    rw [ih (fun d' h' => hd d' (List.mem_cons_of_mem _ h'))]

theorem ans_ofPres (P : Pres) (xs : List Nat) (ds es : List Nat) (hd : ∀ d ∈ ds, d < xs.length)
    (he : ∀ d ∈ es, d < xs.length) (ℓ : Nat) (G : Comp) (v : Val) :
    (ofPres P xs).jAns ⟨rho0 xs, G, v⟩ ⟨.tt, .route ds es ℓ⟩ =
      P.qAns G v .tt (.atom (.route (ds.map (xsOf xs)) (es.map (xsOf xs)) ℓ)) := by
  have h1 : (ofPres P xs).jholds ⟨rho0 xs, G, v⟩ .tt := trivial
  have h2 : Lf.holds P G v .tt := trivial
  have h3 : (ofPres P xs).jholds ⟨rho0 xs, G, v⟩ (.route ds es ℓ) ↔
      Lf.holds P G v (.atom (.route (ds.map (xsOf xs)) (es.map (xsOf xs)) ℓ)) := by
    show P.Ans G (ds.filterMap (rho0 xs)) (es.filterMap (rho0 xs)) ℓ ↔
      P.Ans G (ds.map (xsOf xs)) (es.map (xsOf xs)) ℓ
    rw [filterMap_rho0 hd, filterMap_rho0 he]
  unfold JInput.jAns Pres.qAns
  rw [ite_eq_left h1, ite_eq_left h2]
  by_cases hx : Lf.holds P G v (.atom (.route (ds.map (xsOf xs)) (es.map (xsOf xs)) ℓ))
  · rw [ite_eq_left (h3.2 hx), ite_eq_left hx]
  · rw [ite_eq_right (fun h => hx (h3.1 h)), ite_eq_right hx]

/-- **Open presentations are recovered**: the joint verdict equals the presentation's exact verdict. -/
theorem form_overlap (P : Pres) (xs : List Nat) (hx : ∀ x ∈ xs, x ∈ P.refs ∧ x ∉ P.unsettled)
    (ds es : List Nat) (hd : ∀ d ∈ ds, d < xs.length) (he : ∀ d ∈ es, d < xs.length) (ℓ : Nat) :
    (ofPres P xs).jVerdict ⟨.tt, .route ds es ℓ⟩ =
      P.qVerdict .tt (.atom (.route (ds.map (xsOf xs)) (es.map (xsOf xs)) ℓ)) := by
  classical
  have key : ∀ a, (ofPres P xs).JPossible ⟨.tt, .route ds es ℓ⟩ a ↔
      P.QPossible .tt (.atom (.route (ds.map (xsOf xs)) (es.map (xsOf xs)) ℓ)) a := by
    intro a
    constructor
    · rintro ⟨⟨ρ, G, v⟩, hA, ha⟩
      have hρ := ofPres_ref hA.dom
      subst hρ
      exact ⟨G, v, hA.comp, by rw [← ha, ans_ofPres P xs ds es hd he ℓ G v]⟩
    · rintro ⟨G, v, hG, ha⟩
      refine ⟨⟨rho0 xs, G, v⟩, ⟨fun d => ?_, fun d x hdx => ?_, hG, fun r hr => by simp [ofPres] at hr,
        fun c hc => by simp [ofPres] at hc, ⟨fun e he => by simp [ofPres] at he,
          fun e he => by simp [ofPres] at he, fun e he => by simp [ofPres] at he,
          fun e he => by simp [ofPres] at he⟩⟩, by rw [ans_ofPres P xs ds es hd he ℓ G v, ha]⟩
      · by_cases h : d < xs.length
        · rw [candOf_ofPres_in h]; simp [rho0, h]
        · rw [candOf_ofPres_out h]; simp [rho0, h]
      · change rho0 xs d = some x at hdx
        simp only [rho0] at hdx
        split at hdx
        · rename_i h
          simp only [Option.some.injEq] at hdx; subst hdx
          have hm : xsOf xs d ∈ xs := by unfold xsOf; rw [Pres.getD_in h]; exact List.getElem_mem h
          obtain ⟨hr, hu⟩ := hx _ hm
          exact hG.pres _ hr hu
        · cases hdx
  unfold JInput.jVerdict Pres.qVerdict
  congr 2 <;> rw [decide_eq_decide] <;> exact key _

/-! ## Agreement with `ask` where it decides -/

theorem ask_agrees_determined {P : Pres} {S T : List Nat} {ℓ : Nat} {b : Bool}
    (h : P.ask S T ℓ = .determined b) :
    P.qVerdict .tt (.atom (.route S T ℓ)) = .determined (if b then .yes else .no) := by
  obtain ⟨hne, hall⟩ := P.ask_determined h
  rw [P.qVerdict_determined_iff]
  refine ⟨hne, fun G v hG => ?_⟩
  simp only [Pres.qAns, Lf.holds, Pres.AHolds]
  have := hall G hG
  cases b <;> by_cases ha : P.Ans G S T ℓ <;> simp_all

theorem ask_agrees_underdetermined {P : Pres} {S T : List Nat} {ℓ : Nat}
    (h : P.ask S T ℓ = .underdetermined) :
    P.qVerdict .tt (.atom (.route S T ℓ)) = .underdetermined ⟨true, true, false⟩ := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := P.ask_underdetermined h
  have hy : P.QPossible .tt (.atom (.route S T ℓ)) .yes :=
    ⟨P.top, Pres.val0, h1, by simp [Pres.qAns, Lf.holds, Pres.AHolds, h2]⟩
  have hn : P.QPossible .tt (.atom (.route S T ℓ)) .no :=
    ⟨P.bot, Pres.val0, h3, by simp [Pres.qAns, Lf.holds, Pres.AHolds, h4]⟩
  have hi : ¬ P.QPossible .tt (.atom (.route S T ℓ)) .inapplicable := by
    rintro ⟨G, v, -, ha⟩
    unfold Pres.qAns at ha
    rw [ite_eq_left (show Lf.holds P G v .tt from trivial)] at ha
    split at ha <;> cases ha
  unfold Pres.qVerdict
  simp [hy, hn, hi, Cascade.Verdict.ofPoss]

theorem ask_agrees_noAdmissible {P : Pres} {S T : List Nat} {ℓ : Nat}
    (h : P.ask S T ℓ = .noAdmissible) :
    P.qVerdict .tt (.atom (.route S T ℓ)) = .noAdmissible :=
  (P.qVerdict_noAdmissible_iff _ _).2 (P.ask_noAdmissible h)

/-! ## The core -/

/-- Core formulas of the reference/attribute fragment (no variables, quantifiers, laws, Harel
atoms or modeled-existence atoms). -/
def ofCoreFml : Cascade.Fml → Option JF
  | .tt => some .tt
  | .ff => some .ff
  | .not p => (ofCoreFml p).map .not
  | .and p q => match ofCoreFml p, ofCoreFml q with
    | some a, some b => some (.and a b)
    | _, _ => none
  | .or p q => match ofCoreFml p, ofCoreFml q with
    | some a, some b => some (.or a b)
    | _, _ => none
  | .denotes (.d i) => some (.denotes i)
  | .refIs (.d i) b => some (.refIs i b)
  | .coref (.d i) (.d j) => some (.coref i j)
  | .attrIs a (.d i) v => some (.attrIs a i v)
  | _ => none

/-- The joint input carrying a core input's descriptions, candidates, reports and policies over a
presentation. -/
def ofCore (I : Cascade.Input) (P : Pres) : JInput :=
  { pres := P, nDesc := I.nDesc, cands := I.cands,
    reports := I.reports.map (fun r => ⟨r.source, .attr r.desc r.attr r.claim⟩), policy := I.policy }

/-- The presentation can realize every candidate's existence at once. -/
def Realizable (I : Cascade.Input) (P : Pres) : Prop :=
  P.presOK = true ∧ P.knownOK = true ∧ ∀ d b, some b ∈ I.candOf d → P.holdersBelow b ≠ []

theorem fsem_frag (I : Cascade.Input) (P : Pres) (W : Cascade.World) (G : Comp) (v : Val)
    (hv : v.attr = W.val) :
    ∀ (φ : Cascade.Fml) (ψ : JF), ofCoreFml φ = some ψ →
      (Cascade.fsem I W I.laws [] φ ↔ (ofCore I P).jholds ⟨W.ref, G, v⟩ ψ)
  | .tt, ψ, h => by simp only [ofCoreFml, Option.some.injEq] at h; subst h; simp [Cascade.fsem, JInput.jholds, JInput.jholdsS]
  | .ff, ψ, h => by simp only [ofCoreFml, Option.some.injEq] at h; subst h; simp [Cascade.fsem, JInput.jholds, JInput.jholdsS]
  | .not p, ψ, h => by
    simp only [ofCoreFml, Option.map_eq_some_iff] at h
    obtain ⟨p', hp, rfl⟩ := h
    rw [Cascade.fsem]
    have := fsem_frag I P W G v hv p p' hp
    simp only [JInput.jholds, JInput.jholdsS] at this ⊢
    rw [this]
  | .and p q, ψ, h => by
    simp only [ofCoreFml] at h
    split at h
    · rename_i a b ha hb
      simp only [Option.some.injEq] at h; subst h
      rw [Cascade.fsem]
      have e1 := fsem_frag I P W G v hv p a ha
      have e2 := fsem_frag I P W G v hv q b hb
      simp only [JInput.jholds, JInput.jholdsS] at e1 e2 ⊢
      rw [e1, e2]
    · cases h
  | .or p q, ψ, h => by
    simp only [ofCoreFml] at h
    split at h
    · rename_i a b ha hb
      simp only [Option.some.injEq] at h; subst h
      rw [Cascade.fsem]
      have e1 := fsem_frag I P W G v hv p a ha
      have e2 := fsem_frag I P W G v hv q b hb
      simp only [JInput.jholds, JInput.jholdsS] at e1 e2 ⊢
      rw [e1, e2]
    · cases h
  | .denotes (.d i), ψ, h => by
    simp only [ofCoreFml, Option.some.injEq] at h; subst h
    simp [Cascade.fsem, JInput.jholds, JInput.jholdsS, Cascade.Tm.eval]
  | .refIs (.d i) b, ψ, h => by
    simp only [ofCoreFml, Option.some.injEq] at h; subst h
    simp [Cascade.fsem, JInput.jholds, JInput.jholdsS, Cascade.Tm.eval]
  | .coref (.d i) (.d j), ψ, h => by
    simp only [ofCoreFml, Option.some.injEq] at h; subst h
    simp [Cascade.fsem, JInput.jholds, JInput.jholdsS, Cascade.Tm.eval]
  | .attrIs a (.d i) w, ψ, h => by
    simp only [ofCoreFml, Option.some.injEq] at h; subst h
    simp [Cascade.fsem, JInput.jholds, JInput.jholdsS, Cascade.Tm.eval, hv]
  | .denotes (.v _), ψ, h => by simp [ofCoreFml] at h
  | .refIs (.v _) _, ψ, h => by simp [ofCoreFml] at h
  | .coref (.v _) _, ψ, h => by simp [ofCoreFml] at h
  | .coref (.d _) (.v _), ψ, h => by simp [ofCoreFml] at h
  | .attrIs _ (.v _) _, ψ, h => by simp [ofCoreFml] at h
  | .exists_ _, ψ, h => by simp [ofCoreFml] at h
  | .constituent _ _, ψ, h => by simp [ofCoreFml] at h
  | .member _ _, ψ, h => by simp [ofCoreFml] at h
  | .inComponent _ _ _, ψ, h => by simp [ofCoreFml] at h
  | .reaches _ _ _, ψ, h => by simp [ofCoreFml] at h
  | .law _ _, ψ, h => by simp [ofCoreFml] at h
  | .allQ _ _, ψ, h => by simp [ofCoreFml] at h
  | .someQ _ _, ψ, h => by simp [ofCoreFml] at h

theorem report_frag (I : Cascade.Input) (P : Pres) (W : Cascade.World) (G : Comp) (v : Val)
    (hv : v.attr = W.val) (r : Cascade.Report) :
    Cascade.reportHolds W r (I.policyOf r.source) ↔
      (ofCore I P).reportOK ⟨W.ref, G, v⟩ ⟨r.source, .attr r.desc r.attr r.claim⟩ := by
  have ht : (ofCore I P).treatOf r.source = (match I.policyOf r.source with
      | .strict => .constrains
      | .ifDenotes => .qualifies
      | .record => .records) := by
    simp only [JInput.treatOf, ofCore, List.not_mem_nil, ite_false]; rfl
  unfold JInput.reportOK
  rw [ht]
  cases I.policyOf r.source with
  | record => simp [Cascade.reportHolds]
  | ifDenotes => simp [Cascade.reportHolds, JInput.claimBody, hv]
  | strict =>
    simp only [Cascade.reportHolds, JInput.claimDen, JInput.claimBody, JInput.Claim.descs,
      List.mem_singleton, forall_eq, ne_eq, hv]
    constructor
    · rintro ⟨b, hb, hval⟩; exact ⟨by simp [hb], fun b' hb' => by rw [hb] at hb'; cases hb'; exact hval⟩
    · rintro ⟨hd, hall⟩
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hd
      exact ⟨b, hb, hall b hb⟩

/-- **The core's reference/attribution fragment is recovered.** -/
theorem core_bridge (I : Cascade.Input) (P : Pres) (hP : Realizable I P) (hc : I.constraints = [])
    (q : Cascade.Question) (q' : JQ) (hpre : ofCoreFml q.presup = some q'.pre)
    (hbody : ofCoreFml q.body = some q'.body) :
    (ofCore I P).jVerdict q' = Cascade.semanticAnswer I q := by
  classical
  obtain ⟨h1, h2, hreal⟩ := hP
  have htop : P.Completes P.top := P.top_completes h1 h2
  have key : ∀ a, (ofCore I P).JPossible q' a ↔ Cascade.PossibleAns I q a := by
    intro a
    constructor
    · rintro ⟨⟨ρ, G, v⟩, hA, ha⟩
      let W : Cascade.World := ⟨ρ, fun _ => true, v.attr⟩
      refine ⟨W, ⟨hA.dom, fun _ _ _ _ => rfl, by simp [hc], fun r hr => ?_⟩, ?_⟩
      · have := hA.rep ⟨r.source, .attr r.desc r.attr r.claim⟩ (List.mem_map.2 ⟨r, hr, rfl⟩)
        exact (report_frag I P W G v rfl r).2 this
      · rw [← ha]
        unfold Cascade.answerOf JInput.jAns
        have e1 : Cascade.fsem I W I.laws [] q.presup ↔ (ofCore I P).jholds ⟨ρ, G, v⟩ q'.pre :=
          fsem_frag I P W G v rfl _ _ hpre
        have e2 : Cascade.fsem I W I.laws [] q.body ↔ (ofCore I P).jholds ⟨ρ, G, v⟩ q'.body :=
          fsem_frag I P W G v rfl _ _ hbody
        simp only [e1, e2]
    · rintro ⟨W, hW, ha⟩
      let v : Val := ⟨W.val, fun _ _ => false, fun _ => false, fun _ _ _ => false⟩
      refine ⟨⟨W.ref, P.top, v⟩, ⟨hW.dom, fun d x hdx => ?_, htop, fun r' hr' => ?_,
        fun c hcm => by simp [ofCore] at hcm, ⟨fun e he => by simp [ofCore] at he,
          fun e he => by simp [ofCore] at he, fun e he => by simp [ofCore] at he,
          fun e he => by simp [ofCore] at he⟩⟩, ?_⟩
      · have hd := hW.dom d
        have hdx' : W.ref d = some x := hdx
        rw [hdx'] at hd
        obtain ⟨h, hh⟩ := List.exists_mem_of_ne_nil _ (hreal d x hd)
        obtain ⟨hH, hxh⟩ := (P.mem_holdersBelow).1 hh
        exact ⟨h, List.mem_append_left _ ((P.mem_holders).2 hH), (P.den_top).2 ⟨(P.mem_holders).2 hH, hxh⟩⟩
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
        exact (report_frag I P W P.top v rfl r).1 (hW.rep r hr)
      · rw [← ha]
        unfold Cascade.answerOf JInput.jAns
        have e1 : Cascade.fsem I W I.laws [] q.presup ↔ (ofCore I P).jholds ⟨W.ref, P.top, v⟩ q'.pre :=
          fsem_frag I P W P.top v rfl _ _ hpre
        have e2 : Cascade.fsem I W I.laws [] q.body ↔ (ofCore I P).jholds ⟨W.ref, P.top, v⟩ q'.body :=
          fsem_frag I P W P.top v rfl _ _ hbody
        simp only [e1, e2]
  unfold JInput.jVerdict Cascade.semanticAnswer Cascade.possSem
  congr 2 <;> rw [decide_eq_decide] <;> exact key _

/-- **Through `Cascade.Reference.run`**: on admitted core inputs the core evaluator returns the joint verdict. -/
theorem core_bridge_run (I : Cascade.Input) (P : Pres) (hP : Realizable I P) (hc : I.constraints = [])
    (q : Cascade.Question) (q' : JQ) (hpre : ofCoreFml q.presup = some q'.pre)
    (hbody : ofCoreFml q.body = some q'.body) (hwf : I.checkWF = true) (hq : I.checkQ q = true) :
    Cascade.Reference.run I (.polar q) none = .verdict ((ofCore I P).jVerdict q') := by
  rw [Cascade.Reference.run_eq_semanticAnswer I q hwf hq, core_bridge I P hP hc q q' hpre hbody]

end Joint
end Form

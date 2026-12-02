import Form.JointLimits
import Form.JointPotential
import Form.JointDemo

/-!
# Form.JointSlotsDemo — domain slots in joint constraints, worked

Every verdict below is Book I's standard (`Form.JointPotential`); §7 also records what the listed
stratum of `Form.JointSlots` does.

* §1 Book I's "vents outdoors" input (`Form.JointDemo.JA`) with the slot placed in a joint
  constraint: the supplied formula computes a verdict (`Form.Joint.JInput.jointAsk`), and the slot-free
  route declines the input; under the contract `[1, 3]` the completion-relative analysis refuses it
  as unresolved, naming the contested answer *no* — one faithful reading empties the family and
  another does not (`jc_empty_vs_nonempty`); under the contract `[2, 3]` it is adequate.
* §2 An open member realizes only answers that are forced elsewhere: adequate and underdetermined,
  though not pointwise (`jb_not_pointwise`).  The neighbouring question is unresolved.
* §3 The supplied meaning lies within its contract on every member it admits and outside it on the
  stratum; its verdict is *determined yes*, while every reading faithful on the stratum gives
  *yes or no* (`self_filtering_rejected`).  The analysis reports `unfaithful`.
* §4 An exact contract leaves one faithful reading: a rule whose extension differs between members;
  no family-fixed reading exists, and the analysis certifies the input (`var_rule_not_fixed`).
* §5 The constraint ties the slot to which candidate a description refers to, which no rule can
  read: every faithful rule gives the same field, the completion-relative analysis refuses — a
  conservative refusal, not a semantic impossibility for rules (`rv_conservative`).
* §6 A question-slot input that the pointwise test refuses and the exact criterion certifies.
* §7 The same conditions, packaged as one conjunction or listed separately: the two lists hold
  together under every reading, so they have the same reading space and the same adequate answer,
  *determined yes* (`packaging_same_space`, `packaging_routes`).  The listed stratum keeps the
  packaged conjunct out whole and finds the supplied meaning unfaithful there
  (`packaging_listed`).
-/

namespace Form.JointSlotsDemo
open Cascade Form Form.Joint Form.Joint.JInput Cascade.Answer.Readings

/-! ## §1 — "Vents outdoors" as a joint constraint -/

def JC (m lo hi : Nat) : JInput :=
  { Form.JointDemo.JA m lo hi with constraints := [.slot "vents outdoors" [0]] }
def qFlue : JQ := ⟨.tt, .route [0] [0] 0⟩

theorem jc_routes :
    (JC 2 1 3).progress qFlue = .constraintSlots ["vents outdoors"] ∧
    (JC 2 1 3).jointAsk qFlue = .verdict (.determined .no) ∧
    (JC 1 1 3).jointAsk qFlue = .verdict .noAdmissible ∧
    (JC 2 1 3).slotAdequacy qFlue = .unresolvedMeaning [("vents outdoors", [2])] [.no] ∧
    (JC 2 2 3).slotAdequacy qFlue = .adequate (.determined .no) ∧
    (JC 1 2 2).slotAdequacy qFlue = .unfaithful [("vents outdoors", [2])] := by decide

/-- **The supplied formula's verdict is not certified**: completion-relative invariance fails. -/
theorem jc_not_invariant : ¬ (JC 2 1 3).CRInvariant qFlue :=
  ((JC 2 1 3).slotAdequacy_unresolved jc_routes.2.2.2.1).2.1

/-- **An empty family under one faithful reading, a nonempty family under another.** -/
theorem jc_empty_vs_nonempty : ∃ M M', ((JC 2 1 3).crSpace qFlue).Relative M ∧
    ((JC 2 1 3).crSpace qFlue).Relative M' ∧ (((JC 2 1 3).crSpace qFlue).family M).Nonempty ∧
    ((JC 2 1 3).crSpace qFlue).family M' = ∅ := by
  obtain ⟨-, -, -, h, -⟩ := (JC 2 1 3).slotAdequacy_unresolved jc_routes.2.2.2.1
  obtain ⟨M, M', hM, hM', h1, h2⟩ := h .no (by simp)
  have hs : (JC 2 1 3).pres.struct = true := by decide
  have hy : ¬ ((JC 2 1 3).crSpace qFlue).Possible .yes := by
    rw [← (JC 2 1 3).possibleB_iff hs]; decide
  have hi : ¬ ((JC 2 1 3).crSpace qFlue).Possible .inapplicable := by
    rw [← (JC 2 1 3).possibleB_iff hs]; decide
  refine ⟨M, M', hM, hM', ?_, ?_⟩
  · obtain ⟨x, hb, hc, -⟩ := (Space.field_mem_iff _).mp h1
    exact ⟨x, hb, hc⟩
  · ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hm : ((JC 2 1 3).crSpace qFlue).ans x (M' x) ∈ ((JC 2 1 3).crSpace qFlue).field M' :=
      (Space.field_mem_iff _).mpr ⟨x, hx.1, hx.2, rfl⟩
    have hp := Space.possible_of_mem hM' hm
    cases e : ((JC 2 1 3).crSpace qFlue).ans x (M' x)
    · rw [e] at hp; exact hy hp
    · rw [e] at hm; exact h2 hm
    · rw [e] at hp; exact hi hp

/-! ## §2 — Adequate without being pointwise -/


/-- Is the collar labelled?  Does the collar reach the flue in one connection? -/
def qLabel : JQ := ⟨.tt, .attrIs 0 0 true⟩
def qDirect : JQ := ⟨.tt, .route [0] [1] 1⟩

theorem jb_routes :
    JB.progress qLabel = .constraintSlots ["vents"] ∧
    JB.slotAdequacy qLabel = .adequate (.underdetermined ⟨true, true, false⟩) ∧
    JB.slotAdequacy qDirect = .unresolvedMeaning [("vents", [2])] [.no] ∧
    JB.jointAsk qDirect = .verdict (.underdetermined ⟨true, true, false⟩) := by decide

/-- **Adequate although not pointwise**: at a member where the pipe reaches the flue but the collar
does not reach it directly, both readings are within the contract, and only one satisfies the
constraint. -/
theorem jb_not_pointwise : ¬ (JB.crSpace qLabel).Pointwise := by
  intro hp
  have hs : PB.struct = true := by decide
  have hsat : PB.sat (Lf.conj [.atom (.route [2] [4] 2), .not (.atom (.route [2] [4] 1)),
      .atom (.ex 2), .atom (.ex 4)]) = true := by decide
  obtain ⟨G, v, hG, hh⟩ := (PB.sat_iff hs _).mp hsat
  simp only [Lf.holds_conj, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
    forall_eq, Lf.holds, Pres.AHolds] at hh
  obtain ⟨h2, h1, he2, he4⟩ := hh
  let ρ := rhoOf [some 2, some 4]
  have hb : JB.Base ⟨ρ, G, v⟩ := by
    refine ⟨JB.rhoOf_dom (by decide), fun d x hx => ?_, hG, by simp [JB], fun c hc => ?_,
      ⟨by simp [JB], by simp [JB], by simp [JB], by simp [JB]⟩⟩
    · rcases d with _ | _ | d
      · simp [ρ, rhoOf] at hx; subst hx; exact he2
      · simp [ρ, rhoOf] at hx; subst hx; exact he4
      · simp [ρ, rhoOf] at hx
    · simp [freeCons, JB, JF.slots] at hc
  have hri : JB.readInsts ρ qLabel = [("vents", [2])] := by decide
  have hk : JB.contractLf "vents" [2] =
      some (.atom (.route [2] [4] 1), .atom (.route [2] [4] 2)) := by decide
  have hw : ∀ b : Bool, JB.WithinAll ⟨ρ, G, v⟩ qLabel (fun _ _ => b = true) := by
    intro b p hp lo hi hc
    rw [hri, List.mem_singleton] at hp
    subst hp
    rw [hk] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨fun h => absurd h h1, fun _ => h2⟩
  have h0 : ρ 0 = some 2 := rfl
  have hpot : JB.Potential ⟨ρ, G, v⟩ :=
    (JB.potential_iff _).mpr ⟨hb, fun _ _ => True, fun c hc => by
      simp only [JB, List.mem_singleton] at hc; subst hc; simp [jholdsS, h0]⟩
  have hw' : ∀ b : Bool, JB.WithinEss ⟨ρ, G, v⟩ qLabel (fun _ _ => b = true) :=
    fun b p he lo hi hc => hw b p (JB.essential_mem he) lo hi hc
  have := (hp ⟨ρ, G, v⟩ hpot (fun _ _ => true = true) (fun _ _ => false = true) (hw' true) (hw' false)).1
  simp [crSpace, ConsUnder, JB, jholdsS, h0] at this

/-! ## §3 — Faithfulness judged on the admitted family would certify a false meaning

The input `Jself`, its meaning and the theorem `self_filtering_rejected` are stated in `Form.JointLimits`, which
needs no organization material; they keep this namespace. -/

/-! ## §4 — One rule, a varying extension -/

/-- The exact contract and the meaning read one attribute of the argument. -/
def Jvar : JInput :=
  { pres := Pone, nDesc := 1, cands := [[some 0]], meanings := [⟨"V", mAttr⟩],
    contracts := [⟨"V", mAttr, mAttr⟩], constraints := [.slot "V" [0]] }

theorem var_routes : Jvar.slotAdequacy qAttr = .adequate (.determined .yes) := by decide

/-- **A fixed formula with a variable extension**: the supplied rule holds at one member of the
stratum and fails at another; no family-fixed reading lies within the contract; the analysis
certifies the input anyway. -/
theorem var_rule_not_fixed :
    (∃ s s', Jvar.Potential s ∧ Jvar.Potential s' ∧ Jvar.slotSem s "V" [0] ∧ ¬ Jvar.slotSem s' "V" [0]) ∧
    ∀ σ, ¬ (Jvar.crSpace qAttr).Fixed σ := by
  have hs : Pone.struct = true := by decide
  obtain ⟨G, v0, hG, hh⟩ := (Pone.sat_iff hs (.atom (.ex 0))).mp (by decide)
  simp only [Lf.holds, Pres.AHolds] at hh
  let v1 : Val := { v0 with attr := fun _ _ => true }
  let v2 : Val := { v0 with attr := fun _ _ => false }
  let ρ := rhoOf [some 0]
  have hb : ∀ v : Val, Jvar.Base ⟨ρ, G, v⟩ := by
    intro v
    refine ⟨Jvar.rhoOf_dom (by decide), fun d x hx => ?_, hG, by simp [Jvar], fun c hc => ?_,
      ⟨by simp [Jvar], by simp [Jvar], by simp [Jvar], by simp [Jvar]⟩⟩
    · rcases d with _ | d
      · simp [ρ, rhoOf] at hx; subst hx; exact hh
      · simp [ρ, rhoOf] at hx
    · simp [freeCons, Jvar, JF.slots] at hc
  have hsem : ∀ v : Val, Jvar.slotSem ⟨ρ, G, v⟩ "V" [0] ↔ v.attr 0 0 = true := by
    intro v
    simp [slotSem, slotLf, meaningOf, Jvar, mAttr, SF.inst, SAtom.inst, argF, Lf.holds, Pres.AHolds]
  have h0 : ρ 0 = some 0 := rfl
  have hpot : ∀ v : Val, Jvar.Potential ⟨ρ, G, v⟩ := fun v =>
    (Jvar.potential_iff _).mpr ⟨hb v, fun _ _ => True, fun c hc => by
      simp only [Jvar, List.mem_singleton] at hc; subst hc; simp [jholdsS, h0]⟩
  have hess : ∀ v : Val, Jvar.Essential ⟨ρ, G, v⟩ qAttr ("V", [0]) := fun v =>
    ⟨fun _ _ => False, fun n args => (n, args) = ("V", [0]), fun n args hx => by simp [hx],
      fun h => by have := h.1; simp [ConsUnder, Jvar, jholdsS, h0] at this⟩
  refine ⟨⟨⟨ρ, G, v1⟩, ⟨ρ, G, v2⟩, hpot v1, hpot v2, (hsem v1).mpr rfl, fun h => by
    simpa [v2] using (hsem v2).mp h⟩, fun σ hσ => ?_⟩
  have hk : Jvar.contractLf "V" [0] = some (.atom (.attr 0 0), .atom (.attr 0 0)) := by decide
  have w1 := hσ ⟨ρ, G, v1⟩ (hpot v1) ("V", [0]) (hess v1) _ _ hk
  have w2 := hσ ⟨ρ, G, v2⟩ (hpot v2) ("V", [0]) (hess v2) _ _ hk
  have a1 : σ "V" [0] := w1.1 (by simp [Lf.holds, Pres.AHolds, v1])
  have a2 := w2.2 a1
  simp [Lf.holds, Pres.AHolds, v2] at a2

/-! ## §5 — Every rule agrees; completion-relative readings do not -/

def Prv : Pres := { Pone with refs := [0, 1, 2] }

/-- The slot of description `0` holds exactly when description `1` refers to `1` (rather than `2`). -/
def cRV : JF := .or (.and (.slot "S" [0]) (.refIs 1 1)) (.and (.not (.slot "S" [0])) (.not (.refIs 1 1)))
def Jrv : JInput :=
  { pres := Prv, nDesc := 2, cands := [[some 0], [some 1, some 2]], meanings := [⟨"S", .tt⟩],
    contracts := [⟨"S", .ff, .tt⟩], constraints := [cRV] }
def qTT : JQ := ⟨.tt, .tt⟩

theorem rv_routes : Jrv.slotAdequacy qTT = .unresolvedMeaning [("S", [0])] [.yes] := by decide

/-- The field of every rule, on the listed stratum. -/
theorem rv_rules_agree_listed (Φ : String → Option (SF Arg)) :
    (Jrv.listedSpace qTT).field (Jrv.ruleReading Φ) = {.yes} := by
  have hs : Prv.struct = true := by decide
  obtain ⟨G, v, hG, hh⟩ := (Prv.sat_iff hs (Lf.conj [.atom (.ex 0), .atom (.ex 1), .atom (.ex 2)])).mp
    (by decide)
  simp only [Lf.holds_conj, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    Lf.holds, Pres.AHolds] at hh
  obtain ⟨h0, h1, h2⟩ := hh
  have hb : ∀ l ∈ Jrv.refChoices, Jrv.Base ⟨rhoOf l, G, v⟩ := by
    intro l hl
    refine ⟨Jrv.rhoOf_dom hl, fun d x hx => ?_, hG, by simp [Jrv], fun c hc => ?_,
      ⟨by simp [Jrv], by simp [Jrv], by simp [Jrv], by simp [Jrv]⟩⟩
    · have hx' := Jrv.rhoOf_dom hl d
      have hx2 : rhoOf l d = some x := hx
      rw [hx2] at hx'
      rcases d with _ | _ | d
      · simp [candOf, Jrv] at hx'; subst hx'; exact h0
      · simp [candOf, Jrv] at hx'; rcases hx' with rfl | rfl
        · exact h1
        · exact h2
      · simp [candOf, Jrv] at hx'
    · simp [freeCons, Jrv, cRV, JF.slots] at hc
  have hsc : Jrv.slotCons = [cRV] := by decide
  ext a
  simp only [Set.mem_singleton_iff, Space.field_mem_iff]
  constructor
  · rintro ⟨x, -, -, rfl⟩
    simp [listedSpace, jAnsS, qTT, jholdsS]
  · rintro rfl
    let x1 : JSit := ⟨rhoOf [some 0, some 1], G, v⟩
    let x2 : JSit := ⟨rhoOf [some 0, some 2], G, v⟩
    have hans : ∀ x, (Jrv.listedSpace qTT).ans x (Jrv.ruleReading Φ x) = .yes := by
      intro x; simp [listedSpace, jAnsS, qTT, jholdsS]
    by_cases t : Jrv.ruleReading Φ x1 "S" [0]
    · refine ⟨x1, hb _ (by decide), ?_, hans x1⟩
      simp only [listedSpace, hsc, List.mem_singleton, forall_eq, cRV, jholdsS]
      exact .inl ⟨by simpa [x1, rhoOf] using t, by simp [x1, rhoOf]⟩
    · refine ⟨x2, hb _ (by decide), ?_, hans x2⟩
      simp only [listedSpace, hsc, List.mem_singleton, forall_eq, cRV, jholdsS]
      exact .inr ⟨by simpa [x2, x1, rhoOf, ruleReading] using t, by simp [x2, rhoOf]⟩

/-- **Every faithful assignment of rules gives the field `{yes}`**: a rule reads the completion and
the valuation, not the reference, so it reads the slot the same way whichever candidate description
`1` refers to, and exactly one of the two reference choices satisfies the constraint.  (The field of
a reading is the same on either stratum, `Form.Joint.JInput.field_listed`.) -/
theorem rv_rules_agree (Φ : String → Option (SF Arg)) :
    (Jrv.crSpace qTT).field (Jrv.ruleReading Φ) = {.yes} :=
  (Jrv.field_listed qTT _).symm.trans (rv_rules_agree_listed Φ)

/-- **A conservative refusal**: the analysis refuses, completion-relative invariance fails, and
every faithful assignment of rules gives the same field. -/
theorem rv_conservative :
    Jrv.slotAdequacy qTT = .unresolvedMeaning [("S", [0])] [.yes] ∧ ¬ Jrv.CRInvariant qTT ∧
    ∀ Φ Φ', (Jrv.crSpace qTT).Relative (Jrv.ruleReading Φ) →
      (Jrv.crSpace qTT).Relative (Jrv.ruleReading Φ') →
      (Jrv.crSpace qTT).field (Jrv.ruleReading Φ) = (Jrv.crSpace qTT).field (Jrv.ruleReading Φ') :=
  ⟨rv_routes, (Jrv.slotAdequacy_unresolved rv_routes).2.1,
    fun Φ Φ' _ _ => (rv_rules_agree Φ).trans (rv_rules_agree Φ').symm⟩

/-! ## §6 — A question slot: the pointwise test refuses, the exact criterion certifies

`Form.Joint.JInput.progress` answers questions whose constraints are slot-free by the pointwise
test of `Form.Joint.JInput.adequacy`; the exact completion-relative criterion certifies some
questions that test refuses.  `Cascade.ask` keeps the pointwise route for this class. -/


/-! ## §7 — Packaging the constraints

The slot-free condition "the attribute holds", packaged with the slot atom in one constraint or
listed separately.  The two lists hold together under every reading, so they have one reading
space: the stratum is the members where the attribute holds, where the supplied meaning (the
attribute itself) is within its exact contract.  The listed stratum of `Form.JointSlots` keeps a
constraint that mentions a slot out whole, so for the packaged list it also contains the members
where the attribute fails, and there the supplied meaning leaves its contract.  `Jpack`, `cJoined`, `cSplit` and
`packaging_listed` are stated in `Form.JointLimits`, in this namespace. -/


theorem packaging_equivalent (s : JSit) (σ : String → List Nat → Prop) :
    (∀ c ∈ cJoined, (Jpack cJoined).jholdsS s σ c) ↔ (∀ c ∈ cSplit, (Jpack cJoined).jholdsS s σ c) := by
  simp [cJoined, cSplit, jholdsS]

/-- **One reading space** (an instance of `Form.Joint.JInput.crSpace_repackage`), hence one supplied
verdict. -/
theorem packaging_same_space :
    (Jpack cSplit).crSpace qAttr = (Jpack cJoined).crSpace qAttr ∧
    (Jpack cSplit).jVerdict qAttr = (Jpack cJoined).jVerdict qAttr :=
  ⟨(Jpack cJoined).crSpace_repackage cSplit packaging_equivalent qAttr,
   (Jpack cJoined).repackage_jVerdict cSplit packaging_equivalent qAttr⟩

theorem packaging_routes :
    (Jpack cJoined).jointAsk qAttr = .verdict (.determined .yes) ∧
    (Jpack cSplit).jointAsk qAttr = .verdict (.determined .yes) ∧
    (Jpack cJoined).slotAdequacy qAttr = .adequate (.determined .yes) ∧
    (Jpack cSplit).slotAdequacy qAttr = .adequate (.determined .yes) := by decide

/-- Both lists have a relative supplied reading. -/
theorem packaging_supplied :
    (Jpack cJoined).SuppliedRelative qAttr ∧ (Jpack cSplit).SuppliedRelative qAttr :=
  ⟨((Jpack cJoined).slotAdequacy_sound packaging_routes.2.2.1).1,
    ((Jpack cSplit).slotAdequacy_sound packaging_routes.2.2.2).1⟩


end Form.JointSlotsDemo

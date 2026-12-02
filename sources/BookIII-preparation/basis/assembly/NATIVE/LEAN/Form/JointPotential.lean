import Form.JointSlots

/-!
# Form.JointPotential — adequacy of joint answers, independent of how the constraints are written

## The principle

A joint question whose constraints read domain slots has a verdict under the supplied meanings
(`Form.Joint.JInput.jVerdict`).  Whether that verdict is an *answer* depends on the other meanings
the contracts permit.  The standard must not depend on how the constraints happen to be written:
two constraint lists that hold together under **every** reading of the slot instances
(`ConsUnder`, the hypothesis of `crSpace_repackage`) must give the same adequacy, and the same
adequate answer.  A procedure may still differ in cost between two such lists; the standard may not.

## The potential-admission stratum

A member is **potentially admitted** (`Potential`) when it satisfies every condition of joint
admissibility other than the constraints — reference from the candidate lists, denotation implies
existence, completion, reports under their treatments, type content — and *some* reading of the
slot instances satisfies every constraint there.  By definition it is the union, over all readings,
of the members each reading admits; it mentions no meaning and no contract (`potential_supply`).  It
contains what the supplied meaning admits (`jAdm_potential`), so faithfulness judged on it is never
judged on a family the supplied meaning has filtered.

The hypothetical readings are unrestricted.  They are not required to honour the contracts: a
contract-respecting projection can exclude members that the supplied meaning admits, and then a
verdict certified on it need not be the supplied verdict
(`Form.JointPotentialDemo.restricted_projection_misses`).

**What decides.**  Any stratum between the potential stratum and the members meeting the other
conditions (`Frame`) gives the same faithful readings and the same answer fields
(`stratum_insensitive`): at a member no reading admits, no instance is essential and nothing is
admitted.  The choice that separates this standard from the listed one of `Form.JointSlots` is where
faithfulness is required — at the instances essential at a member (`WithinEss`), not at the
instances the constraints read as written.  The potential stratum is the least base for which this
holds.

## Which instances a reading must respect

An instance `p` is **essential** at a member `s` (`Essential`) when two readings that differ only at
`p` give `s` different contributions — one admits `s` and the other does not, or both admit it with
different answers (`SameOut`).  Readings that agree at every essential instance give the same
contribution (`sameOut_of_agree_essential`); an essential instance is read by the question or a
constraint (`essential_mem`).  A reading is **within the contracts** at `s` when it lies between its
contract's bounds at every instance essential there (`WithinEss`).

## The reading space and the guarantee

`crSpace J q` (`Cascade.Answer.Readings.Space`): the stratum, within-the-contracts at the essential
instances, the constraints, the answer.  `SuppliedRelative q`: the supplied meaning is within its
contracts wherever it matters on the stratum.  `CRAdequate q v`: every completion-relative reading
gives `v`.  The supplied reading's verdict is the joint verdict (`jVerdict_eq`); with it relative,
some verdict is adequate iff the space is invariant, and that verdict is the joint verdict
(`exists_adequate_iff`, `jVerdict_of_adequate`).

**Representation independence.**  Every ingredient of the space is defined from the meaning of the
constraint list, not its syntax.  Two lists are **equivalent** (`ConsEquiv`) when they hold together
under every reading of the slot instances at every situation that meets the other conditions of
admissibility (`Frame`).  Equivalent lists have reading spaces that agree on their stratum
(`crSpace_agreeOn`), hence the same supplied verdict, faithfulness, invariance and adequate verdicts
(`jVerdict_repackage`, `suppliedRelative_repackage`, `crInvariant_repackage`,
`crAdequate_repackage`), and, under two further hypotheses, outcomes of the procedure of the same kind (`slotAdequacy_repackage`).  Lists that hold together at every situation have literally the same
space (`crSpace_repackage`).  The readings of the space range over all valuations of the slot instances,
and equivalence is required under all of them.

**Conservativity.**  Wherever the supplied meaning is faithful on the listed stratum of
`Form.JointSlots` (`ListedSuppliedRelative`), the two standards certify exactly the same verdicts
(`crAdequate_iff_listed`); in particular every verdict the listed contract certifies is certified
here (`listed_conservative`).  The standards differ only where the listed contract reports the
supplied meaning unfaithful: at members no reading can admit (`Form.JointSlotsDemo.packaging_listed`), or at
instances that cannot change the answer.

## The supply a question needs

An instance is **needed** (`Needed`) when it is essential at some member of the stratum.  Being
needed is decided by the same expansion (`neededInsts`, `mem_neededInsts`) and consults no supplied meaning or contract (`needed_supply`); equivalent lists need the same instances (`needed_repackage`).  As on the stratum, the readings of the other instances range over all valuations, so an instance can be needed where no reading respecting the other contracts lets it matter; the fidelity requirement is then conservative (`Form.JointPotentialDemo.conservative_unfaithful`).
The supplies a question requires (`NeededSupplied`) are: well-formed declarations and question; the
needs that come from no domain slot (`nonSlotNeeds` — type content, role bindings and typing
entries the question, the constraints, the reports and the type content read, judged as written);
and, at every needed instance, a meaning and a contract that instantiate, with type content for every
membership they read.  Supplying every *mentioned* slot implies it (`neededSupplied_of_supplied`).
Supplies off the needed instances are immaterial: they change neither the reading space on the
stratum, nor the supplied verdict, nor faithfulness, nor adequacy (`supply_congr`); and, when the declarations stay equally well formed — well-formedness reads every supplied meaning and contract — nor the kind of response (`slotAdequacy_supply_congr`).

## The procedure

`slotAdequacy` checks well-formedness, the needed supplies, the faithfulness of the supplied meaning
wherever it matters on the stratum (`unfaithfulB_iff`), then the exact criterion
`Cascade.Answer.Readings.Space.invariant_iff`, by expanding, per reference assignment, the
assignments of the `k` slot instances read (`possibleB_iff`, `forcedB_iff`).  Whether an instance is
essential at a member is decided by the same expansion over the other `k - 1` instances
(`essential_iff_sel`).  It answers iff the needed supplies are in place and some verdict is adequate
with the supplied reading relative (`slotAdequacy_decides`); an answer is the joint verdict
(`slotAdequacy_sound`); a missing or unusable needed supply is refused, never answered around
(`slotAdequacy_needs_supply`).  An unfaithful outcome names exactly the culprits — the needed
instances at which the supplied meaning leaves its contract where they are essential
(`slotAdequacy_unfaithful`); an unresolved meaning names the contested answers, each realized by one
relative reading and excluded by another, and the needed instances whose contract leaves the reading
open, where relative readings that agree give one field (`slotAdequacy_unresolved`,
`field_congr_open`).  Wherever the slot-free route `Form.Joint.JInput.progress` reaches a verdict,
so does `slotAdequacy`, with the same verdict (`slotAdequacy_of_progress`).

**Presentation invariance of the response.**  Equivalent constraint lists that are equally well
formed and agree on whether the needs from no slot are met receive outcomes of the same kind: the same verdict, or the same kind of refusal with the same culprits, contested answers and latitude as sets (`slotAdequacy_repackage`); the route that answers and the order of listed items may differ.  Both hypotheses are needed: an equivalent list may add an ill-formed or
an uninterpreted conjunct that changes no answer (`Form.JointPotentialDemo.malformed_written_form`,
`membership_written_form`, `role_written_form`).

**Question-relative and global fidelity.**  The entitlement to an answer asks for fidelity at the
instances that matter for the question; global fidelity of the supplied data at every contracted
instance is a separate, stricter property (`GloballyFaithful`), never a gate of the procedure.

There is no allowance and no bound on total work: the expansion is exponential in the number of
slot instances read under a reference assignment.
-/

namespace Form.Joint.JInput
open Cascade Cascade.Answer.Readings

variable (J : JInput)

/-! ## The meaning of the constraint list -/

/-- Every joint constraint holds at `s` when the slot instances are read from `σ`. -/
def ConsUnder (s : JSit) (σ : String → List Nat → Prop) : Prop := ∀ c ∈ J.constraints, J.jholdsS s σ c

/-- **The potential-admission stratum**: the members that satisfy every condition of joint
admissibility other than the constraints and that some reading of the slot instances admits. -/
def Potential (s : JSit) : Prop := ∃ σ, J.AdmUnder s σ

/-- Two readings give `s` the same contribution to the question: neither admits it, or both admit it
with the same answer. -/
def SameOut (s : JSit) (q : JQ) (σ σ' : String → List Nat → Prop) : Prop :=
  (J.ConsUnder s σ ↔ J.ConsUnder s σ') ∧ (J.ConsUnder s σ → J.jAnsS s q σ = J.jAnsS s q σ')

/-- Two readings agree at every instance except `p`. -/
def AgreeOff (p : String × List Nat) (σ σ' : String → List Nat → Prop) : Prop :=
  ∀ n args, (n, args) ≠ p → (σ n args ↔ σ' n args)

/-- **An essential instance** at `s`: two readings that differ only at `p` give `s` different
contributions. -/
def Essential (s : JSit) (q : JQ) (p : String × List Nat) : Prop :=
  ∃ σ σ', AgreeOff p σ σ' ∧ ¬ J.SameOut s q σ σ'

/-- A reading lies within the contracts at every instance essential at `s`. -/
def WithinEss (s : JSit) (q : JQ) (σ : String → List Nat → Prop) : Prop :=
  ∀ p, J.Essential s q p → ∀ lo hi, J.contractLf p.1 p.2 = some (lo, hi) →
    (lo.holds J.pres s.G s.v → σ p.1 p.2) ∧ (σ p.1 p.2 → hi.holds J.pres s.G s.v)

/-- **The reading space of a joint question**: members are joint situations; readings are slot
valuations; the potential-admission stratum, the contracts at the essential instances, the
constraints, the answer. -/
noncomputable def crSpace (q : JQ) : Space JSit (String → List Nat → Prop) Ans where
  base := J.Potential
  within := fun s σ => J.WithinEss s q σ
  cons := fun s σ => J.ConsUnder s σ
  ans := fun s σ => J.jAnsS s q σ

/-- The supplied meaning is within its contracts wherever it matters on the stratum. -/
def SuppliedRelative (q : JQ) : Prop := (J.crSpace q).Relative J.slotSem

/-- All completion-relative readings give the question one answer field. -/
def CRInvariant (q : JQ) : Prop := (J.crSpace q).Invariant

/-- **Completion-relative adequacy of a verdict**: every reading within the contracts at every
member of the stratum gives the question the verdict `v`. -/
def CRAdequate (q : JQ) (v : Verdict) : Prop :=
  ∀ M, (J.crSpace q).Relative M → (J.crSpace q).verdict M = v

/-! ## The stratum -/

theorem admUnder_iff (s : JSit) (σ : String → List Nat → Prop) :
    J.AdmUnder s σ ↔ J.Base s ∧ J.ConsUnder s σ := by
  rw [← J.base_cons_iff]
  constructor
  · rintro ⟨hb, hs⟩
    refine ⟨hb, fun c hc => ?_⟩
    by_cases h0 : JF.slots c = []
    · exact (J.jholdsS_slotFree s h0 _ _).mp (hb.cons c ((J.mem_freeCons).mpr ⟨hc, h0⟩))
    · exact hs c ((J.mem_slotCons).mpr ⟨hc, h0⟩)
  · rintro ⟨hb, hc⟩
    exact ⟨hb, fun c hc' => hc c ((J.mem_slotCons).mp hc').1⟩

/-- **The other conditions**: everything joint admissibility asks of a situation except the
constraints — reference from the candidate lists, denotation implies existence, completion,
reports under their treatments, type content. -/
structure Frame (s : JSit) : Prop where
  dom : ∀ d, s.ref d ∈ J.candOf d
  exist : ∀ d x, s.ref d = some x → J.pres.Exists s.G x
  comp : J.pres.Completes s.G
  rep : ∀ r ∈ J.reports, J.reportOK s r
  typ : J.typingOK s

theorem admUnder_frame (s : JSit) (σ : String → List Nat → Prop) :
    J.AdmUnder s σ ↔ J.Frame s ∧ J.ConsUnder s σ :=
  ⟨fun h => ⟨⟨h.dom, h.exist, h.comp, h.rep, h.typ⟩, h.cons⟩,
   fun ⟨f, c⟩ => ⟨f.dom, f.exist, f.comp, f.rep, c, f.typ⟩⟩

theorem potential_frame {s : JSit} (h : J.Potential s) : J.Frame s := by
  obtain ⟨σ, hσ⟩ := h; exact ((J.admUnder_frame s σ).mp hσ).1

/-- **Equivalent constraint lists**: at every situation that meets the other conditions, under every
reading of the slot instances, the two lists hold together. -/
def ConsEquiv (cs : List JF) : Prop :=
  ∀ s, J.Frame s → ∀ σ, (∀ c ∈ J.constraints, J.jholdsS s σ c) ↔ (∀ c ∈ cs, J.jholdsS s σ c)

theorem consEquiv_of (cs : List JF)
    (h : ∀ s σ, (∀ c ∈ J.constraints, J.jholdsS s σ c) ↔ (∀ c ∈ cs, J.jholdsS s σ c)) :
    J.ConsEquiv cs := fun s _ σ => h s σ

/-- On the listed slot-free conditions, the constraints under a reading are the slot constraints
under it. -/
theorem consUnder_iff_slotCons {s : JSit} (hb : J.Base s) (σ : String → List Nat → Prop) :
    J.ConsUnder s σ ↔ ∀ c ∈ J.slotCons, J.jholdsS s σ c := by
  constructor
  · intro h c hc; exact h c ((J.mem_slotCons).mp hc).1
  · intro h c hc
    by_cases h0 : JF.slots c = []
    · exact (J.jholdsS_slotFree s h0 _ _).mp (hb.cons c ((J.mem_freeCons).mpr ⟨hc, h0⟩))
    · exact h c ((J.mem_slotCons).mpr ⟨hc, h0⟩)

theorem potential_base {s : JSit} (h : J.Potential s) : J.Base s := by
  obtain ⟨σ, hσ⟩ := h; exact ((J.admUnder_iff s σ).mp hσ).1

theorem potential_iff (s : JSit) : J.Potential s ↔ J.Base s ∧ ∃ σ, J.ConsUnder s σ := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨hb, hc⟩ := (J.admUnder_iff s σ).mp hσ
    exact ⟨hb, σ, hc⟩
  · rintro ⟨hb, σ, hc⟩; exact ⟨σ, (J.admUnder_iff s σ).mpr ⟨hb, hc⟩⟩

theorem jAdm_admUnder (s : JSit) : J.JAdm s ↔ J.AdmUnder s (J.slotSem s) :=
  ⟨fun h => ⟨h.dom, h.exist, h.comp, h.rep, h.cons, h.typ⟩,
   fun h => ⟨h.dom, h.exist, h.comp, h.rep, h.cons, h.typ⟩⟩

/-- **What the supplied meaning admits is on the stratum.** -/
theorem jAdm_potential {s : JSit} (h : J.JAdm s) : J.Potential s :=
  ⟨_, (J.jAdm_admUnder s).mp h⟩

/-- **The stratum is the union of the admitted families of all readings**: a member is potentially
admitted iff some reading admits it.  No smaller set contains every reading's family. -/
theorem potential_iff_family (q : JQ) (s : JSit) :
    J.Potential s ↔ ∃ M, s ∈ (J.crSpace q).family M := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨fun _ => σ, ⟨σ, hσ⟩, ((J.admUnder_iff s σ).mp hσ).2⟩
  · rintro ⟨M, hp, -⟩; exact hp

/-- **The stratum mentions no meaning and no contract.** -/
theorem potential_supply (ms : List Meaning) (ks : List Contract) (s : JSit) :
    ({ J with meanings := ms, contracts := ks } : JInput).Potential s ↔ J.Potential s := by
  have hj : ∀ σ φ, ({ J with meanings := ms, contracts := ks } : JInput).jholdsS s σ φ ↔ J.jholdsS s σ φ :=
    fun σ φ => J.jholdsS_congr (J' := { J with meanings := ms, contracts := ks }) rfl rfl s σ φ
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨σ, ⟨h.dom, h.exist, h.comp, h.rep, fun c hc => (hj σ c).mp (h.cons c hc), h.typ⟩⟩
  · rintro ⟨σ, h⟩
    exact ⟨σ, ⟨h.dom, h.exist, h.comp, h.rep, fun c hc => (hj σ c).mpr (h.cons c hc), h.typ⟩⟩

/-! ## Same contribution, essential instances -/

variable {J}

theorem SameOut.refl (s : JSit) (q : JQ) (σ : String → List Nat → Prop) : J.SameOut s q σ σ :=
  ⟨Iff.rfl, fun _ => rfl⟩

theorem SameOut.symm {s : JSit} {q : JQ} {σ σ' : String → List Nat → Prop} (h : J.SameOut s q σ σ') :
    J.SameOut s q σ' σ :=
  ⟨h.1.symm, fun hc => (h.2 (h.1.mpr hc)).symm⟩

theorem SameOut.trans {s : JSit} {q : JQ} {σ σ' σ'' : String → List Nat → Prop}
    (h : J.SameOut s q σ σ') (h' : J.SameOut s q σ' σ'') : J.SameOut s q σ σ'' :=
  ⟨h.1.trans h'.1, fun hc => (h.2 hc).trans (h'.2 (h.1.mp hc))⟩

variable (J)

theorem jAnsS_congr_read {s : JSit} {q : JQ} {σ σ' : String → List Nat → Prop}
    (h : ∀ p ∈ J.readInsts s.ref q, σ p.1 p.2 ↔ σ' p.1 p.2) : J.jAnsS s q σ = J.jAnsS s q σ' := by
  have e1 : J.jholdsS s σ q.pre ↔ J.jholdsS s σ' q.pre :=
    J.jholdsS_local s q.pre (fun p hp => h p (J.instsF_sub_read (by simp) hp))
  have e2 : J.jholdsS s σ q.body ↔ J.jholdsS s σ' q.body :=
    J.jholdsS_local s q.body (fun p hp => h p (J.instsF_sub_read (by simp) hp))
  unfold jAnsS
  by_cases h1 : J.jholdsS s σ q.pre
  · rw [ite_eq_left h1, ite_eq_left (e1.mp h1)]
    by_cases h2 : J.jholdsS s σ q.body
    · rw [ite_eq_left h2, ite_eq_left (e2.mp h2)]
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (e2.mpr h))]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (e1.mpr h))]

/-- **Locality**: readings that agree at every instance read by the question and the constraints
give the same contribution. -/
theorem sameOut_of_read {s : JSit} {q : JQ} {σ σ' : String → List Nat → Prop}
    (h : ∀ p ∈ J.readInsts s.ref q, σ p.1 p.2 ↔ σ' p.1 p.2) : J.SameOut s q σ σ' := by
  have hc : J.ConsUnder s σ ↔ J.ConsUnder s σ' := by
    unfold ConsUnder
    constructor
    · intro hh c hcm
      exact (J.jholdsS_local s c (fun p hp => h p (J.instsF_sub_read (by simp [hcm]) hp))).mp (hh c hcm)
    · intro hh c hcm
      exact (J.jholdsS_local s c (fun p hp => h p (J.instsF_sub_read (by simp [hcm]) hp))).mpr (hh c hcm)
  exact ⟨hc, fun _ => J.jAnsS_congr_read h⟩

/-- **An essential instance is read** by the question or a constraint. -/
theorem essential_mem {s : JSit} {q : JQ} {p : String × List Nat} (h : J.Essential s q p) :
    p ∈ J.readInsts s.ref q := by
  by_contra hp
  obtain ⟨σ, σ', hag, hn⟩ := h
  exact hn (J.sameOut_of_read (fun x hx => hag x.1 x.2 (fun e => hp (e ▸ hx))))

open Classical in
/-- **Readings that agree at every essential instance give the same contribution.**  (Change one
inessential instance at a time, over the finite list of instances read.) -/
theorem sameOut_of_agree_essential {s : JSit} {q : JQ} {σ σ' : String → List Nat → Prop}
    (h : ∀ p, J.Essential s q p → (σ p.1 p.2 ↔ σ' p.1 p.2)) : J.SameOut s q σ σ' := by
  let τ : List (String × List Nat) → String → List Nat → Prop :=
    fun L n args => if (n, args) ∈ L then σ' n args else σ n args
  have step : ∀ L, J.SameOut s q σ (τ L) := by
    intro L
    induction L with
    | nil => exact J.sameOut_of_read (fun p _ => by simp [τ])
    | cons p L ih =>
      refine ih.trans ?_
      by_cases hp : σ p.1 p.2 ↔ σ' p.1 p.2
      · refine J.sameOut_of_read (fun x _ => ?_)
        by_cases hx : x = p
        · subst hx
          by_cases hL : x ∈ L
          · simp [τ, hL]
          · simp [τ, hL, hp]
        · have : ¬ (x.1, x.2) = p := by simpa using hx
          simp [τ, this]
      · have hne : ¬ J.Essential s q p := fun he => hp (h p he)
        by_contra hn
        refine hne ⟨τ L, τ (p :: L), fun n args hx => ?_, hn⟩
        simp [τ, hx]
  have hend : J.SameOut s q (τ (J.readInsts s.ref q)) σ' :=
    J.sameOut_of_read (fun p hp => by simp [τ, hp])
  exact (step _).trans hend

/-! ## Representation independence -/

/-- **The reading space depends only on what the constraints, the formulas and the contracts mean.** -/
theorem crSpace_congr {J' : JInput} (hj : ∀ s σ φ, J'.jholdsS s σ φ ↔ J.jholdsS s σ φ)
    (hadm : ∀ s σ, J'.AdmUnder s σ ↔ J.AdmUnder s σ) (hcons : ∀ s σ, J'.ConsUnder s σ ↔ J.ConsUnder s σ)
    (hk : ∀ n args, J'.contractLf n args = J.contractLf n args) (hp : J'.pres = J.pres) (q : JQ) :
    J'.crSpace q = J.crSpace q := by
  have hans : ∀ s q σ, J'.jAnsS s q σ = J.jAnsS s q σ := by
    intro s q σ
    unfold jAnsS
    have e1 := hj s σ q.pre
    have e2 := hj s σ q.body
    by_cases h1 : J.jholdsS s σ q.pre
    · rw [ite_eq_left (e1.mpr h1), ite_eq_left h1]
      by_cases h2 : J.jholdsS s σ q.body
      · rw [ite_eq_left (e2.mpr h2), ite_eq_left h2]
      · rw [ite_eq_right (fun h => h2 (e2.mp h)), ite_eq_right h2]
    · rw [ite_eq_right (fun h => h1 (e1.mp h)), ite_eq_right h1]
  have hpot : ∀ s, J'.Potential s ↔ J.Potential s := fun s =>
    ⟨fun ⟨σ, hσ⟩ => ⟨σ, (hadm s σ).mp hσ⟩, fun ⟨σ, hσ⟩ => ⟨σ, (hadm s σ).mpr hσ⟩⟩
  have hsame : ∀ s q σ σ', J'.SameOut s q σ σ' ↔ J.SameOut s q σ σ' := by
    intro s q σ σ'
    unfold SameOut
    rw [hcons s σ, hcons s σ', hans s q σ, hans s q σ']
  have hess : ∀ s q p, J'.Essential s q p ↔ J.Essential s q p := by
    intro s q p
    unfold Essential
    simp only [hsame]
  unfold crSpace
  congr 1
  · funext s; exact propext (hpot s)
  · funext s σ
    apply propext
    unfold WithinEss
    rw [hp]
    constructor
    · intro hw p he lo hi hc; exact hw p ((hess s q p).mpr he) lo hi ((hk _ _).trans hc)
    · intro hw p he lo hi hc; exact hw p ((hess s q p).mp he) lo hi ((hk _ _).symm.trans hc)
  · funext s σ; exact propext (hcons s σ)
  · funext s σ; exact hans s q σ

/-- **The reading space is a function of the meaning of the constraint list**: two lists that hold
together under every reading of the slot instances have the same reading space. -/
theorem crSpace_repackage (cs : List JF)
    (h : ∀ s σ, (∀ c ∈ J.constraints, J.jholdsS s σ c) ↔ (∀ c ∈ cs, J.jholdsS s σ c)) (q : JQ) :
    ({ J with constraints := cs } : JInput).crSpace q = J.crSpace q := by
  let J' : JInput := { J with constraints := cs }
  have hj : ∀ s σ φ, J'.jholdsS s σ φ ↔ J.jholdsS s σ φ :=
    fun s σ φ => J.jholdsS_congr (J' := J') rfl rfl s σ φ
  refine J.crSpace_congr hj (fun s σ => J.admUnder_repackage cs h s σ) (fun s σ => ?_)
    (fun _ _ => rfl) rfl q
  unfold ConsUnder
  constructor
  · intro hc; exact (h s σ).mpr (fun c hcm => (hj s σ c).mp (hc c hcm))
  · intro hc c hcm; exact (hj s σ c).mpr ((h s σ).mp hc c hcm)

/-- **The reading space depends on the contracts, not on the supplied meanings.** -/
theorem crSpace_meanings (ms : List Meaning) (q : JQ) :
    ({ J with meanings := ms } : JInput).crSpace q = J.crSpace q := by
  let J' : JInput := { J with meanings := ms }
  have hj : ∀ s σ φ, J'.jholdsS s σ φ ↔ J.jholdsS s σ φ :=
    fun s σ φ => J.jholdsS_congr (J' := J') rfl rfl s σ φ
  refine J.crSpace_congr hj (fun s σ => ?_) (fun s σ => ?_) (fun _ _ => rfl) rfl q
  · exact ⟨fun h => ⟨h.dom, h.exist, h.comp, h.rep, fun c hc => (hj s σ c).mp (h.cons c hc), h.typ⟩,
      fun h => ⟨h.dom, h.exist, h.comp, h.rep, fun c hc => (hj s σ c).mpr (h.cons c hc), h.typ⟩⟩
  · exact ⟨fun h c hc => (hj s σ c).mp (h c hc), fun h c hc => (hj s σ c).mpr (h c hc)⟩

/-- **Equivalent constraint lists have reading spaces that agree on their stratum**: the same
stratum, and at each of its members the same essential instances and contract conditions, the same
constraints and the same answers. -/
theorem crSpace_agreeOn {cs : List JF} (h : J.ConsEquiv cs) (q : JQ) :
    (({ J with constraints := cs } : JInput).crSpace q).AgreeOn (J.crSpace q) := by
  let J' : JInput := { J with constraints := cs }
  have hj : ∀ s σ φ, J'.jholdsS s σ φ ↔ J.jholdsS s σ φ :=
    fun s σ φ => J.jholdsS_congr (J' := J') rfl rfl s σ φ
  have hframe : ∀ s, J'.Frame s ↔ J.Frame s := fun _ =>
    ⟨fun f => ⟨f.dom, f.exist, f.comp, f.rep, f.typ⟩, fun f => ⟨f.dom, f.exist, f.comp, f.rep, f.typ⟩⟩
  have hcons : ∀ s, J.Frame s → ∀ σ, J'.ConsUnder s σ ↔ J.ConsUnder s σ := by
    intro s hf σ
    unfold ConsUnder
    constructor
    · intro hc; exact (h s hf σ).mpr (fun c hcm => (hj s σ c).mp (hc c hcm))
    · intro hc c hcm; exact (hj s σ c).mpr ((h s hf σ).mp hc c hcm)
  have hans : ∀ s q σ, J'.jAnsS s q σ = J.jAnsS s q σ := by
    intro s q σ
    unfold jAnsS
    have e1 := hj s σ q.pre
    have e2 := hj s σ q.body
    by_cases h1 : J.jholdsS s σ q.pre
    · rw [ite_eq_left (e1.mpr h1), ite_eq_left h1]
      by_cases h2 : J.jholdsS s σ q.body
      · rw [ite_eq_left (e2.mpr h2), ite_eq_left h2]
      · rw [ite_eq_right (fun h => h2 (e2.mp h)), ite_eq_right h2]
    · rw [ite_eq_right (fun h => h1 (e1.mp h)), ite_eq_right h1]
  have hpot : ∀ s, J'.Potential s ↔ J.Potential s := by
    intro s
    constructor
    · rintro ⟨σ, hσ⟩
      obtain ⟨hf, hc⟩ := (J'.admUnder_frame s σ).mp hσ
      exact ⟨σ, (J.admUnder_frame s σ).mpr ⟨(hframe s).mp hf, (hcons s ((hframe s).mp hf) σ).mp hc⟩⟩
    · rintro ⟨σ, hσ⟩
      obtain ⟨hf, hc⟩ := (J.admUnder_frame s σ).mp hσ
      exact ⟨σ, (J'.admUnder_frame s σ).mpr ⟨(hframe s).mpr hf, (hcons s hf σ).mpr hc⟩⟩
  have hsame : ∀ s, J.Frame s → ∀ σ σ', J'.SameOut s q σ σ' ↔ J.SameOut s q σ σ' := by
    intro s hf σ σ'
    unfold SameOut
    rw [hcons s hf σ, hcons s hf σ', hans s q σ, hans s q σ']
  have hess : ∀ s, J.Frame s → ∀ p, J'.Essential s q p ↔ J.Essential s q p := by
    intro s hf p
    unfold Essential
    simp only [hsame s hf]
  refine ⟨hpot, fun s hs σ => ?_, fun s hs σ => ?_, fun s _ σ => hans s q σ⟩
  · have hf : J.Frame s := (hframe s).mp (J'.potential_frame hs)
    show J'.WithinEss s q σ ↔ J.WithinEss s q σ
    unfold WithinEss
    constructor
    · intro hw p he lo hi hc; exact hw p ((hess s hf p).mpr he) lo hi hc
    · intro hw p he lo hi hc; exact hw p ((hess s hf p).mp he) lo hi hc
  · exact hcons s ((hframe s).mp (J'.potential_frame hs)) σ

theorem suppliedRelative_repackage {cs : List JF} (h : J.ConsEquiv cs) (q : JQ) :
    ({ J with constraints := cs } : JInput).SuppliedRelative q ↔ J.SuppliedRelative q :=
  (J.crSpace_agreeOn h q).relative_iff _

theorem crInvariant_repackage {cs : List JF} (h : J.ConsEquiv cs) (q : JQ) :
    ({ J with constraints := cs } : JInput).CRInvariant q ↔ J.CRInvariant q :=
  (J.crSpace_agreeOn h q).invariant_iff

theorem crAdequate_repackage {cs : List JF} (h : J.ConsEquiv cs) (q : JQ) (v : Verdict) :
    ({ J with constraints := cs } : JInput).CRAdequate q v ↔ J.CRAdequate q v := by
  have ha := J.crSpace_agreeOn h q
  unfold CRAdequate
  constructor
  · intro hv M hM; rw [← ha.verdict_eq]; exact hv M ((ha.relative_iff M).mpr hM)
  · intro hv M hM; rw [ha.verdict_eq]; exact hv M ((ha.relative_iff M).mp hM)

/-! ## The supplied verdict and adequacy -/

open Classical in
/-- **The joint verdict is the verdict of the supplied reading** in the reading space. -/
theorem jVerdict_eq (q : JQ) : J.jVerdict q = (J.crSpace q).verdict J.slotSem := by
  have h : ∀ a, J.JPossible q a ↔ a ∈ (J.crSpace q).field J.slotSem := by
    intro a
    rw [Space.field_mem_iff]
    constructor
    · rintro ⟨s, hs, he⟩
      exact ⟨s, J.jAdm_potential hs, ((J.admUnder_iff s _).mp ((J.jAdm_admUnder s).mp hs)).2, he⟩
    · rintro ⟨s, hb, hc, he⟩
      exact ⟨s, (J.jAdm_admUnder s).mpr ((J.admUnder_iff s _).mpr ⟨J.potential_base hb, hc⟩), he⟩
  unfold jVerdict Space.verdict
  simp only [h]

/-- **Equivalent constraint lists have the same joint verdict.** -/
theorem jVerdict_repackage {cs : List JF} (h : J.ConsEquiv cs) (q : JQ) :
    ({ J with constraints := cs } : JInput).jVerdict q = J.jVerdict q := by
  rw [jVerdict_eq, jVerdict_eq, (J.crSpace_agreeOn h q).verdict_eq]
  rfl

/-- Under adequacy the joint verdict is the adequate verdict. -/
theorem jVerdict_of_adequate {q : JQ} {v : Verdict} (hs : J.SuppliedRelative q) (h : J.CRAdequate q v) :
    J.jVerdict q = v := by
  rw [J.jVerdict_eq]; exact h _ hs

/-- **Adequacy with a relative supplied reading is invariance.** -/
theorem exists_adequate_iff (q : JQ) :
    (∃ v, J.SuppliedRelative q ∧ J.CRAdequate q v) ↔ J.SuppliedRelative q ∧ J.CRInvariant q := by
  constructor
  · rintro ⟨v, hs, h⟩; exact ⟨hs, Space.invariant_of_verdicts h⟩
  · rintro ⟨hs, hi⟩
    refine ⟨(J.crSpace q).verdict J.slotSem, hs, fun M hM => ?_⟩
    have hi' : (J.crSpace q).Invariant := hi
    rw [Space.verdict_of_invariant hi' hM, Space.verdict_of_invariant hi' hs]

/-- **An empty stratum is an adequate empty family**: when no reading admits any member, the
supplied meaning is relative and every reading gives `noAdmissible`. -/
theorem empty_adequate {q : JQ} (h : ∀ s, ¬ J.Potential s) :
    J.SuppliedRelative q ∧ J.CRAdequate q .noAdmissible := by
  refine ⟨fun s hs => absurd hs (h s), fun M _ => Space.verdict_noAdmissible_iff.mpr ?_⟩
  ext s
  simp only [Set.mem_empty_iff_false, iff_false]
  exact fun hs => h s hs.1

/-- **The stratum between `Potential` and `Frame` is immaterial**: a reading space with any base `B`
containing the potential stratum and contained in the frame has the same faithful readings and the
same answer fields. -/
theorem stratum_insensitive (q : JQ) {B : JSit → Prop} (h1 : ∀ s, J.Potential s → B s)
    (h2 : ∀ s, B s → J.Frame s) (M : JSit → String → List Nat → Prop) :
    (({ J.crSpace q with base := B } : Space JSit (String → List Nat → Prop) Ans).Relative M ↔
      (J.crSpace q).Relative M) ∧
    ({ J.crSpace q with base := B } : Space JSit (String → List Nat → Prop) Ans).field M =
      (J.crSpace q).field M := by
  have hne : ∀ s, B s → ¬ J.Potential s → ∀ p, ¬ J.Essential s q p := by
    intro s hb hp p ⟨σ, σ', _, hn⟩
    apply hn
    have hc : ∀ τ, ¬ J.ConsUnder s τ := fun τ hτ => hp ⟨τ, (J.admUnder_frame s τ).mpr ⟨h2 s hb, hτ⟩⟩
    exact ⟨⟨fun h => absurd h (hc σ), fun h => absurd h (hc σ')⟩, fun h => absurd h (hc σ)⟩
  refine ⟨⟨fun hr s hs => hr s (h1 s hs), fun hr s hb => ?_⟩, ?_⟩
  · by_cases hp : J.Potential s
    · exact hr s hp
    · intro p hess; exact absurd hess (hne s hb hp p)
  · ext a
    rw [Space.field_mem_iff, Space.field_mem_iff]
    constructor
    · rintro ⟨s, hb, hc, he⟩
      exact ⟨s, ⟨M s, (J.admUnder_frame s _).mpr ⟨h2 s hb, hc⟩⟩, hc, he⟩
    · rintro ⟨s, hp, hc, he⟩; exact ⟨s, h1 s hp, hc, he⟩

/-! ## Conservativity over the listed stratum -/

open Classical in
/-- A reading on the stratum, repaired off the essential instances by the supplied meaning. -/
noncomputable def repairBy (q : JQ) (M : JSit → String → List Nat → Prop) : JSit → String → List Nat → Prop :=
  fun s n args => if J.Potential s ∧ J.Essential s q (n, args) then M s n args else J.slotSem s n args

theorem listed_relative_of_repair {q : JQ} (hl : J.ListedSuppliedRelative q) {M : JSit → String → List Nat → Prop}
    (hM : (J.crSpace q).Relative M) : (J.listedSpace q).Relative (J.repairBy q M) := by
  intro s hb p hp lo hi hk
  by_cases he : J.Potential s ∧ J.Essential s q p
  · have := hM s he.1 p he.2 lo hi hk
    simpa [repairBy, he] using this
  · have := hl s hb p hp lo hi hk
    simpa [repairBy, he] using this

theorem field_repair (q : JQ) (M : JSit → String → List Nat → Prop) :
    (J.listedSpace q).field (J.repairBy q M) = (J.crSpace q).field M := by
  ext a
  rw [Space.field_mem_iff, Space.field_mem_iff]
  have key : ∀ s, J.Potential s → J.SameOut s q (M s) (J.repairBy q M s) := fun s hs =>
    J.sameOut_of_agree_essential (fun p hp => by simp [repairBy, hs, hp])
  constructor
  · rintro ⟨s, hb, hc, he⟩
    have hadm : J.AdmUnder s (J.repairBy q M s) := (J.base_cons_iff s _).mp ⟨hb, hc⟩
    have hp : J.Potential s := ⟨_, hadm⟩
    have hcr : J.ConsUnder s (J.repairBy q M s) := ((J.admUnder_iff s _).mp hadm).2
    have hcm := (key s hp).1.mpr hcr
    exact ⟨s, hp, hcm, ((key s hp).2 hcm).trans he⟩
  · rintro ⟨s, hp, hc, he⟩
    have hcr := (key s hp).1.mp hc
    have hadm : J.AdmUnder s (J.repairBy q M s) := (J.admUnder_iff s _).mpr ⟨J.potential_base hp, hcr⟩
    obtain ⟨hb, hsc⟩ := (J.base_cons_iff s _).mpr hadm
    exact ⟨s, hb, hsc, ((key s hp).2 hc).symm.trans he⟩

/-- **Every listed-stratum relative reading is relative here.** -/
theorem relative_of_listed {q : JQ} {M : JSit → String → List Nat → Prop}
    (hM : (J.listedSpace q).Relative M) : (J.crSpace q).Relative M := by
  intro s hs p hp lo hi hk
  exact hM s (J.potential_base hs) p (J.essential_mem hp) lo hi hk

theorem field_listed (q : JQ) (M : JSit → String → List Nat → Prop) :
    (J.listedSpace q).field M = (J.crSpace q).field M := by
  ext a
  rw [Space.field_mem_iff, Space.field_mem_iff]
  constructor
  · rintro ⟨s, hb, hc, he⟩
    have hadm : J.AdmUnder s (M s) := (J.base_cons_iff s _).mp ⟨hb, hc⟩
    exact ⟨s, ⟨_, hadm⟩, ((J.admUnder_iff s _).mp hadm).2, he⟩
  · rintro ⟨s, hp, hc, he⟩
    have hadm : J.AdmUnder s (M s) := (J.admUnder_iff s _).mpr ⟨J.potential_base hp, hc⟩
    obtain ⟨hb, hsc⟩ := (J.base_cons_iff s _).mpr hadm
    exact ⟨s, hb, hsc, he⟩

/-- **Faithfulness on the listed stratum implies faithfulness here.** -/
theorem suppliedRelative_of_listed {q : JQ} (hl : J.ListedSuppliedRelative q) : J.SuppliedRelative q :=
  J.relative_of_listed hl

/-- **Conservativity**: where the supplied meaning is faithful on the listed stratum, the two
standards certify exactly the same verdicts. -/
theorem crAdequate_iff_listed {q : JQ} (hl : J.ListedSuppliedRelative q) (v : Verdict) :
    J.CRAdequate q v ↔ J.ListedAdequate q v := by
  constructor
  · intro h M hM
    have := h M (J.relative_of_listed hM)
    unfold Space.verdict at this ⊢
    rw [J.field_listed q M]; exact this
  · intro h M hM
    have := h _ (J.listed_relative_of_repair hl hM)
    unfold Space.verdict at this ⊢
    rw [← J.field_repair q M]; exact this

theorem listed_conservative {q : JQ} {v : Verdict} (hl : J.ListedSuppliedRelative q) (h : J.ListedAdequate q v) :
    J.SuppliedRelative q ∧ J.CRAdequate q v :=
  ⟨J.suppliedRelative_of_listed hl, (J.crAdequate_iff_listed hl v).mpr h⟩

/-! ## The finite expansion -/

/-- The truth of `a ↔ b`, as a formula of the engine. -/
def iffLf (a b : Lf) : Lf := .and (Lf.imp a b) (Lf.imp b a)

theorem iffLf_holds {P : Pres} {G : Comp} {v : Val} (a b : Lf) :
    (iffLf a b).holds P G v ↔ (a.holds P G v ↔ b.holds P G v) := by
  simp only [iffLf, Lf.imp, Lf.holds]
  tauto

/-- The two assignments `β` and `β'` give the same answer. -/
def ansEqLf (ρ : Nat → Option Nat) (q : JQ) (β β' : List (String × List Nat)) : Lf :=
  Lf.disj ([Ans.yes, .no, .inapplicable].map (fun a => .and (J.ansIs ρ q β a) (J.ansIs ρ q β' a)))

theorem ansEqLf_iff (ρ : Nat → Option Nat) (G : Comp) (v : Val) (q : JQ) (β β' : List (String × List Nat)) :
    (J.ansEqLf ρ q β β').holds J.pres G v ↔
      J.jAnsS ⟨ρ, G, v⟩ q (selσ β) = J.jAnsS ⟨ρ, G, v⟩ q (selσ β') := by
  simp only [ansEqLf, Lf.holds_disj, List.mem_map]
  constructor
  · rintro ⟨_, ⟨a, -, rfl⟩, h1, h2⟩
    exact ((J.ansIs_iff ρ G v q β a).mp h1).trans ((J.ansIs_iff ρ G v q β' a).mp h2).symm
  · intro h
    refine ⟨_, ⟨J.jAnsS ⟨ρ, G, v⟩ q (selσ β), by cases J.jAnsS ⟨ρ, G, v⟩ q (selσ β) <;> simp, rfl⟩,
      (J.ansIs_iff ρ G v q β _).mpr rfl, (J.ansIs_iff ρ G v q β' _).mpr h.symm⟩

/-- The two assignments give the same contribution (on the listed slot-free conditions). -/
def sameOutLf (ρ : Nat → Option Nat) (q : JQ) (β β' : List (String × List Nat)) : Lf :=
  .and (iffLf (J.slotConsLf ρ β) (J.slotConsLf ρ β')) (Lf.imp (J.slotConsLf ρ β) (J.ansEqLf ρ q β β'))

theorem sameOutLf_iff (ρ : Nat → Option Nat) (G : Comp) (v : Val) (q : JQ) (β β' : List (String × List Nat))
    (hb : J.Base ⟨ρ, G, v⟩) :
    (J.sameOutLf ρ q β β').holds J.pres G v ↔ J.SameOut ⟨ρ, G, v⟩ q (selσ β) (selσ β') := by
  simp only [sameOutLf, Lf.holds, Lf.imp, iffLf_holds, J.slotConsLf_iff, J.ansEqLf_iff, SameOut,
    J.consUnder_iff_slotCons hb]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun hc => (h2.resolve_left (not_not.mpr hc))⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_cases hc : ∀ c ∈ J.slotCons, J.jholdsS ⟨ρ, G, v⟩ (selσ β) c
    · exact .inr (h2 hc)
    · exact .inl hc

/-- Instance `p` is essential: two assignments differing only at `p` give different contributions. -/
def essLf (ρ : Nat → Option Nat) (q : JQ) (p : String × List Nat) : Lf :=
  Lf.disj (((J.readInsts ρ q).erase p).sublists.map (fun β => .not (J.sameOutLf ρ q β (p :: β))))

theorem selσ_agree_read {ρ : Nat → Option Nat} {q : JQ} (σ : String → List Nat → Prop) :
    ∀ p ∈ J.readInsts ρ q, (σ p.1 p.2 ↔ selσ (J.assignOf ρ q σ) p.1 p.2) :=
  fun _ hp => (J.assignOf_agree ρ q σ hp).symm

/-- **Essentiality is decided over the assignments of the other instances read.** -/
theorem essential_iff_sel (s : JSit) (q : JQ) (p : String × List Nat) :
    J.Essential s q p ↔
      ∃ β ∈ ((J.readInsts s.ref q).erase p).sublists, ¬ J.SameOut s q (selσ β) (selσ (p :: β)) := by
  classical
  constructor
  · intro he
    have hpR := J.essential_mem he
    obtain ⟨σ, σ', hag, hn⟩ := he
    have hnd : (J.readInsts s.ref q).Nodup := List.nodup_dedup _
    let β := ((J.readInsts s.ref q).erase p).filter (fun x => decide (σ x.1 x.2))
    have hβ : β ∈ ((J.readInsts s.ref q).erase p).sublists := List.mem_sublists.mpr List.filter_sublist
    have hpβ : p ∉ β := fun h => by
      have := (List.mem_filter.mp h).1
      exact (hnd.mem_erase_iff.mp this).1 rfl
    -- off `p`, both readings are the assignment `β` on the instances read
    have off : ∀ x ∈ J.readInsts s.ref q, x ≠ p → ((σ x.1 x.2 ↔ x ∈ β) ∧ (σ' x.1 x.2 ↔ x ∈ β)) := by
      intro x hx hxp
      have hxe : x ∈ (J.readInsts s.ref q).erase p := hnd.mem_erase_iff.mpr ⟨hxp, hx⟩
      have h1 : σ x.1 x.2 ↔ x ∈ β := by simp [β, List.mem_filter, hxe]
      exact ⟨h1, (hag x.1 x.2 (by simpa using hxp)).symm.trans h1⟩
    have hpdiff : ¬ (σ p.1 p.2 ↔ σ' p.1 p.2) := by
      intro hpp
      apply hn
      refine J.sameOut_of_read (fun x hx => ?_)
      by_cases hxp : x = p
      · subst hxp; exact hpp
      · exact (off x hx hxp).1.trans (off x hx hxp).2.symm
    refine ⟨β, hβ, fun hs => hn ?_⟩
    have toSel : ∀ τ : String → List Nat → Prop, (∀ x ∈ J.readInsts s.ref q, x ≠ p → (τ x.1 x.2 ↔ x ∈ β)) →
        (τ p.1 p.2 → J.SameOut s q τ (selσ (p :: β))) ∧ (¬ τ p.1 p.2 → J.SameOut s q τ (selσ β)) := by
      intro τ hτ
      constructor
      · intro hτp
        refine J.sameOut_of_read (fun x hx => ?_)
        by_cases hxp : x = p
        · subst hxp; simp [selσ, hτp]
        · have : x ∈ p :: β ↔ x ∈ β := by simp [hxp]
          simp only [selσ]; rw [this]; exact hτ x hx hxp
      · intro hτp
        refine J.sameOut_of_read (fun x hx => ?_)
        by_cases hxp : x = p
        · subst hxp; simp [selσ, hτp, hpβ]
        · simp only [selσ]; exact hτ x hx hxp
    by_cases hσp : σ p.1 p.2
    · have hσ'p : ¬ σ' p.1 p.2 := fun h => hpdiff ⟨fun _ => h, fun _ => hσp⟩
      exact ((toSel σ (fun x hx hxp => (off x hx hxp).1)).1 hσp).trans
        (hs.symm.trans ((toSel σ' (fun x hx hxp => (off x hx hxp).2)).2 hσ'p).symm)
    · have hσ'p : σ' p.1 p.2 := by
        by_contra h; exact hpdiff ⟨fun h' => absurd h' hσp, fun h' => absurd h' h⟩
      exact ((toSel σ (fun x hx hxp => (off x hx hxp).1)).2 hσp).trans
        (hs.trans ((toSel σ' (fun x hx hxp => (off x hx hxp).2)).1 hσ'p).symm)
  · rintro ⟨β, -, hn⟩
    exact ⟨selσ β, selσ (p :: β), fun n args hx => by simp [selσ, hx], hn⟩

theorem essLf_iff (ρ : Nat → Option Nat) (G : Comp) (v : Val) (q : JQ) (p : String × List Nat)
    (hb : J.Base ⟨ρ, G, v⟩) :
    (J.essLf ρ q p).holds J.pres G v ↔ J.Essential ⟨ρ, G, v⟩ q p := by
  rw [J.essential_iff_sel]
  simp only [essLf, Lf.holds_disj, List.mem_map]
  constructor
  · rintro ⟨_, ⟨β, hβ, rfl⟩, h⟩
    exact ⟨β, hβ, fun hs => h ((J.sameOutLf_iff ρ G v q β _ hb).mpr hs)⟩
  · rintro ⟨β, hβ, h⟩
    exact ⟨_, ⟨β, hβ, rfl⟩, fun hs => h ((J.sameOutLf_iff ρ G v q β _ hb).mp hs)⟩

/-- The contract at `p` is consistent here: its lower bound implies its upper bound. -/
def consistentLf (p : String × List Nat) : Lf :=
  match J.contractLf p.1 p.2 with
  | some (lo, hi) => Lf.imp lo hi
  | none => .tt

/-- Every instance read whose contract is inconsistent here is inessential. -/
def coherentLf (ρ : Nat → Option Nat) (q : JQ) : Lf :=
  Lf.conj ((J.readInsts ρ q).map (fun p => .or (J.consistentLf p) (.not (J.essLf ρ q p))))

/-- The assignment `β` lies within the contracts at the instances read whose contract is consistent. -/
def withinKLf (ρ : Nat → Option Nat) (q : JQ) (β : List (String × List Nat)) : Lf :=
  Lf.conj ((J.readInsts ρ q).map (fun p => match J.contractLf p.1 p.2 with
    | some (lo, hi) => if p ∈ β then .or lo hi else .or (.not lo) (.not hi)
    | none => .tt))

/-- Within the contracts at the instances read whose contract is consistent. -/
def WithinK (s : JSit) (q : JQ) (σ : String → List Nat → Prop) : Prop :=
  ∀ p ∈ J.readInsts s.ref q, ∀ lo hi, J.contractLf p.1 p.2 = some (lo, hi) →
    (lo.holds J.pres s.G s.v → hi.holds J.pres s.G s.v) →
    (lo.holds J.pres s.G s.v → σ p.1 p.2) ∧ (σ p.1 p.2 → hi.holds J.pres s.G s.v)

/-- Every instance whose contract is inconsistent at `s` is inessential there. -/
def Coherent (s : JSit) (q : JQ) : Prop :=
  ∀ p ∈ J.readInsts s.ref q, ∀ lo hi, J.contractLf p.1 p.2 = some (lo, hi) →
    ¬ (lo.holds J.pres s.G s.v → hi.holds J.pres s.G s.v) → ¬ J.Essential s q p

theorem withinKLf_iff (ρ : Nat → Option Nat) (G : Comp) (v : Val) (q : JQ) (β : List (String × List Nat)) :
    (J.withinKLf ρ q β).holds J.pres G v ↔ J.WithinK ⟨ρ, G, v⟩ q (selσ β) := by
  simp only [withinKLf, Lf.holds_conj, List.mem_map, WithinK]
  constructor
  · intro h p hp lo hi hc hcons
    have := h _ ⟨p, hp, rfl⟩
    simp only [hc] at this
    by_cases hb : p ∈ β
    · rw [ite_eq_left hb] at this
      simp only [Lf.holds] at this
      exact ⟨fun _ => hb, fun _ => this.elim hcons id⟩
    · rw [ite_eq_right hb] at this
      simp only [Lf.holds] at this
      exact ⟨fun hl => absurd hl (this.elim id (fun hh hl => hh (hcons hl))), fun h' => absurd h' hb⟩
  · rintro h _ ⟨p, hp, rfl⟩
    cases hc : J.contractLf p.1 p.2 with
    | none => simp [Lf.holds]
    | some lh =>
      obtain ⟨lo, hi⟩ := lh
      simp only
      by_cases hcons : lo.holds J.pres G v → hi.holds J.pres G v
      · have := h p hp lo hi hc hcons
        by_cases hb : p ∈ β
        · rw [ite_eq_left hb]; exact .inr (this.2 hb)
        · rw [ite_eq_right hb]; simp only [Lf.holds]; exact .inl (fun hl => hb (this.1 hl))
      · have hl : lo.holds J.pres G v := by
          by_contra hl; exact hcons (fun h' => absurd h' hl)
        have hh : ¬ hi.holds J.pres G v := fun hh => hcons (fun _ => hh)
        by_cases hb : p ∈ β
        · rw [ite_eq_left hb]; exact .inl hl
        · rw [ite_eq_right hb]; simp only [Lf.holds]; exact .inr hh

theorem coherentLf_iff (ρ : Nat → Option Nat) (G : Comp) (v : Val) (q : JQ) (hb : J.Base ⟨ρ, G, v⟩) :
    (J.coherentLf ρ q).holds J.pres G v ↔ J.Coherent ⟨ρ, G, v⟩ q := by
  simp only [coherentLf, Lf.holds_conj, List.mem_map, Coherent]
  constructor
  · intro h p hp lo hi hc hn he
    have := h _ ⟨p, hp, rfl⟩
    simp only [Lf.holds, consistentLf, hc, Lf.imp] at this
    rcases this with h1 | h1
    · exact hn (fun hl => h1.resolve_left (not_not.mpr hl))
    · exact h1 ((J.essLf_iff ρ G v q p hb).mpr he)
  · rintro h _ ⟨p, hp, rfl⟩
    simp only [Lf.holds]
    cases hc : J.contractLf p.1 p.2 with
    | none => left; simp [consistentLf, hc, Lf.holds]
    | some lh =>
      obtain ⟨lo, hi⟩ := lh
      by_cases hcons : lo.holds J.pres G v → hi.holds J.pres G v
      · left
        simp only [consistentLf, hc, Lf.imp, Lf.holds]
        by_cases hl : lo.holds J.pres G v
        · exact .inr (hcons hl)
        · exact .inl hl
      · right
        exact fun he => h p hp lo hi hc hcons ((J.essLf_iff ρ G v q p hb).mp he)

/-- Within the contracts at the essential instances implies coherence. -/
theorem coherent_of_within {s : JSit} {q : JQ} {σ : String → List Nat → Prop} (h : J.WithinEss s q σ) :
    J.Coherent s q := by
  intro p _ lo hi hc hn he
  have := h p he lo hi hc
  apply hn
  intro hl
  exact this.2 (this.1 hl)

/-- Under coherence, within the contracts at the consistent instances read implies within at the
essential instances. -/
theorem withinEss_of_withinK {s : JSit} {q : JQ} {σ : String → List Nat → Prop} (hc : J.Coherent s q)
    (h : J.WithinK s q σ) : J.WithinEss s q σ := by
  intro p he lo hi hk
  have hp := J.essential_mem he
  by_cases hcons : lo.holds J.pres s.G s.v → hi.holds J.pres s.G s.v
  · exact h p hp lo hi hk hcons
  · exact absurd he (hc p hp lo hi hk hcons)

open Classical in
/-- Fill a reading off the essential instances with values within the consistent contracts. -/
noncomputable def fillEss (s : JSit) (q : JQ) (σ : String → List Nat → Prop) : String → List Nat → Prop :=
  fun n args => if J.Essential s q (n, args) then σ n args else
    match J.contractLf n args with
    | some (lo, _) => lo.holds J.pres s.G s.v
    | none => False

theorem fillEss_sameOut (s : JSit) (q : JQ) (σ : String → List Nat → Prop) :
    J.SameOut s q σ (J.fillEss s q σ) :=
  J.sameOut_of_agree_essential (fun p hp => by simp [fillEss, hp])

theorem fillEss_withinK {s : JSit} {q : JQ} {σ : String → List Nat → Prop} (h : J.WithinEss s q σ) :
    J.WithinK s q (J.fillEss s q σ) := by
  intro p _ lo hi hk hcons
  by_cases he : J.Essential s q p
  · have := h p he lo hi hk
    simpa [fillEss, he] using this
  · have e : J.fillEss s q σ p.1 p.2 = lo.holds J.pres s.G s.v := by
      simp [fillEss, he, hk]
    rw [e]
    exact ⟨id, hcons⟩

/-- The stratum, as a formula of the engine. -/
def potLf (ρ : Nat → Option Nat) (q : JQ) : Lf :=
  .and (J.baseLf ρ) (Lf.disj ((J.readInsts ρ q).sublists.map (J.slotConsLf ρ)))

theorem potential_iff_lf (ρ : Nat → Option Nat) (G : Comp) (v : Val) (q : JQ) :
    J.Potential ⟨ρ, G, v⟩ ↔
      (∀ d, ρ d ∈ J.candOf d) ∧ J.pres.Completes G ∧ (J.potLf ρ q).holds J.pres G v := by
  rw [J.potential_iff]
  simp only [potLf, Lf.holds, Lf.holds_disj, List.mem_map]
  constructor
  · rintro ⟨hb, σ, hc⟩
    obtain ⟨hd, hG, hbl⟩ := (J.base_iff ρ G v).mp hb
    refine ⟨hd, hG, hbl, _, ⟨J.assignOf ρ q σ, J.assignOf_mem ρ q σ, rfl⟩, ?_⟩
    exact (J.slotConsLf_iff ρ G v _).mpr ((J.cons_assign ρ G v q σ).mp ((J.consUnder_iff_slotCons hb σ).mp hc))
  · rintro ⟨hd, hG, hbl, _, ⟨β, -, rfl⟩, hs⟩
    have hb := (J.base_iff ρ G v).mpr ⟨hd, hG, hbl⟩
    exact ⟨hb, selσ β, (J.consUnder_iff_slotCons hb _).mpr ((J.slotConsLf_iff ρ G v β).mp hs)⟩

/-- Some assignment within the consistent contracts realizes `a`, at a coherent member of the
listed slot-free conditions. -/
def possibleLf (ρ : Nat → Option Nat) (q : JQ) (a : Ans) : Lf :=
  .and (J.baseLf ρ) (.and (J.coherentLf ρ q)
    (Lf.disj ((J.readInsts ρ q).sublists.map (fun β =>
      .and (J.withinKLf ρ q β) (.and (J.slotConsLf ρ β) (J.ansIs ρ q β a))))))

/-- At a member of the stratum: incoherent, or every assignment within the consistent contracts
satisfies the slot constraints and gives `a`. -/
def forcedLf (ρ : Nat → Option Nat) (q : JQ) (a : Ans) : Lf :=
  .and (J.potLf ρ q) (.or (.not (J.coherentLf ρ q))
    (Lf.conj ((J.readInsts ρ q).sublists.map (fun β =>
      Lf.imp (J.withinKLf ρ q β) (.and (J.slotConsLf ρ β) (J.ansIs ρ q β a))))))

/-- The supplied meaning leaves its contract at an instance essential at a member of the stratum. -/
def unfaithfulLf (ρ : Nat → Option Nat) (q : JQ) : Lf :=
  .and (J.potLf ρ q) (Lf.disj ((J.readInsts ρ q).map (fun p => .and (J.essLf ρ q p) (J.badLf p))))

def possibleB (q : JQ) (a : Ans) : Bool := J.refChoices.any (fun l => J.pres.sat (J.possibleLf (rhoOf l) q a))
def forcedB (q : JQ) (a : Ans) : Bool := J.refChoices.any (fun l => J.pres.sat (J.forcedLf (rhoOf l) q a))
def unfaithfulB (q : JQ) : Bool := J.refChoices.any (fun l => J.pres.sat (J.unfaithfulLf (rhoOf l) q))

/-! ### The three tests are exact -/

/-- At a member of the listed slot-free conditions: `a` is realized by a reading within the
contracts at the essential instances iff the member is coherent and some assignment within the
consistent contracts realizes it. -/
theorem possible_at (s : JSit) (q : JQ) (a : Ans) :
    (∃ σ, J.WithinEss s q σ ∧ J.ConsUnder s σ ∧ J.jAnsS s q σ = a) ↔
      J.Coherent s q ∧ ∃ σ, J.WithinK s q σ ∧ J.ConsUnder s σ ∧ J.jAnsS s q σ = a := by
  constructor
  · rintro ⟨σ, hw, hc, he⟩
    have hs := J.fillEss_sameOut s q σ
    exact ⟨J.coherent_of_within hw, _, J.fillEss_withinK hw, hs.1.mp hc, (hs.2 hc).symm.trans he⟩
  · rintro ⟨hco, σ, hw, hc, he⟩
    exact ⟨σ, J.withinEss_of_withinK hco hw, hc, he⟩

theorem forced_at (s : JSit) (q : JQ) (a : Ans) :
    (∀ σ, J.WithinEss s q σ → J.ConsUnder s σ ∧ J.jAnsS s q σ = a) ↔
      (¬ J.Coherent s q ∨ ∀ σ, J.WithinK s q σ → J.ConsUnder s σ ∧ J.jAnsS s q σ = a) := by
  constructor
  · intro h
    by_cases hco : J.Coherent s q
    · exact .inr (fun σ hw => h σ (J.withinEss_of_withinK hco hw))
    · exact .inl hco
  · rintro (hn | h) σ hw
    · exact absurd (J.coherent_of_within hw) hn
    · have hs := J.fillEss_sameOut s q σ
      obtain ⟨hc, he⟩ := h _ (J.fillEss_withinK hw)
      exact ⟨hs.1.mpr hc, (hs.2 (hs.1.mpr hc)).trans he⟩

theorem withinK_assign (ρ : Nat → Option Nat) (G : Comp) (v : Val) (q : JQ) (σ : String → List Nat → Prop) :
    J.WithinK ⟨ρ, G, v⟩ q σ ↔ J.WithinK ⟨ρ, G, v⟩ q (selσ (J.assignOf ρ q σ)) := by
  unfold WithinK
  constructor
  · intro h p hp lo hi hc hk
    rw [J.assignOf_agree ρ q σ hp]; exact h p hp lo hi hc hk
  · intro h p hp lo hi hc hk
    rw [← J.assignOf_agree ρ q σ hp]; exact h p hp lo hi hc hk

theorem possibleB_iff (hs : J.pres.struct = true) (q : JQ) (a : Ans) :
    J.possibleB q a = true ↔ (J.crSpace q).Possible a := by
  unfold possibleB Space.Possible
  rw [List.any_eq_true]
  constructor
  · rintro ⟨l, hl, h⟩
    rw [J.pres.sat_iff hs] at h
    obtain ⟨G, v, hG, hbl, hco, hd⟩ := h
    have hb := (J.base_iff (rhoOf l) G v).mpr ⟨J.rhoOf_dom hl, hG, hbl⟩
    rw [Lf.holds_disj] at hd
    obtain ⟨_, hmem, hc⟩ := hd
    obtain ⟨β, -, rfl⟩ := List.mem_map.mp hmem
    simp only [Lf.holds] at hc
    have hcons : J.ConsUnder ⟨rhoOf l, G, v⟩ (selσ β) :=
      (J.consUnder_iff_slotCons hb _).mpr ((J.slotConsLf_iff _ G v β).mp hc.2.1)
    refine ⟨⟨rhoOf l, G, v⟩, (J.potential_iff _).mpr ⟨hb, _, hcons⟩, ?_⟩
    exact (J.possible_at _ q a).mpr ⟨(J.coherentLf_iff _ G v q hb).mp hco, selσ β,
      (J.withinKLf_iff _ G v q β).mp hc.1, hcons, (J.ansIs_iff _ G v q β a).mp hc.2.2⟩
  · rintro ⟨⟨ρ, G, v⟩, hp, hx⟩
    have hb := J.potential_base hp
    obtain ⟨hco, σ, hw, hc, he⟩ := (J.possible_at _ q a).mp hx
    obtain ⟨hdom, hG, hbl⟩ := (J.base_iff ρ G v).mp hb
    obtain ⟨hl, hρ⟩ := J.rho_mem hdom
    refine ⟨_, hl, ?_⟩
    rw [hρ, J.pres.sat_iff hs]
    refine ⟨G, v, hG, hbl, (J.coherentLf_iff ρ G v q hb).mpr hco, ?_⟩
    rw [Lf.holds_disj]
    refine ⟨_, List.mem_map.mpr ⟨J.assignOf ρ q σ, J.assignOf_mem ρ q σ, rfl⟩, ?_⟩
    simp only [Lf.holds]
    exact ⟨(J.withinKLf_iff ρ G v q _).mpr ((J.withinK_assign ρ G v q σ).mp hw),
      (J.slotConsLf_iff ρ G v _).mpr ((J.cons_assign ρ G v q σ).mp ((J.consUnder_iff_slotCons hb σ).mp hc)),
      (J.ansIs_iff ρ G v q _ a).mpr ((J.ans_assign ρ G v q σ).symm.trans he)⟩

theorem forcedB_iff (hs : J.pres.struct = true) (q : JQ) (a : Ans) :
    J.forcedB q a = true ↔ (J.crSpace q).Forced a := by
  unfold forcedB Space.Forced
  rw [List.any_eq_true]
  constructor
  · rintro ⟨l, hl, h⟩
    rw [J.pres.sat_iff hs] at h
    obtain ⟨G, v, hG, hpl, hall⟩ := h
    have hp := (J.potential_iff_lf (rhoOf l) G v q).mpr ⟨J.rhoOf_dom hl, hG, hpl⟩
    have hb := J.potential_base hp
    refine ⟨⟨rhoOf l, G, v⟩, hp, (J.forced_at _ q a).mpr ?_⟩
    rcases hall with hn | hall
    · exact .inl (fun hco => hn ((J.coherentLf_iff _ G v q hb).mpr hco))
    · right
      intro σ hw
      rw [Lf.holds_conj] at hall
      have hi := hall _ (List.mem_map.mpr ⟨J.assignOf (rhoOf l) q σ, J.assignOf_mem _ q σ, rfl⟩)
      rw [Lf.holds_imp] at hi
      have hk := hi ((J.withinKLf_iff _ G v q _).mpr ((J.withinK_assign _ G v q σ).mp hw))
      simp only [Lf.holds] at hk
      exact ⟨(J.consUnder_iff_slotCons hb σ).mpr
          ((J.cons_assign _ G v q σ).mpr ((J.slotConsLf_iff _ G v _).mp hk.1)),
        (J.ans_assign _ G v q σ).trans ((J.ansIs_iff _ G v q _ a).mp hk.2)⟩
  · rintro ⟨⟨ρ, G, v⟩, hp, hf⟩
    have hb := J.potential_base hp
    obtain ⟨hdom, hG, hpl⟩ := (J.potential_iff_lf ρ G v q).mp hp
    obtain ⟨hl, hρ⟩ := J.rho_mem hdom
    refine ⟨_, hl, ?_⟩
    rw [hρ, J.pres.sat_iff hs]
    refine ⟨G, v, hG, hpl, ?_⟩
    rcases (J.forced_at _ q a).mp hf with hn | hf
    · exact .inl (fun hco => hn ((J.coherentLf_iff ρ G v q hb).mp hco))
    · right
      rw [Lf.holds_conj]
      intro x hx
      obtain ⟨β, -, rfl⟩ := List.mem_map.mp hx
      rw [Lf.holds_imp]
      intro hw
      obtain ⟨hc, he⟩ := hf (selσ β) ((J.withinKLf_iff ρ G v q β).mp hw)
      simp only [Lf.holds]
      exact ⟨(J.slotConsLf_iff ρ G v β).mpr ((J.consUnder_iff_slotCons hb _).mp hc),
        (J.ansIs_iff ρ G v q β a).mpr he⟩

theorem unfaithfulB_iff (hs : J.pres.struct = true) (q : JQ) :
    J.unfaithfulB q = true ↔ ¬ J.SuppliedRelative q := by
  unfold unfaithfulB SuppliedRelative Space.Relative
  rw [List.any_eq_true]
  constructor
  · rintro ⟨l, hl, h⟩ hrel
    rw [J.pres.sat_iff hs] at h
    obtain ⟨G, v, hG, hpl, hd⟩ := h
    have hp := (J.potential_iff_lf (rhoOf l) G v q).mpr ⟨J.rhoOf_dom hl, hG, hpl⟩
    have hb := J.potential_base hp
    simp only [Lf.holds_disj, List.mem_map] at hd
    obtain ⟨_, ⟨p, hpR, rfl⟩, he, hbad⟩ := hd
    have hbad' := (J.badLf_list_iff (rhoOf l) G v [p]).mp (by simpa [Lf.disj, Lf.holds] using hbad)
    obtain ⟨p', hp', lo, hi, hc, hn⟩ := hbad'
    simp only [List.mem_singleton] at hp'
    subst hp'
    exact hn (hrel ⟨rhoOf l, G, v⟩ hp p' ((J.essLf_iff _ G v q p' hb).mp he) lo hi hc)
  · intro hn
    simp only [not_forall] at hn
    obtain ⟨⟨ρ, G, v⟩, hp, hw⟩ := hn
    have hb := J.potential_base hp
    obtain ⟨hdom, hG, hpl⟩ := (J.potential_iff_lf ρ G v q).mp hp
    obtain ⟨hl, hρ⟩ := J.rho_mem hdom
    refine ⟨_, hl, ?_⟩
    rw [hρ, J.pres.sat_iff hs]
    refine ⟨G, v, hG, hpl, ?_⟩
    simp only [crSpace, WithinEss, not_forall] at hw
    obtain ⟨p, he, lo, hi, hc, hn⟩ := hw
    simp only [Lf.holds_disj, List.mem_map]
    refine ⟨_, ⟨p, J.essential_mem he, rfl⟩, (J.essLf_iff ρ G v q p hb).mpr he, ?_⟩
    have := (J.badLf_list_iff ρ G v [p]).mpr ⟨p, List.mem_singleton_self _, lo, hi, hc, hn⟩
    simpa [Lf.disj, Lf.holds] using this

/-! ## The instances a question needs

A slot instance is **needed** by `q` when it is essential at some member of the potential-admission
stratum (`Needed`).  Being needed is read off the meaning of the question and of the constraints,
under every reading of the slots; it consults no supplied meaning and no contract (`needed_supply`).
The supplies a joint question requires are those of its needed instances: a meaning that
instantiates, a contract that instantiates, and type content for every membership these read
(`NeededSupplied`).  An instance that is merely written — in a tautology, a repeated conjunct, any
equivalent presentation — is not needed, and its supply is never requested. -/

/-- **A needed instance**: essential at some member of the potential-admission stratum. -/
def Needed (q : JQ) (p : String × List Nat) : Prop := ∃ s, J.Potential s ∧ J.Essential s q p

/-- The instances read, under some reference assignment, that are essential at a member of the
stratum at which the formula `x p` holds. -/
def essWhere (q : JQ) (x : String × List Nat → Lf) : List (String × List Nat) :=
  (J.refChoices.flatMap (fun l => (J.readInsts (rhoOf l) q).filter
    (fun p => J.pres.sat (.and (J.potLf (rhoOf l) q) (.and (J.essLf (rhoOf l) q p) (x p)))))).dedup

theorem mem_essWhere (hs : J.pres.struct = true) (q : JQ) (x : String × List Nat → Lf)
    (p : String × List Nat) :
    p ∈ J.essWhere q x ↔ ∃ s, J.Potential s ∧ J.Essential s q p ∧ (x p).holds J.pres s.G s.v := by
  unfold essWhere
  simp only [List.mem_dedup, List.mem_flatMap, List.mem_filter]
  constructor
  · rintro ⟨l, hl, -, hsat⟩
    rw [J.pres.sat_iff hs] at hsat
    obtain ⟨G, v, hG, hpl, he, hx⟩ := hsat
    have hp := (J.potential_iff_lf (rhoOf l) G v q).mpr ⟨J.rhoOf_dom hl, hG, hpl⟩
    exact ⟨⟨rhoOf l, G, v⟩, hp, (J.essLf_iff _ G v q p (J.potential_base hp)).mp he, hx⟩
  · rintro ⟨⟨ρ, G, v⟩, hp, he, hx⟩
    obtain ⟨hdom, hG, hpl⟩ := (J.potential_iff_lf ρ G v q).mp hp
    obtain ⟨hl, hρ⟩ := J.rho_mem hdom
    refine ⟨_, hl, ?_, ?_⟩
    · rw [hρ]; exact J.essential_mem he
    · rw [hρ, J.pres.sat_iff hs]
      exact ⟨G, v, hG, hpl, (J.essLf_iff ρ G v q p (J.potential_base hp)).mpr he, hx⟩

/-- An instance listed by `essWhere` is read under a reference assignment from the candidate lists. -/
theorem essWhere_read {q : JQ} {x : String × List Nat → Lf} {p : String × List Nat}
    (h : p ∈ J.essWhere q x) :
    ∃ l ∈ J.refChoices, ∃ φ ∈ q.pre :: q.body :: J.constraints, p ∈ instsF (rhoOf l) φ := by
  unfold essWhere at h
  simp only [List.mem_dedup, List.mem_flatMap, List.mem_filter] at h
  obtain ⟨l, hl, hp, -⟩ := h
  unfold readInsts at hp
  obtain ⟨φ, hφ, hp⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hp)
  exact ⟨l, hl, φ, hφ, hp⟩

/-- **The needed instances**, computed. -/
def neededInsts (q : JQ) : List (String × List Nat) := J.essWhere q (fun _ => .tt)

theorem mem_neededInsts (hs : J.pres.struct = true) (q : JQ) (p : String × List Nat) :
    p ∈ J.neededInsts q ↔ J.Needed q p := by
  rw [neededInsts, J.mem_essWhere hs]
  simp [Needed, Lf.holds]

theorem jAnsS_input {J' : JInput} (hj : ∀ s σ φ, J'.jholdsS s σ φ ↔ J.jholdsS s σ φ) (s : JSit) (q : JQ)
    (σ : String → List Nat → Prop) : J'.jAnsS s q σ = J.jAnsS s q σ := by
  unfold jAnsS
  have e1 := hj s σ q.pre
  have e2 := hj s σ q.body
  by_cases h1 : J.jholdsS s σ q.pre
  · rw [ite_eq_left (e1.mpr h1), ite_eq_left h1]
    by_cases h2 : J.jholdsS s σ q.body
    · rw [ite_eq_left (e2.mpr h2), ite_eq_left h2]
    · rw [ite_eq_right (fun h => h2 (e2.mp h)), ite_eq_right h2]
  · rw [ite_eq_right (fun h => h1 (e1.mp h)), ite_eq_right h1]

/-- **Being needed consults no supply**: it does not depend on the supplied meanings or contracts. -/
theorem needed_supply (ms : List Meaning) (ks : List Contract) (q : JQ) (p : String × List Nat) :
    ({ J with meanings := ms, contracts := ks } : JInput).Needed q p ↔ J.Needed q p := by
  let J' : JInput := { J with meanings := ms, contracts := ks }
  have hj : ∀ s σ φ, J'.jholdsS s σ φ ↔ J.jholdsS s σ φ :=
    fun s σ φ => J.jholdsS_congr (J' := J') rfl rfl s σ φ
  have hcons : ∀ s σ, J'.ConsUnder s σ ↔ J.ConsUnder s σ :=
    fun s σ => ⟨fun h c hc => (hj s σ c).mp (h c hc), fun h c hc => (hj s σ c).mpr (h c hc)⟩
  have hess : ∀ s, J'.Essential s q p ↔ J.Essential s q p := by
    intro s
    unfold Essential SameOut
    simp only [hcons, J.jAnsS_input hj]
  show (∃ s, J'.Potential s ∧ J'.Essential s q p) ↔ ∃ s, J.Potential s ∧ J.Essential s q p
  constructor
  · rintro ⟨s, h1, h2⟩; exact ⟨s, (J.potential_supply ms ks s).mp h1, (hess s).mp h2⟩
  · rintro ⟨s, h1, h2⟩; exact ⟨s, (J.potential_supply ms ks s).mpr h1, (hess s).mpr h2⟩

/-- The meaning item a needed instance lacks: no meaning for its slot, or one that does not
instantiate at its arguments. -/
def meaningNeed (p : String × List Nat) : Option JNeed :=
  if (J.meaningOf p.1).isNone then some (JNeed.meaning p.1)
  else if (J.slotLf p.1 p.2).isNone then some (JNeed.meaningAt p.1 p.2) else none

theorem meaningNeed_eq_none (p : String × List Nat) :
    J.meaningNeed p = none ↔ (J.slotLf p.1 p.2).isSome = true := by
  unfold meaningNeed slotLf
  cases J.meaningOf p.1 <;> simp [Option.ne_none_iff_isSome]

/-- **The meanings the needed instances lack.** -/
def neededMeanings (q : JQ) : List JNeed := ((J.neededInsts q).filterMap J.meaningNeed).dedup

theorem neededMeanings_nil_iff (q : JQ) :
    J.neededMeanings q = [] ↔ ∀ p ∈ J.neededInsts q, (J.slotLf p.1 p.2).isSome = true := by
  simp only [neededMeanings, List.dedup_eq_nil, List.filterMap_eq_nil_iff, J.meaningNeed_eq_none]

/-- **The slots of needed instances without a contract.** -/
def neededUncontracted (q : JQ) : List String :=
  ((J.neededInsts q).map Prod.fst).dedup.filter (fun n => (J.contractOf n).isNone)

/-- **The needed instances at which no contract instantiates.** -/
def neededUnusable (q : JQ) : List (String × List Nat) :=
  (J.neededInsts q).filter (fun p => (J.contractLf p.1 p.2).isNone)

/-- The memberships the supplied meaning and the contract of a needed instance read. -/
def neededMemAtoms (q : JQ) : List (Nat × String) :=
  (J.neededInsts q).flatMap (fun p =>
    ((J.slotLf p.1 p.2).map Lf.memOf).getD [] ++
      ((J.contractLf p.1 p.2).map (fun b => (Lf.and b.1 b.2).memOf)).getD [])

/-- **The type content the needed instances lack**, named as `needs` names it. -/
def neededTypeContent (q : JQ) : List JNeed :=
  let base := (J.neededMemAtoms q).filterMap (fun p =>
    if J.hasEntry p.1 p.2 then none else some (J.missingEntry p.1 p.2))
  (base ++ base.flatMap J.supNeed).dedup

theorem neededTypeContent_nil_iff (q : JQ) :
    J.neededTypeContent q = [] ↔ ∀ m ∈ J.neededMemAtoms q, J.hasEntry m.1 m.2 = true := by
  constructor
  · intro h m hm
    unfold neededTypeContent at h
    simp only [List.dedup_eq_nil, List.append_eq_nil_iff, List.filterMap_eq_nil_iff] at h
    have := h.1 m hm
    cases e : J.hasEntry m.1 m.2 <;> simp_all
  · intro h
    have hbase : (J.neededMemAtoms q).filterMap (fun p =>
        if J.hasEntry p.1 p.2 then none else some (J.missingEntry p.1 p.2)) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro m hm; simp [h m hm]
    simp only [neededTypeContent, hbase, List.flatMap_nil, List.append_nil]; rfl

/-- A need that names a domain-slot meaning. -/
def JNeed.isSlotMeaning : JNeed → Bool
  | .meaning _ => true
  | .meaningAt _ _ => true
  | _ => false

/-- **The needs that come from no domain slot**: the type content, role bindings and typing entries
that the question, the constraints, the reports and the supplied type content read, named as
`needs` names them, with the slot meanings set aside.  They are judged as written. -/
def nonSlotNeeds (q : JQ) : List JNeed :=
  (({ J with meanings := [], contracts := [] } : JInput).needs q).filter (fun n => !n.isSlotMeaning)

/-- The needs that come from no slot consult no supplied meaning and no contract. -/
theorem nonSlotNeeds_supply (ms : List Meaning) (ks : List Contract) (q : JQ) :
    ({ J with meanings := ms, contracts := ks } : JInput).nonSlotNeeds q = J.nonSlotNeeds q := rfl

/-- **The supplies a joint question needs**, the gate of `slotAdequacy`: well-formed declarations
and question; every need that comes from no domain slot; and, at every needed instance, a meaning
and a contract that instantiate and type content for every membership they read. -/
structure NeededSupplied (q : JQ) : Prop where
  wf : J.wf = true
  qok : J.qOK q = true
  nonSlot : J.nonSlotNeeds q = []
  meanings : J.neededMeanings q = []
  contracts : J.neededUncontracted q = []
  usable : J.neededUnusable q = []
  types : J.neededTypeContent q = []

/-! ### The written supply implies the needed supply -/

theorem _root_.Form.Lf.mem_atoms_conj {a : Atom} :
    ∀ ls : List Lf, a ∈ (Lf.conj ls).atoms ↔ ∃ φ ∈ ls, a ∈ φ.atoms
  | [] => by simp [Lf.conj, Lf.atoms]
  | φ :: ls => by simp [Lf.conj, Lf.atoms, Lf.mem_atoms_conj ls]

/-- The translation of a formula reads the translation of each slot instance it reads. -/
theorem atoms_trF_slot (ρ : Nat → Option Nat) (sl : String → List Nat → Lf) :
    ∀ (φ : JF) {p : String × List Nat}, p ∈ instsF ρ φ → ∀ a ∈ (sl p.1 p.2).atoms,
      a ∈ (J.trF ρ sl φ).atoms
  | .slot n Ds, p, hp, a, ha => by
    unfold instsF at hp
    simp only [JF.slotOccs, List.filterMap_cons, List.filterMap_nil] at hp
    cases e : Ds.mapM ρ with
    | none => simp [e] at hp
    | some args =>
      simp only [e, Option.map_some, List.mem_singleton] at hp
      subst hp
      simp only [trF, e]; exact ha
  | .not φ, p, hp, a, ha => by
    rw [instsF_not] at hp; simp only [trF, Lf.atoms]; exact atoms_trF_slot ρ sl φ hp a ha
  | .and φ ψ, p, hp, a, ha => by
    rw [instsF_and, List.mem_append] at hp
    simp only [trF, Lf.atoms, List.mem_append]
    rcases hp with hp | hp
    · exact .inl (atoms_trF_slot ρ sl φ hp a ha)
    · exact .inr (atoms_trF_slot ρ sl ψ hp a ha)
  | .or φ ψ, p, hp, a, ha => by
    rw [instsF_or, List.mem_append] at hp
    simp only [trF, Lf.atoms, List.mem_append]
    rcases hp with hp | hp
    · exact .inl (atoms_trF_slot ρ sl φ hp a ha)
    · exact .inr (atoms_trF_slot ρ sl ψ hp a ha)
  | .tt, _, hp, _, _ => by simp [instsF, JF.slotOccs] at hp
  | .ff, _, hp, _, _ => by simp [instsF, JF.slotOccs] at hp
  | .denotes _, _, hp, _, _ => by simp [instsF, JF.slotOccs] at hp
  | .refIs _ _, _, hp, _, _ => by simp [instsF, JF.slotOccs] at hp
  | .coref _ _, _, hp, _, _ => by simp [instsF, JF.slotOccs] at hp
  | .attrIs _ _ _, _, hp, _, _ => by simp [instsF, JF.slotOccs] at hp
  | .route _ _ _, _, hp, _, _ => by simp [instsF, JF.slotOccs] at hp
  | .exists_ _, _, hp, _, _ => by simp [instsF, JF.slotOccs] at hp
  | .member _ _, _, hp, _, _ => by simp [instsF, JF.slotOccs] at hp
  | .role _ _ _, _, hp, _, _ => by simp [instsF, JF.slotOccs] at hp
  | .disputes _ _ _, _, hp, _, _ => by simp [instsF, JF.slotOccs] at hp

/-- With every slot read `ff`, the translation reads no atom the supplied translation does not read. -/
theorem atoms_trF_ff (ρ : Nat → Option Nat) (sl : String → List Nat → Lf) :
    ∀ (φ : JF) (a : Atom), a ∈ (J.trF ρ (fun _ _ => Lf.ff) φ).atoms → a ∈ (J.trF ρ sl φ).atoms
  | .slot n Ds, a, h => by
    simp only [trF] at h
    split at h <;> simp [Lf.atoms] at h
  | .not φ, a, h => by
    simp only [trF, Lf.atoms] at h ⊢; exact atoms_trF_ff ρ sl φ a h
  | .and φ ψ, a, h => by
    simp only [trF, Lf.atoms, List.mem_append] at h ⊢
    exact h.imp (atoms_trF_ff ρ sl φ a) (atoms_trF_ff ρ sl ψ a)
  | .or φ ψ, a, h => by
    simp only [trF, Lf.atoms, List.mem_append] at h ⊢
    exact h.imp (atoms_trF_ff ρ sl φ a) (atoms_trF_ff ρ sl ψ a)
  | .tt, _, h => h
  | .ff, _, h => h
  | .denotes _, _, h => h
  | .refIs _ _, _, h => h
  | .coref _ _, _, h => h
  | .attrIs _ _ _, _, h => h
  | .route _ _ _, _, h => h
  | .exists_ _, _, h => h
  | .member _ _, _, h => h
  | .role _ _ _, _, h => h
  | .disputes _ _ _, _, h => h

/-- Without supplied meanings or contracts the translation is the translation of the input. -/
theorem trF_noMeanings (ρ : Nat → Option Nat) (sl : String → List Nat → Lf) :
    ∀ φ : JF, ({ J with meanings := [], contracts := [] } : JInput).trF ρ sl φ = J.trF ρ sl φ
  | .not φ => by simp only [trF, trF_noMeanings ρ sl φ]
  | .and φ ψ => by simp only [trF, trF_noMeanings ρ sl φ, trF_noMeanings ρ sl ψ]
  | .or φ ψ => by simp only [trF, trF_noMeanings ρ sl φ, trF_noMeanings ρ sl ψ]
  | .tt => rfl
  | .ff => rfl
  | .denotes _ => rfl
  | .refIs _ _ => rfl
  | .coref _ _ => rfl
  | .attrIs _ _ _ => rfl
  | .route _ _ _ => rfl
  | .exists_ _ => rfl
  | .member _ _ => rfl
  | .slot _ _ => rfl
  | .role _ _ _ => rfl
  | .disputes _ _ _ => rfl

theorem slotSupplied_noMeanings :
    ({ J with meanings := [], contracts := [] } : JInput).slotSupplied = fun _ _ => Lf.ff := by
  funext n args; simp [slotSupplied, slotLf, meaningOf]

/-- Without supplied meanings the engine reads no membership the engine does not read. -/
theorem memAtoms_noMeanings {q : JQ} {x : Nat × String}
    (hx : x ∈ ({ J with meanings := [], contracts := [] } : JInput).memAtoms q) : x ∈ J.memAtoms q := by
  unfold memAtoms at hx ⊢
  obtain ⟨l, hl, hx⟩ := List.mem_flatMap.mp hx
  refine List.mem_flatMap.mpr ⟨l, hl, ?_⟩
  rw [Lf.mem_memOf] at hx ⊢
  have ht : ∀ φ a, a ∈ (({ J with meanings := [], contracts := [] } : JInput).trF (rhoOf l)
      ({ J with meanings := [], contracts := [] } : JInput).slotSupplied φ).atoms → a ∈ (J.trF (rhoOf l) J.slotSupplied φ).atoms := by
    intro φ a ha
    rw [J.slotSupplied_noMeanings, J.trF_noMeanings] at ha
    exact J.atoms_trF_ff _ _ φ a ha
  simp only [engineLf, consLf, Lf.atoms, List.mem_append] at hx ⊢
  rcases hx with hx | hx | hx
  · left
    rw [Lf.mem_atoms_conj] at hx ⊢
    obtain ⟨φ, hφ, ha⟩ := hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl
    · exact ⟨J.existLf (rhoOf l), by simp, ha⟩
    · exact ⟨Lf.conj (J.reports.map (J.reportLf (rhoOf l))), by simp, ha⟩
    · rw [Lf.mem_atoms_conj] at ha
      obtain ⟨ψ, hψ, ha⟩ := ha
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hψ
      exact ⟨Lf.conj (J.constraints.map (J.trF (rhoOf l) J.slotSupplied)), by simp,
        (Lf.mem_atoms_conj _).mpr ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, ht c _ ha⟩⟩
    · exact ⟨J.typingLf, by simp, ha⟩
  · exact .inr (.inl (ht _ _ hx))
  · exact .inr (.inr (ht _ _ hx))

/-- **The needs that come from no slot are needs**: every item `nonSlotNeeds` names, `needs` names. -/
theorem needsBase_noMeanings {q : JQ} {m : JNeed}
    (hm : m ∈ ({ J with meanings := [], contracts := [] } : JInput).needsBase q) (hs : m.isSlotMeaning = false) :
    m ∈ J.needsBase q := by
  unfold needsBase at hm ⊢
  simp only [List.mem_append] at hm ⊢
  rcases hm with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8
  · obtain ⟨n, -, rfl⟩ := List.mem_map.mp h1
    simp [JNeed.isSlotMeaning] at hs
  · simp [meaningOf] at h2
  · exact .inl (.inl (.inl (.inl (.inl (.inr h3)))))
  · exact .inl (.inl (.inl (.inl (.inr h4))))
  · refine .inl (.inl (.inl (.inr ?_)))
    obtain ⟨x, hx, he⟩ := List.mem_filterMap.mp h5
    exact List.mem_filterMap.mpr ⟨x, J.memAtoms_noMeanings hx, he⟩
  · exact .inl (.inl (.inr h6))
  · exact .inl (.inr h7)
  · exact .inr h8

theorem nonSlotNeeds_sub {q : JQ} {m : JNeed} (h : m ∈ J.nonSlotNeeds q) : m ∈ J.needs q := by
  unfold nonSlotNeeds at h
  obtain ⟨h, hs⟩ := List.mem_filter.mp h
  simp only [Bool.not_eq_true'] at hs
  unfold needs at h ⊢
  rw [List.mem_dedup, List.mem_append] at h ⊢
  rcases h with h | h
  · exact .inl (J.needsBase_noMeanings h hs)
  · obtain ⟨m', hm', hsm⟩ := List.mem_flatMap.mp h
    have hs' : m'.isSlotMeaning = false := by
      cases m' <;> simp_all [JNeed.isSlotMeaning, supNeed]
    exact .inr (List.mem_flatMap.mpr ⟨m', J.needsBase_noMeanings hm' hs', hsm⟩)

/-- **The written supply implies the needed supply**: an input that supplies every slot it
mentions supplies every slot it needs.  The needed gate is never stricter. -/
theorem neededSupplied_of_supplied {q : JQ} (h : J.Supplied q) : J.NeededSupplied q := by
  have hn := J.needs_nil h.needs
  refine ⟨h.wf, h.qok, ?_, ?_, ?_, ?_, ?_⟩
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro m hm
    have := J.nonSlotNeeds_sub hm
    rw [h.needs] at this; cases this
  · rw [neededMeanings_nil_iff]
    intro p hp
    obtain ⟨l, hl, φ, hφ, hpi⟩ := J.essWhere_read hp
    obtain ⟨ψ, hψ⟩ := J.needs_nil_slot h.needs (J.rhoOf_dom hl) hφ hpi
    simp [hψ]
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro n hn'
    simp only [neededUncontracted, List.mem_filter, List.mem_dedup, List.mem_map,
      Option.isNone_iff_eq_none] at hn'
    obtain ⟨⟨p, hp, rfl⟩, hc⟩ := hn'
    obtain ⟨l, hl, φ, hφ, hpi⟩ := J.essWhere_read hp
    have hall : p.1 ∈ J.allSlots q := by
      simp only [allSlots, List.mem_dedup, List.mem_flatMap]
      exact ⟨φ, hφ, instsF_slots hpi⟩
    have := h.contracts
    have hmem : p.1 ∈ J.uncontracted q := by
      simp only [uncontracted, List.mem_filter, hall, true_and, hc, Option.isNone_none]
    rw [this] at hmem; cases hmem
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨hp, hc⟩ := List.mem_filter.mp hp
    obtain ⟨l, hl, φ, hφ, hpi⟩ := J.essWhere_read hp
    have hmem : p ∈ J.unusableAll q := by
      simp only [unusableAll, List.mem_dedup, List.mem_flatMap, List.mem_filter]
      exact ⟨l, hl, J.instsF_sub_read hφ hpi, hc⟩
    rw [h.usable] at hmem; cases hmem
  · rw [neededTypeContent_nil_iff]
    intro m hm
    simp only [neededMemAtoms, List.mem_flatMap, List.mem_append] at hm
    obtain ⟨p, hp, hm⟩ := hm
    obtain ⟨l, hl, φ, hφ, hpi⟩ := J.essWhere_read hp
    rcases hm with hm | hm
    · cases hψ : J.slotLf p.1 p.2 with
      | none => simp [hψ] at hm
      | some ψ =>
        simp only [hψ, Option.map_some, Option.getD_some] at hm
        refine J.needs_nil_mem h.needs hl (b := m.1) (t := m.2) ?_
        have ha : Atom.mem m.1 m.2 ∈ (J.slotSupplied p.1 p.2).atoms := by
          simp only [slotSupplied, hψ, Option.getD_some]; exact Lf.mem_memOf.mp hm
        have := J.atoms_trF_slot (rhoOf l) J.slotSupplied φ hpi _ ha
        simp only [engineLf, Lf.atoms, List.mem_append]
        rcases List.mem_cons.mp hφ with rfl | hφ
        · exact .inr (.inl this)
        rcases List.mem_cons.mp hφ with rfl | hφ
        · exact .inr (.inr this)
        · refine .inl ?_
          unfold consLf
          rw [Lf.mem_atoms_conj]
          refine ⟨Lf.conj (J.constraints.map (J.trF (rhoOf l) J.slotSupplied)), by simp, ?_⟩
          rw [Lf.mem_atoms_conj]
          exact ⟨_, List.mem_map.mpr ⟨φ, hφ, rfl⟩, this⟩
    · cases hk : J.contractLf p.1 p.2 with
      | none => simp [hk] at hm
      | some b =>
        obtain ⟨lo, hi⟩ := b
        simp only [hk, Option.map_some, Option.getD_some] at hm
        have hk' := h.contractNeeds
        unfold contractNeedsAll at hk'
        simp only [List.dedup_eq_nil, List.append_eq_nil_iff, List.filterMap_eq_nil_iff] at hk'
        have hmem : m ∈ J.contractMemAll q := by
          unfold contractMemAll
          exact List.mem_flatMap.mpr ⟨l, hl, List.mem_flatMap.mpr ⟨p, J.instsF_sub_read hφ hpi,
            by rw [hk]; exact hm⟩⟩
        have := hk'.1 m hmem
        cases e : J.hasEntry m.1 m.2 <;> simp_all

/-! ### Supplies off the needed instances are immaterial -/

/-- **Readings that agree at the essential instances of every member give one answer field.** -/
theorem field_congr_essential {q : JQ} {M M' : JSit → String → List Nat → Prop}
    (h : ∀ s, J.Potential s → ∀ p, J.Essential s q p → (M s p.1 p.2 ↔ M' s p.1 p.2)) :
    (J.crSpace q).field M = (J.crSpace q).field M' := by
  ext a
  rw [Space.field_mem_iff, Space.field_mem_iff]
  have key : ∀ s, J.Potential s → J.SameOut s q (M s) (M' s) := fun s hs =>
    J.sameOut_of_agree_essential (h s hs)
  constructor
  · rintro ⟨s, hb, hc, he⟩
    exact ⟨s, hb, (key s hb).1.mp hc, ((key s hb).2 hc).symm.trans he⟩
  · rintro ⟨s, hb, hc, he⟩
    exact ⟨s, hb, (key s hb).1.mpr hc, ((key s hb).2 ((key s hb).1.mpr hc)).trans he⟩

/-- **The supplies matter only at the needed instances.**  Two inputs that differ only in their
supplied meanings and contracts, and agree at every needed instance on the instantiated meaning and
contract, have reading spaces that agree on the stratum, the same supplied verdict, the same
faithfulness and the same adequate verdicts. -/
theorem supply_congr (q : JQ) (ms : List Meaning) (ks : List Contract)
    (hm : ∀ p, J.Needed q p →
      ({ J with meanings := ms, contracts := ks } : JInput).slotLf p.1 p.2 = J.slotLf p.1 p.2)
    (hk : ∀ p, J.Needed q p →
      ({ J with meanings := ms, contracts := ks } : JInput).contractLf p.1 p.2 = J.contractLf p.1 p.2) :
    (({ J with meanings := ms, contracts := ks } : JInput).crSpace q).AgreeOn (J.crSpace q) ∧
    ({ J with meanings := ms, contracts := ks } : JInput).jVerdict q = J.jVerdict q ∧
    (({ J with meanings := ms, contracts := ks } : JInput).SuppliedRelative q ↔ J.SuppliedRelative q) ∧
    ∀ v, ({ J with meanings := ms, contracts := ks } : JInput).CRAdequate q v ↔ J.CRAdequate q v := by
  let J' : JInput := { J with meanings := ms, contracts := ks }
  have hj : ∀ s σ φ, J'.jholdsS s σ φ ↔ J.jholdsS s σ φ :=
    fun s σ φ => J.jholdsS_congr (J' := J') rfl rfl s σ φ
  have hcons : ∀ s σ, J'.ConsUnder s σ ↔ J.ConsUnder s σ :=
    fun s σ => ⟨fun h c hc => (hj s σ c).mp (h c hc), fun h c hc => (hj s σ c).mpr (h c hc)⟩
  have hess : ∀ s p, J'.Essential s q p ↔ J.Essential s q p := by
    intro s p
    unfold Essential SameOut
    simp only [hcons, J.jAnsS_input hj]
  have hpot : ∀ s, J'.Potential s ↔ J.Potential s := fun s => J.potential_supply ms ks s
  have hagree : (J'.crSpace q).AgreeOn (J.crSpace q) := by
    refine ⟨hpot, fun s hs σ => ?_, fun s _ σ => hcons s σ, fun s _ σ => J.jAnsS_input hj s q σ⟩
    show J'.WithinEss s q σ ↔ J.WithinEss s q σ
    have hs' : J.Potential s := (hpot s).mp hs
    unfold WithinEss
    constructor
    · intro hw p he lo hi hc
      exact hw p ((hess s p).mpr he) lo hi ((hk p ⟨s, hs', he⟩).trans hc)
    · intro hw p he lo hi hc
      exact hw p ((hess s p).mp he) lo hi ((hk p ⟨s, hs', (hess s p).mp he⟩).symm.trans hc)
  have hsem : ∀ s p, J.Potential s → J.Essential s q p → (J'.slotSem s p.1 p.2 ↔ J.slotSem s p.1 p.2) := by
    intro s p hs he
    unfold slotSem
    rw [hm p ⟨s, hs, he⟩]
  have hfield : (J.crSpace q).field J'.slotSem = (J.crSpace q).field J.slotSem :=
    J.field_congr_essential (fun s hs p he => hsem s p hs he)
  refine ⟨hagree, ?_, ?_, fun v => ?_⟩
  · rw [J'.jVerdict_eq, J.jVerdict_eq, hagree.verdict_eq]
    unfold Space.verdict; rw [hfield]
  · unfold SuppliedRelative
    rw [hagree.relative_iff]
    constructor
    · intro hr s hs p he lo hi hc
      have := hr s hs p he lo hi hc
      exact ⟨fun hl => (hsem s p hs he).mp (this.1 hl), fun hx => this.2 ((hsem s p hs he).mpr hx)⟩
    · intro hr s hs p he lo hi hc
      have := hr s hs p he lo hi hc
      exact ⟨fun hl => (hsem s p hs he).mpr (this.1 hl), fun hx => this.2 ((hsem s p hs he).mp hx)⟩
  · unfold CRAdequate
    constructor
    · intro h M hM; rw [← hagree.verdict_eq]; exact h M ((hagree.relative_iff M).mpr hM)
    · intro h M hM; rw [hagree.verdict_eq]; exact h M ((hagree.relative_iff M).mp hM)

/-! ### Where the latitude lies -/

/-- The needed instances whose contract leaves the reading open at a member where they are
essential. -/
def openInsts (q : JQ) : List (String × List Nat) := J.essWhere q J.openLf

theorem mem_openInsts (hs : J.pres.struct = true) (q : JQ) (p : String × List Nat) :
    p ∈ J.openInsts q ↔ ∃ s, J.Potential s ∧ J.Essential s q p ∧ J.OpenAt s p := by
  rw [openInsts, J.mem_essWhere hs]
  constructor
  · rintro ⟨s, h1, h2, h3⟩; exact ⟨s, h1, h2, (J.openLf_holds s p).mp h3⟩
  · rintro ⟨s, h1, h2, h3⟩; exact ⟨s, h1, h2, (J.openLf_holds s p).mpr h3⟩

/-- **Where the latitude lies**: two completion-relative readings that agree at the open needed
instances, at every member of the stratum, give the question one answer field.  At an essential
instance whose contract settles the reading — the lower bound holds, or the upper bound fails — every
relative reading takes the same value. -/
theorem field_congr_open (hs : J.pres.struct = true) {q : JQ} {M M' : JSit → String → List Nat → Prop}
    (hM : (J.crSpace q).Relative M) (hM' : (J.crSpace q).Relative M')
    (h : ∀ s, J.Potential s → ∀ p ∈ J.openInsts q, (M s p.1 p.2 ↔ M' s p.1 p.2)) :
    (J.crSpace q).field M = (J.crSpace q).field M' := by
  refine J.field_congr_essential (fun s hp p he => ?_)
  cases hc : J.contractLf p.1 p.2 with
  | none =>
    exact h s hp p ((J.mem_openInsts hs q p).mpr ⟨s, hp, he, fun lo hi e => by rw [hc] at e; cases e⟩)
  | some lh =>
    obtain ⟨lo, hi⟩ := lh
    have w := hM s hp p he lo hi hc
    have w' := hM' s hp p he lo hi hc
    by_cases hl : lo.holds J.pres s.G s.v
    · exact ⟨fun _ => w'.1 hl, fun _ => w.1 hl⟩
    · by_cases hh : hi.holds J.pres s.G s.v
      · refine h s hp p ((J.mem_openInsts hs q p).mpr ⟨s, hp, he, fun lo' hi' e => ?_⟩)
        rw [hc] at e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
        exact ⟨hl, hh⟩
      · exact ⟨fun hx => absurd (w.2 hx) hh, fun hx => absurd (w'.2 hx) hh⟩

/-- Without open needed instances, completion-relative invariance holds. -/
theorem invariant_of_openInsts_nil (hs : J.pres.struct = true) {q : JQ} (h : J.openInsts q = []) :
    J.CRInvariant q := fun M M' hM hM' =>
  J.field_congr_open hs hM hM' (fun s _ p hp => by rw [h] at hp; cases hp)

/-- **The listed latitude**: two relative readings of the listed stratum that agree at its open
instances give one answer field. -/
theorem listed_field_congr_open (hs : J.pres.struct = true) {q : JQ} {M M' : JSit → String → List Nat → Prop}
    (hM : (J.listedSpace q).Relative M) (hM' : (J.listedSpace q).Relative M')
    (h : ∀ s, J.Base s → ∀ p ∈ J.listedOpenInsts q, (M s p.1 p.2 ↔ M' s p.1 p.2)) :
    (J.listedSpace q).field M = (J.listedSpace q).field M' := by
  have agree : ∀ s, J.Base s → ∀ p ∈ J.readInsts s.ref q, (M s p.1 p.2 ↔ M' s p.1 p.2) := by
    intro s hb p hp
    have hopen : J.OpenAt s p → (M s p.1 p.2 ↔ M' s p.1 p.2) := fun ho =>
      h s hb p ((J.mem_listedWhere hs q J.openLf p).mpr ⟨s, hb, hp, (J.openLf_holds s p).mpr ho⟩)
    cases hc : J.contractLf p.1 p.2 with
    | none => exact hopen (fun lo hi e => by rw [hc] at e; cases e)
    | some lh =>
      obtain ⟨lo, hi⟩ := lh
      have w := hM s hb p hp lo hi hc
      have w' := hM' s hb p hp lo hi hc
      by_cases hl : lo.holds J.pres s.G s.v
      · exact ⟨fun _ => w'.1 hl, fun _ => w.1 hl⟩
      · by_cases hh : hi.holds J.pres s.G s.v
        · refine hopen (fun lo' hi' e => ?_)
          rw [hc] at e
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
          exact ⟨hl, hh⟩
        · exact ⟨fun hx => absurd (w.2 hx) hh, fun hx => absurd (w'.2 hx) hh⟩
  ext a
  rw [Space.field_mem_iff, Space.field_mem_iff]
  have hcons : ∀ s, J.Base s → ((∀ c ∈ J.slotCons, J.jholdsS s (M s) c) ↔
      (∀ c ∈ J.slotCons, J.jholdsS s (M' s) c)) := by
    intro s hb
    constructor
    · intro hh c hc
      exact (J.jholdsS_local s c (fun p hp => agree s hb p
        (J.instsF_sub_read (by simp [((J.mem_slotCons).mp hc).1]) hp))).mp (hh c hc)
    · intro hh c hc
      exact (J.jholdsS_local s c (fun p hp => agree s hb p
        (J.instsF_sub_read (by simp [((J.mem_slotCons).mp hc).1]) hp))).mpr (hh c hc)
  constructor
  · rintro ⟨s, hb, hc, he⟩
    exact ⟨s, hb, (hcons s hb).mp hc, (J.jAnsS_congr_read (agree s hb)).symm.trans he⟩
  · rintro ⟨s, hb, hc, he⟩
    exact ⟨s, hb, (hcons s hb).mpr hc, (J.jAnsS_congr_read (agree s hb)).trans he⟩

/-! ### The culprits -/

/-- **The culprits**: the instances at which the supplied meaning leaves its contract at a member
of the stratum where they are essential. -/
def unfaithfulInsts (q : JQ) : List (String × List Nat) := J.essWhere q J.badLf

theorem mem_unfaithfulInsts (hs : J.pres.struct = true) (q : JQ) (p : String × List Nat) :
    p ∈ J.unfaithfulInsts q ↔
      ∃ s, J.Potential s ∧ J.Essential s q p ∧ ∃ lo hi, J.contractLf p.1 p.2 = some (lo, hi) ∧
        ¬ ((lo.holds J.pres s.G s.v → J.slotSem s p.1 p.2) ∧ (J.slotSem s p.1 p.2 → hi.holds J.pres s.G s.v)) := by
  rw [unfaithfulInsts, J.mem_essWhere hs]
  constructor
  · rintro ⟨s, h1, h2, h3⟩; exact ⟨s, h1, h2, (J.badLf_holds s.ref s.G s.v p).mp h3⟩
  · rintro ⟨s, h1, h2, h3⟩; exact ⟨s, h1, h2, (J.badLf_holds s.ref s.G s.v p).mpr h3⟩

/-- The supplied meaning is faithful wherever it matters iff there is no culprit. -/
theorem unfaithfulInsts_nil_iff (hs : J.pres.struct = true) (q : JQ) :
    J.unfaithfulInsts q = [] ↔ J.SuppliedRelative q := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h s hs' p he lo hi hc
    by_contra hn
    exact h p ((J.mem_unfaithfulInsts hs q p).mpr ⟨s, hs', he, lo, hi, hc, hn⟩)
  · intro hr p hp
    obtain ⟨s, hs', he, lo, hi, hc, hn⟩ := (J.mem_unfaithfulInsts hs q p).mp hp
    exact hn (hr s hs' p he lo hi hc)

/-! ## The procedure -/

/-- The possible answers, decided. -/
def possibleP (q : JQ) : Poss := ⟨J.possibleB q .yes, J.possibleB q .no, J.possibleB q .inapplicable⟩

/-- The answers possible under some reading and not forced at any member. -/
def contestedAns (q : JQ) : List Ans :=
  [Ans.yes, .no, .inapplicable].filter (fun a => (J.possibleP q).has a && !J.forcedB q a)

/-- **The adequacy analysis**: the needed supplies, the faithfulness of the supplied meaning wherever
it matters on the potential-admission stratum, then the exact criterion.

| outcome | meaning |
|---|---|
| `malformed` | malformed declarations or question |
| `blocked` | a need from no domain slot (type content, binding, typing entry), judged as written; or a needed instance without a meaning that instantiates; or a membership that the meaning or contract of a needed instance reads without type content |
| `noContract names` | a slot with a needed instance has no contract |
| `unusableContract ps` | a contract does not instantiate at these needed instances |
| `unfaithful ps` | the culprits: the needed instances at which the supplied meaning leaves its contract where they are essential (`slotAdequacy_unfaithful`) |
| `unresolvedMeaning ps as` | the answers `as` are realized by one completion-relative reading and excluded by another; `ps` are the needed instances whose contract leaves the reading open — readings that agree there agree on the field (`slotAdequacy_unresolved`) |
| `adequate v` | the supplied meaning is faithful wherever it matters on the stratum, every completion-relative reading gives `v`, and `v` is the joint verdict |
-/
def slotAdequacy (q : JQ) : SlotAdqOut :=
  if !(J.wf && J.qOK q) then .malformed (J.whyMalformed q)
  else if !(J.nonSlotNeeds q).isEmpty then .blocked (J.nonSlotNeeds q)
  else if !(J.neededMeanings q).isEmpty then .blocked (J.neededMeanings q)
  else if !(J.neededUncontracted q).isEmpty then .noContract (J.neededUncontracted q)
  else if !(J.neededUnusable q).isEmpty then .unusableContract (J.neededUnusable q)
  else if !(J.neededTypeContent q).isEmpty then .blocked (J.neededTypeContent q)
  else if J.unfaithfulB q then .unfaithful (J.unfaithfulInsts q)
  else if !(J.contestedAns q).isEmpty then .unresolvedMeaning (J.openInsts q) (J.contestedAns q)
  else .adequate (Verdict.ofPoss (J.possibleP q))

/-! ## The guarantees -/

theorem possibleP_has (hs : J.pres.struct = true) (q : JQ) (a : Ans) :
    (J.possibleP q).has a = true ↔ (J.crSpace q).Possible a := by
  cases a <;> exact J.possibleB_iff hs q _

open Classical in
theorem possibleP_eq (hs : J.pres.struct = true) (q : JQ) :
    J.possibleP q = ⟨decide ((J.crSpace q).Possible .yes), decide ((J.crSpace q).Possible .no),
      decide ((J.crSpace q).Possible .inapplicable)⟩ := by
  have e : ∀ a, (J.possibleP q).has a = decide ((J.crSpace q).Possible a) := fun a => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact J.possibleP_has hs q a
  have e1 : J.possibleB q .yes = decide ((J.crSpace q).Possible .yes) := e .yes
  have e2 : J.possibleB q .no = decide ((J.crSpace q).Possible .no) := e .no
  have e3 : J.possibleB q .inapplicable = decide ((J.crSpace q).Possible .inapplicable) := e .inapplicable
  unfold possibleP
  rw [e1, e2, e3]

theorem mem_contested (hs : J.pres.struct = true) (q : JQ) (a : Ans) :
    a ∈ J.contestedAns q ↔ (J.crSpace q).Possible a ∧ ¬ (J.crSpace q).Forced a := by
  have hm : a ∈ [Ans.yes, .no, .inapplicable] := by cases a <;> simp
  simp only [contestedAns, List.mem_filter, hm, true_and, Bool.and_eq_true, Bool.not_eq_true',
    J.possibleP_has hs, ← Bool.not_eq_true, J.forcedB_iff hs]

theorem contested_nil_iff (hs : J.pres.struct = true) (q : JQ) :
    J.contestedAns q = [] ↔ J.CRInvariant q := by
  rw [CRInvariant, Space.invariant_iff]
  constructor
  · intro h a hp
    by_contra hf
    have := (J.mem_contested hs q a).mpr ⟨hp, hf⟩
    rw [h] at this; cases this
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨hp, hf⟩ := (J.mem_contested hs q a).mp ha
    exact hf (h a hp)

/-- The gate: an outcome past the supply stages has its needed supplies in place. -/
theorem slotAdequacy_supplied {q : JQ} {o : SlotAdqOut} (h : J.slotAdequacy q = o)
    (ho : (∃ ps, o = .unfaithful ps) ∨ (∃ ps cs, o = .unresolvedMeaning ps cs) ∨ ∃ v, o = .adequate v) :
    J.NeededSupplied q := by
  unfold slotAdequacy at h
  split at h
  · subst h; rcases ho with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  rename_i hw
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hw
  split at h
  · subst h; rcases ho with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  rename_i h0
  split at h
  · subst h; rcases ho with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  rename_i hn
  split at h
  · subst h; rcases ho with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  rename_i hc
  split at h
  · subst h; rcases ho with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  rename_i hu
  split at h
  · subst h; rcases ho with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  rename_i hk
  simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, not_not] at h0 hn hc hu hk
  exact ⟨hw.1, hw.2, h0, hn, hc, hu, hk⟩

/-- **Soundness**: an adequate verdict is certified under every completion-relative reading, the
supplied meaning is faithful wherever it matters on the stratum, and the verdict is the joint
verdict. -/
theorem slotAdequacy_sound {q : JQ} {v : Verdict} (h : J.slotAdequacy q = .adequate v) :
    J.SuppliedRelative q ∧ J.CRInvariant q ∧ J.CRAdequate q v ∧ v = J.jVerdict q := by
  have hsup := J.slotAdequacy_supplied h (Or.inr (Or.inr ⟨v, rfl⟩))
  have hs := J.wf_struct hsup.wf
  unfold slotAdequacy at h
  simp only [hsup.wf, hsup.qok, hsup.nonSlot, hsup.meanings, hsup.contracts, hsup.usable, hsup.types,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false, List.isEmpty_nil] at h
  split at h
  · cases h
  rename_i hu
  split at h
  · cases h
  rename_i hc
  simp only [SlotAdqOut.adequate.injEq] at h
  subst h
  simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, not_not] at hc
  have hrel : J.SuppliedRelative q := by
    by_contra hn; exact hu ((J.unfaithfulB_iff hs q).mpr hn)
  have hinv : J.CRInvariant q := (J.contested_nil_iff hs q).mp hc
  have hadq : J.CRAdequate q (Verdict.ofPoss (J.possibleP q)) := by
    intro M hM
    rw [Space.verdict_of_invariant hinv hM, J.possibleP_eq hs q]
    rfl
  exact ⟨hrel, hinv, hadq, (J.jVerdict_of_adequate hrel hadq).symm⟩

/-- **`unfaithful` names exactly the culprits**: the supplied meaning is not faithful where it
matters, and the instances named are those at which it leaves its contract at a member of the
stratum where they are essential — each a witnessed departure, every departure named. -/
theorem slotAdequacy_unfaithful {q : JQ} {ps : List (String × List Nat)}
    (h : J.slotAdequacy q = .unfaithful ps) :
    ¬ J.SuppliedRelative q ∧ ps ≠ [] ∧ ∀ p, p ∈ ps ↔
      ∃ s, J.Potential s ∧ J.Essential s q p ∧ ∃ lo hi, J.contractLf p.1 p.2 = some (lo, hi) ∧
        ¬ ((lo.holds J.pres s.G s.v → J.slotSem s p.1 p.2) ∧ (J.slotSem s p.1 p.2 → hi.holds J.pres s.G s.v)) := by
  have hsup := J.slotAdequacy_supplied h (Or.inl ⟨ps, rfl⟩)
  have hs := J.wf_struct hsup.wf
  unfold slotAdequacy at h
  simp only [hsup.wf, hsup.qok, hsup.nonSlot, hsup.meanings, hsup.contracts, hsup.usable, hsup.types,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false, List.isEmpty_nil] at h
  split at h
  · rename_i hu
    simp only [SlotAdqOut.unfaithful.injEq] at h
    subst h
    have hn := (J.unfaithfulB_iff hs q).mp hu
    exact ⟨hn, fun he => hn ((J.unfaithfulInsts_nil_iff hs q).mp he), J.mem_unfaithfulInsts hs q⟩
  split at h <;> cases h

/-- **An unresolved meaning is a genuine dependence on the reading, and names where the latitude
lies**: each contested answer is realized by one relative reading and excluded by another; the
instances named are the needed instances whose contract leaves the reading open at a member where
they are essential; there is at least one; and relative readings that agree there give one field. -/
theorem slotAdequacy_unresolved {q : JQ} {ps : List (String × List Nat)} {cs : List Ans}
    (h : J.slotAdequacy q = .unresolvedMeaning ps cs) :
    J.SuppliedRelative q ∧ ¬ J.CRInvariant q ∧ cs ≠ [] ∧
      (∀ a ∈ cs, ∃ M M', (J.crSpace q).Relative M ∧ (J.crSpace q).Relative M' ∧
        a ∈ (J.crSpace q).field M ∧ a ∉ (J.crSpace q).field M') ∧
      ps ≠ [] ∧ (∀ p, p ∈ ps ↔ ∃ s, J.Potential s ∧ J.Essential s q p ∧ J.OpenAt s p) ∧
      ∀ M M', (J.crSpace q).Relative M → (J.crSpace q).Relative M' →
        (∀ s, J.Potential s → ∀ p ∈ ps, (M s p.1 p.2 ↔ M' s p.1 p.2)) →
        (J.crSpace q).field M = (J.crSpace q).field M' := by
  have hsup := J.slotAdequacy_supplied h (Or.inr (Or.inl ⟨ps, cs, rfl⟩))
  have hs := J.wf_struct hsup.wf
  unfold slotAdequacy at h
  simp only [hsup.wf, hsup.qok, hsup.nonSlot, hsup.meanings, hsup.contracts, hsup.usable, hsup.types,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false, List.isEmpty_nil] at h
  split at h
  · cases h
  rename_i hu
  split at h
  · rename_i hc
    simp only [SlotAdqOut.unresolvedMeaning.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc
    have hni : ¬ J.CRInvariant q := fun hi => hc ((J.contested_nil_iff hs q).mpr hi)
    refine ⟨?_, hni, hc, ?_, fun he => hni (J.invariant_of_openInsts_nil hs he),
      J.mem_openInsts hs q, fun M M' hM hM' hag => J.field_congr_open hs hM hM' hag⟩
    · by_contra hn; exact hu ((J.unfaithfulB_iff hs q).mpr hn)
    · intro a ha
      obtain ⟨hp, hf⟩ := (J.mem_contested hs q a).mp ha
      exact Space.contested hp hf
  · cases h

/-- **Completeness**: with the needed supplies in place, a faithful supplied meaning and
completion-relative invariance, the analysis answers, with the joint verdict. -/
theorem slotAdequacy_complete {q : JQ} (hsup : J.NeededSupplied q) (hrel : J.SuppliedRelative q)
    (hinv : J.CRInvariant q) : J.slotAdequacy q = .adequate (J.jVerdict q) := by
  have hs := J.wf_struct hsup.wf
  have hu : J.unfaithfulB q = false := by
    cases e : J.unfaithfulB q
    · rfl
    · exact absurd hrel ((J.unfaithfulB_iff hs q).mp e)
  have hc : J.contestedAns q = [] := (J.contested_nil_iff hs q).mpr hinv
  have hres : J.slotAdequacy q = .adequate (Verdict.ofPoss (J.possibleP q)) := by
    unfold slotAdequacy
    simp [hsup.wf, hsup.qok, hsup.nonSlot, hsup.meanings, hsup.contracts, hsup.usable, hsup.types, hu, hc]
  rw [hres, (J.slotAdequacy_sound hres).2.2.2]

/-- **The analysis decides its domain.** -/
theorem slotAdequacy_answers_iff (q : JQ) :
    (∃ v, J.slotAdequacy q = .adequate v) ↔
      J.NeededSupplied q ∧ J.SuppliedRelative q ∧ J.CRInvariant q := by
  constructor
  · rintro ⟨v, h⟩
    obtain ⟨h1, h2, -, -⟩ := J.slotAdequacy_sound h
    exact ⟨J.slotAdequacy_supplied h (Or.inr (Or.inr ⟨v, rfl⟩)), h1, h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨_, J.slotAdequacy_complete h1 h2 h3⟩

/-- **The analysis decides adequacy on questions whose needed supplies are in place.** -/
theorem slotAdequacy_decides (q : JQ) :
    (∃ v, J.slotAdequacy q = .adequate v) ↔
      J.NeededSupplied q ∧ ∃ v, J.SuppliedRelative q ∧ J.CRAdequate q v := by
  rw [J.slotAdequacy_answers_iff, J.exists_adequate_iff]

theorem adequate_noAdmissible {q : JQ} (h : J.slotAdequacy q = .adequate .noAdmissible) :
    ∀ M, (J.crSpace q).Relative M → (J.crSpace q).family M = ∅ := fun M hM =>
  Space.verdict_noAdmissible_iff.mp ((J.slotAdequacy_sound h).2.2.1 M hM)

theorem adequate_determined {q : JQ} {a : Ans} (h : J.slotAdequacy q = .adequate (.determined a)) :
    ∀ M, (J.crSpace q).Relative M → (J.crSpace q).field M = {a} := fun M hM =>
  Space.verdict_determined_iff.mp ((J.slotAdequacy_sound h).2.2.1 M hM)

/-- **A needed supply that is missing or unusable is never answered around**: if a needed instance
lacks a meaning or a contract that instantiates, or a membership its meaning or contract reads lacks
type content, the analysis refuses for want of supply. -/
theorem slotAdequacy_needs_supply {q : JQ} (hn : ¬ J.NeededSupplied q) :
    (∀ v, J.slotAdequacy q ≠ .adequate v) ∧ (∀ ps, J.slotAdequacy q ≠ .unfaithful ps) ∧
      ∀ ps cs, J.slotAdequacy q ≠ .unresolvedMeaning ps cs :=
  ⟨fun v h => hn (J.slotAdequacy_supplied h (Or.inr (Or.inr ⟨v, rfl⟩))),
   fun ps h => hn (J.slotAdequacy_supplied h (Or.inl ⟨ps, rfl⟩)),
   fun ps cs h => hn (J.slotAdequacy_supplied h (Or.inr (Or.inl ⟨ps, cs, rfl⟩)))⟩

/-- **Under adequacy, every assignment of rules whose reading is faithful (relative to the space)
gives the joint verdict.** -/
theorem rule_verdict {q : JQ} {v : Verdict} (hrel : J.SuppliedRelative q) (h : J.CRAdequate q v)
    (Φ : String → Option (SF Arg)) (hΦ : (J.crSpace q).Relative (J.ruleReading Φ)) :
    (J.crSpace q).verdict (J.ruleReading Φ) = J.jVerdict q := by
  rw [h _ hΦ, J.jVerdict_of_adequate hrel h]

/-! ## Presentation invariance of the response -/

/-- Possible and forced answers depend only on the stratum, the contracts there, the constraints and
the answers. -/
theorem _root_.Cascade.Answer.Readings.Space.AgreeOn.possible_iff {X Sig A : Type}
    {S T : Cascade.Answer.Readings.Space X Sig A} (h : S.AgreeOn T) (a : A) : S.Possible a ↔ T.Possible a := by
  constructor
  · rintro ⟨x, hb, σ, hw, hc, he⟩
    exact ⟨x, (h.base x).mp hb, σ, (h.within x hb σ).mp hw, (h.cons x hb σ).mp hc, (h.ans x hb σ).symm.trans he⟩
  · rintro ⟨x, hb, σ, hw, hc, he⟩
    have hb' := (h.base x).mpr hb
    exact ⟨x, hb', σ, (h.within x hb' σ).mpr hw, (h.cons x hb' σ).mpr hc, (h.ans x hb' σ).trans he⟩

theorem _root_.Cascade.Answer.Readings.Space.AgreeOn.forced_iff {X Sig A : Type}
    {S T : Cascade.Answer.Readings.Space X Sig A} (h : S.AgreeOn T) (a : A) : S.Forced a ↔ T.Forced a := by
  constructor
  · rintro ⟨x, hb, hf⟩
    refine ⟨x, (h.base x).mp hb, fun σ hw => ?_⟩
    obtain ⟨hc, he⟩ := hf σ ((h.within x hb σ).mpr hw)
    exact ⟨(h.cons x hb σ).mp hc, (h.ans x hb σ).symm.trans he⟩
  · rintro ⟨x, hb, hf⟩
    have hb' := (h.base x).mpr hb
    refine ⟨x, hb', fun σ hw => ?_⟩
    obtain ⟨hc, he⟩ := hf σ ((h.within x hb' σ).mp hw)
    exact ⟨(h.cons x hb' σ).mpr hc, (h.ans x hb' σ).trans he⟩

/-- **Equivalent constraint lists make the same instances essential** at every situation that meets
the other conditions of admissibility. -/
theorem essential_repackage {cs : List JF} (h : J.ConsEquiv cs) (q : JQ) {s : JSit} (hf : J.Frame s)
    (p : String × List Nat) :
    ({ J with constraints := cs } : JInput).Essential s q p ↔ J.Essential s q p := by
  let J' : JInput := { J with constraints := cs }
  have hj : ∀ s σ φ, J'.jholdsS s σ φ ↔ J.jholdsS s σ φ :=
    fun s σ φ => J.jholdsS_congr (J' := J') rfl rfl s σ φ
  have hcons : ∀ σ, J'.ConsUnder s σ ↔ J.ConsUnder s σ := by
    intro σ
    unfold ConsUnder
    constructor
    · intro hc; exact (h s hf σ).mpr (fun c hcm => (hj s σ c).mp (hc c hcm))
    · intro hc c hcm; exact (hj s σ c).mpr ((h s hf σ).mp hc c hcm)
  show J'.Essential s q p ↔ J.Essential s q p
  unfold Essential SameOut
  simp only [hcons, J.jAnsS_input hj]

/-- **Equivalent constraint lists need the same instances.** -/
theorem needed_repackage {cs : List JF} (h : J.ConsEquiv cs) (q : JQ) (p : String × List Nat) :
    ({ J with constraints := cs } : JInput).Needed q p ↔ J.Needed q p := by
  have ha := J.crSpace_agreeOn h q
  constructor
  · rintro ⟨s, hs, he⟩
    have hs' : J.Potential s := (ha.base s).mp hs
    exact ⟨s, hs', (J.essential_repackage h q (J.potential_frame hs') p).mp he⟩
  · rintro ⟨s, hs, he⟩
    exact ⟨s, (ha.base s).mpr hs, (J.essential_repackage h q (J.potential_frame hs) p).mpr he⟩

/-- **Two outcomes agree**: the same kind; the same adequate verdict; the same culprits; the same
contested answers and the same latitude.  Lists are compared as sets. -/
structure RepackageAgree (o' o : SlotAdqOut) : Prop where
  kind : o'.kind = o.kind
  adequate : ∀ v, o' = .adequate v ↔ o = .adequate v
  culprits : ∀ ps ps', o' = .unfaithful ps → o = .unfaithful ps' → ∀ p, p ∈ ps ↔ p ∈ ps'
  latitude : ∀ ps ps' xs xs', o' = .unresolvedMeaning ps xs → o = .unresolvedMeaning ps' xs' →
    xs = xs' ∧ ∀ p, p ∈ ps ↔ p ∈ ps'

theorem RepackageAgree.of_early {o' o : SlotAdqOut} (hk : o'.kind = o.kind)
    (h : o.kind = .malformed ∨ o.kind = .blocked ∨ o.kind = .noContract ∨ o.kind = .unusableContract) :
    RepackageAgree o' o := by
  refine ⟨hk, fun v => ?_, fun ps ps' h1 h2 => ?_, fun ps ps' xs xs' h1 h2 => ?_⟩ <;>
    cases o <;> cases o' <;> simp_all [SlotAdqOut.kind]

variable {J} in
/-- **When two analyses agree**: the same well-formedness, the same emptiness of the needs from no
slot, the same needed instances with the same supplies there, the same test of faithfulness, the same
possible and forced answers, the same culprits and the same latitude. -/
theorem repackageAgree_of {K : JInput} {q : JQ}
    (hw : (K.wf && K.qOK q) = (J.wf && J.qOK q))
    (hns : K.nonSlotNeeds q = [] ↔ J.nonSlotNeeds q = [])
    (hni : ∀ p, p ∈ K.neededInsts q ↔ p ∈ J.neededInsts q)
    (hm : ∀ p ∈ J.neededInsts q, K.slotLf p.1 p.2 = J.slotLf p.1 p.2)
    (hko : ∀ p ∈ J.neededInsts q, (K.contractOf p.1).isSome = (J.contractOf p.1).isSome)
    (hk : ∀ p ∈ J.neededInsts q, K.contractLf p.1 p.2 = J.contractLf p.1 p.2)
    (he : ∀ b t, K.hasEntry b t = J.hasEntry b t)
    (hu : K.unfaithfulB q = J.unfaithfulB q)
    (hpos : ∀ a, K.possibleB q a = J.possibleB q a) (hfor : ∀ a, K.forcedB q a = J.forcedB q a)
    (hculprit : ∀ p, p ∈ K.unfaithfulInsts q ↔ p ∈ J.unfaithfulInsts q)
    (hopen : ∀ p, p ∈ K.openInsts q ↔ p ∈ J.openInsts q) :
    RepackageAgree (K.slotAdequacy q) (J.slotAdequacy q) := by
  have e1 : (K.nonSlotNeeds q).isEmpty = (J.nonSlotNeeds q).isEmpty := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff]; exact hns
  have e2 : (K.neededMeanings q).isEmpty = (J.neededMeanings q).isEmpty := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff, neededMeanings_nil_iff, neededMeanings_nil_iff]
    constructor
    · intro h1 p hp; rw [← hm p hp]; exact h1 p ((hni p).mpr hp)
    · intro h1 p hp; rw [hm p ((hni p).mp hp)]; exact h1 p ((hni p).mp hp)
  have e3 : (K.neededUncontracted q).isEmpty = (J.neededUncontracted q).isEmpty := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff]
    simp only [List.eq_nil_iff_forall_not_mem, neededUncontracted, List.mem_filter, List.mem_dedup,
      List.mem_map, Option.isNone_iff_eq_none, ← Option.not_isSome_iff_eq_none]
    constructor
    · rintro h1 n ⟨⟨p, hp, rfl⟩, hc⟩
      exact h1 p.1 ⟨⟨p, (hni p).mpr hp, rfl⟩, by rw [hko p hp]; exact hc⟩
    · rintro h1 n ⟨⟨p, hp, rfl⟩, hc⟩
      exact h1 p.1 ⟨⟨p, (hni p).mp hp, rfl⟩, by rw [← hko p ((hni p).mp hp)]; exact hc⟩
  have e4 : (K.neededUnusable q).isEmpty = (J.neededUnusable q).isEmpty := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff]
    simp only [List.eq_nil_iff_forall_not_mem, neededUnusable, List.mem_filter]
    constructor
    · rintro h1 p ⟨hp, hc⟩; exact h1 p ⟨(hni p).mpr hp, by rw [hk p hp]; exact hc⟩
    · rintro h1 p ⟨hp, hc⟩
      exact h1 p ⟨(hni p).mp hp, by rw [← hk p ((hni p).mp hp)]; exact hc⟩
  have e5 : (K.neededTypeContent q).isEmpty = (J.neededTypeContent q).isEmpty := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff, neededTypeContent_nil_iff,
      neededTypeContent_nil_iff]
    simp only [neededMemAtoms, List.mem_flatMap]
    constructor
    · rintro h1 m ⟨p, hp, hm'⟩
      rw [← he]; refine h1 m ⟨p, (hni p).mpr hp, ?_⟩; rw [hm p hp, hk p hp]; exact hm'
    · rintro h1 m ⟨p, hp, hm'⟩
      have hp' := (hni p).mp hp
      rw [he]; refine h1 m ⟨p, hp', ?_⟩; rw [← hm p hp', ← hk p hp']; exact hm'
  have e8 : K.possibleP q = J.possibleP q := by unfold possibleP; rw [hpos, hpos, hpos]
  have e7 : K.contestedAns q = J.contestedAns q := by
    unfold contestedAns; rw [e8]; congr 1; funext a; rw [hfor]
  unfold slotAdequacy
  rw [hw]
  cases hw0 : (J.wf && J.qOK q)
  · simp only [Bool.not_false, ite_true]
    exact RepackageAgree.of_early rfl (by simp [SlotAdqOut.kind])
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, e1, e2, e3, e4, e5, hu, e7]
  cases c1 : (J.nonSlotNeeds q).isEmpty
  · simp only [Bool.not_false, ite_true]; exact RepackageAgree.of_early rfl (by simp [SlotAdqOut.kind])
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  cases c2 : (J.neededMeanings q).isEmpty
  · simp only [Bool.not_false, ite_true]; exact RepackageAgree.of_early rfl (by simp [SlotAdqOut.kind])
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  cases c3 : (J.neededUncontracted q).isEmpty
  · simp only [Bool.not_false, ite_true]
    exact RepackageAgree.of_early rfl (by simp [SlotAdqOut.kind])
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  cases c4 : (J.neededUnusable q).isEmpty
  · simp only [Bool.not_false, ite_true]
    exact RepackageAgree.of_early rfl (by simp [SlotAdqOut.kind])
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  cases c5 : (J.neededTypeContent q).isEmpty
  · simp only [Bool.not_false, ite_true]; exact RepackageAgree.of_early rfl (by simp [SlotAdqOut.kind])
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  cases c6 : J.unfaithfulB q
  swap
  · simp only [ite_true]
    refine ⟨rfl, fun v => by simp, fun ps ps' h1 h2 => ?_, fun _ _ _ _ h => (by cases h)⟩
    simp only [SlotAdqOut.unfaithful.injEq] at h1 h2
    subst h1 h2; exact hculprit
  simp only [Bool.false_eq_true, ite_false]
  cases c7 : (J.contestedAns q).isEmpty
  · simp only [Bool.not_false, ite_true]
    refine ⟨rfl, fun v => by simp, fun _ _ h => (by cases h), fun ps ps' xs xs' h1 h2 => ?_⟩
    simp only [SlotAdqOut.unresolvedMeaning.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨rfl, hopen⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, e8]
    exact ⟨rfl, fun v => Iff.rfl, fun _ _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩

/-- **The response of the analysis is invariant under equivalent constraint lists**, when the two
presentations are equally well formed and equally interpreted outside the slots: both answer with
the same verdict, or both refuse with the same kind of outcome — and, for culprits, contested
answers and latitude, with the same instances.  Neither hypothesis can be dropped: an equivalent
list may add an ill-formed or an uninterpreted conjunct that cannot change any answer
(`Form.JointPotentialDemo.malformed_written_form`, `Form.JointPotentialDemo.membership_written_form`,
`Form.JointPotentialDemo.role_written_form`). -/
theorem slotAdequacy_repackage {cs : List JF} (h : J.ConsEquiv cs) (q : JQ)
    (hwf : ({ J with constraints := cs } : JInput).wf = J.wf)
    (hns : ({ J with constraints := cs } : JInput).nonSlotNeeds q = [] ↔ J.nonSlotNeeds q = []) :
    RepackageAgree (({ J with constraints := cs } : JInput).slotAdequacy q) (J.slotAdequacy q) := by
  let J' : JInput := { J with constraints := cs }
  have hq : J'.qOK q = J.qOK q := rfl
  have ha := J.crSpace_agreeOn h q
  by_cases hw : J.wf = true
  swap
  · -- both malformed
    have hw' : J'.wf = false := by rw [hwf]; simpa using hw
    have e1 : J'.slotAdequacy q = .malformed (J'.whyMalformed q) := by
      unfold slotAdequacy; simp [hw']
    have e2 : J.slotAdequacy q = .malformed (J.whyMalformed q) := by
      unfold slotAdequacy; simp only [Bool.not_eq_true] at hw; simp [hw]
    show RepackageAgree (J'.slotAdequacy q) (J.slotAdequacy q)
    rw [e1, e2]
    exact RepackageAgree.of_early rfl (by simp [SlotAdqOut.kind])
  have hs : J.pres.struct = true := J.wf_struct hw
  have hs' : J'.pres.struct = true := hs
  have hn : ∀ p, J'.Needed q p ↔ J.Needed q p := J.needed_repackage h q
  refine repackageAgree_of (K := J') (by rw [hwf, hq]) hns
    (fun p => by rw [J'.mem_neededInsts hs', J.mem_neededInsts hs, hn])
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_ ?_
  · rw [Bool.eq_iff_iff, J'.unfaithfulB_iff hs', J.unfaithfulB_iff hs, J.suppliedRelative_repackage h q]
  · intro a; rw [Bool.eq_iff_iff, J'.possibleB_iff hs', J.possibleB_iff hs]; exact ha.possible_iff a
  · intro a; rw [Bool.eq_iff_iff, J'.forcedB_iff hs', J.forcedB_iff hs]; exact ha.forced_iff a
  · intro p
    rw [J'.mem_unfaithfulInsts hs', J.mem_unfaithfulInsts hs]
    constructor
    · rintro ⟨s, hps, he, rest⟩
      have hps' := (ha.base s).mp hps
      exact ⟨s, hps', (J.essential_repackage h q (J.potential_frame hps') p).mp he, rest⟩
    · rintro ⟨s, hps, he, rest⟩
      exact ⟨s, (ha.base s).mpr hps, (J.essential_repackage h q (J.potential_frame hps) p).mpr he, rest⟩
  · intro p
    rw [J'.mem_openInsts hs', J.mem_openInsts hs]
    constructor
    · rintro ⟨s, hps, he, rest⟩
      have hps' := (ha.base s).mp hps
      exact ⟨s, hps', (J.essential_repackage h q (J.potential_frame hps') p).mp he, rest⟩
    · rintro ⟨s, hps, he, rest⟩
      exact ⟨s, (ha.base s).mpr hps, (J.essential_repackage h q (J.potential_frame hps) p).mpr he, rest⟩

/-- **Discarding the supply of an instance that is not needed changes no response**: two inputs that
differ only in their supplied meanings and contracts, are equally well formed, and agree at every
needed instance on the instantiated meaning, on whether a contract is supplied for its slot and on
its instantiation there, receive outcomes of the same kind — the same verdict, the same culprits,
the same contested answers and latitude. -/
theorem slotAdequacy_supply_congr (q : JQ) (ms : List Meaning) (ks : List Contract)
    (hwf : ({ J with meanings := ms, contracts := ks } : JInput).wf = J.wf)
    (hm : ∀ p, J.Needed q p →
      ({ J with meanings := ms, contracts := ks } : JInput).slotLf p.1 p.2 = J.slotLf p.1 p.2)
    (hko : ∀ p, J.Needed q p →
      (({ J with meanings := ms, contracts := ks } : JInput).contractOf p.1).isSome = (J.contractOf p.1).isSome)
    (hk : ∀ p, J.Needed q p →
      ({ J with meanings := ms, contracts := ks } : JInput).contractLf p.1 p.2 = J.contractLf p.1 p.2) :
    RepackageAgree (({ J with meanings := ms, contracts := ks } : JInput).slotAdequacy q) (J.slotAdequacy q) := by
  let J' : JInput := { J with meanings := ms, contracts := ks }
  have hq : J'.qOK q = J.qOK q := rfl
  by_cases hw : J.wf = true
  swap
  · have hw' : J'.wf = false := by rw [hwf]; simpa using hw
    have e1 : J'.slotAdequacy q = .malformed (J'.whyMalformed q) := by
      unfold slotAdequacy; simp [hw']
    have e2 : J.slotAdequacy q = .malformed (J.whyMalformed q) := by
      unfold slotAdequacy; simp only [Bool.not_eq_true] at hw; simp [hw]
    show RepackageAgree (J'.slotAdequacy q) (J.slotAdequacy q)
    rw [e1, e2]
    exact RepackageAgree.of_early rfl (by simp [SlotAdqOut.kind])
  have hs : J.pres.struct = true := J.wf_struct hw
  have hs' : J'.pres.struct = true := hs
  obtain ⟨hagree, -, hrel, -⟩ := J.supply_congr q ms ks hm hk
  have hn : ∀ p, J'.Needed q p ↔ J.Needed q p := J.needed_supply ms ks q
  have hneed : ∀ p ∈ J.neededInsts q, J.Needed q p := fun p hp => (J.mem_neededInsts hs q p).mp hp
  have hsem : ∀ s p, J.Potential s → J.Essential s q p → (J'.slotSem s p.1 p.2 ↔ J.slotSem s p.1 p.2) := by
    intro s p hps he; unfold slotSem; rw [hm p ⟨s, hps, he⟩]
  have hess : ∀ s p, J'.Essential s q p ↔ J.Essential s q p := by
    intro s p
    have hj : ∀ s σ φ, J'.jholdsS s σ φ ↔ J.jholdsS s σ φ :=
      fun s σ φ => J.jholdsS_congr (J' := J') rfl rfl s σ φ
    have hcons : ∀ s σ, J'.ConsUnder s σ ↔ J.ConsUnder s σ :=
      fun s σ => ⟨fun h c hc => (hj s σ c).mp (h c hc), fun h c hc => (hj s σ c).mpr (h c hc)⟩
    unfold Essential SameOut
    simp only [hcons, J.jAnsS_input hj]
  refine repackageAgree_of (K := J') (by rw [hwf, hq]) (by rw [J.nonSlotNeeds_supply ms ks])
    (fun p => by rw [J'.mem_neededInsts hs', J.mem_neededInsts hs, hn])
    (fun p hp => hm p (hneed p hp)) (fun p hp => hko p (hneed p hp)) (fun p hp => hk p (hneed p hp))
    (fun _ _ => rfl) ?_ ?_ ?_ ?_ ?_
  · rw [Bool.eq_iff_iff, J'.unfaithfulB_iff hs', J.unfaithfulB_iff hs, hrel]
  · intro a; rw [Bool.eq_iff_iff, J'.possibleB_iff hs', J.possibleB_iff hs]; exact hagree.possible_iff a
  · intro a; rw [Bool.eq_iff_iff, J'.forcedB_iff hs', J.forcedB_iff hs]; exact hagree.forced_iff a
  · intro p
    rw [J'.mem_unfaithfulInsts hs', J.mem_unfaithfulInsts hs]
    constructor
    · rintro ⟨s, hps, he, lo, hi, hc, hb⟩
      have hps' := (J.potential_supply ms ks s).mp hps
      have he' := (hess s p).mp he
      refine ⟨s, hps', he', lo, hi, (hk p ⟨s, hps', he'⟩).symm.trans hc, fun hw => hb ?_⟩
      exact ⟨fun hl => (hsem s p hps' he').mpr (hw.1 hl), fun hx => hw.2 ((hsem s p hps' he').mp hx)⟩
    · rintro ⟨s, hps, he, lo, hi, hc, hb⟩
      refine ⟨s, (J.potential_supply ms ks s).mpr hps, (hess s p).mpr he, lo, hi,
        (hk p ⟨s, hps, he⟩).trans hc, fun hw => hb ?_⟩
      exact ⟨fun hl => (hsem s p hps he).mp (hw.1 hl), fun hx => hw.2 ((hsem s p hps he).mpr hx)⟩
  · intro p
    rw [J'.mem_openInsts hs', J.mem_openInsts hs]
    constructor
    · rintro ⟨s, hps, he, ho⟩
      have hps' := (J.potential_supply ms ks s).mp hps
      have he' := (hess s p).mp he
      exact ⟨s, hps', he', fun lo hi hc => ho lo hi ((hk p ⟨s, hps', he'⟩).trans hc)⟩
    · rintro ⟨s, hps, he, ho⟩
      exact ⟨s, (J.potential_supply ms ks s).mpr hps, (hess s p).mpr he,
        fun lo hi hc => ho lo hi ((hk p ⟨s, hps, he⟩).symm.trans hc)⟩

/-! ## Question-relative fidelity and the global contract audit

The entitlement to answer a joint question asks the supplied meaning to respect its contracts at
the instances essential for that question (`SuppliedRelative`, through `WithinEss`).  That is not a
certificate that the supplied meanings are good data.  **Global contract fidelity** is a separate,
stricter property of the supplied data: at every member of the potential-admission stratum, at every
instance whose contract instantiates, the supplied meaning lies within its contract
(`GloballyFaithful`).  It depends on no question, it is invariant under equivalent constraint lists
(`globallyFaithful_repackage`), and it implies question-relative fidelity for every question
(`suppliedRelative_of_globallyFaithful`); the converse fails
(`Form.JointPotentialDemo.idle_rival_refuses`).  `slotAdequacy`, and every route built on it, never
consults it. -/

/-- **Global contract fidelity** of the supplied meanings: within the contract at every instance
whose contract instantiates, at every member of the potential-admission stratum. -/
def GloballyFaithful : Prop :=
  ∀ s, J.Potential s → ∀ n args lo hi, J.contractLf n args = some (lo, hi) →
    (lo.holds J.pres s.G s.v → J.slotSem s n args) ∧ (J.slotSem s n args → hi.holds J.pres s.G s.v)

/-- Global fidelity is invariant under equivalent constraint lists. -/
theorem globallyFaithful_repackage {cs : List JF} (h : J.ConsEquiv cs) :
    ({ J with constraints := cs } : JInput).GloballyFaithful ↔ J.GloballyFaithful := by
  have hb := (J.crSpace_agreeOn h ⟨.tt, .tt⟩).base
  unfold GloballyFaithful
  constructor
  · intro hg s hs; exact hg s ((hb s).mpr hs)
  · intro hg s hs; exact hg s ((hb s).mp hs)

/-- **Global fidelity implies question-relative fidelity**, for every question. -/
theorem suppliedRelative_of_globallyFaithful (h : J.GloballyFaithful) (q : JQ) : J.SuppliedRelative q :=
  fun s hs p _ lo hi hc => h s hs p.1 p.2 lo hi hc

/-! ## The slot-free route -/

/-- **Book I's slot-free verdicts come with a relative supplied reading.** -/
theorem progress_suppliedRelative {q : JQ} {v : Verdict} (h : J.progress q = .verdict v) :
    J.SuppliedRelative q :=
  J.suppliedRelative_of_listed (J.progress_listedSupplied h)

/-- **Book I's slot-free verdicts are completion-relative adequate.** -/
theorem progress_crAdequate {q : JQ} {v : Verdict} (h : J.progress q = .verdict v) :
    J.CRAdequate q v :=
  (J.crAdequate_iff_listed (J.progress_listedSupplied h) v).mpr (J.progress_listedAdequate h)

/-- **The analysis extends Book I's route**: wherever `progress` reaches a verdict, `slotAdequacy`
reaches the same verdict. -/
theorem slotAdequacy_of_progress {q : JQ} {v : Verdict} (h : J.progress q = .verdict v) :
    J.slotAdequacy q = .adequate v := by
  have he := (J.progress_verdict_iff q).mp ⟨v, h⟩
  have hv : v = J.jVerdict q := by
    have := J.progress_reaches he; rw [h] at this; exact ProgOut.verdict.inj this
  subst hv
  exact J.slotAdequacy_complete (J.neededSupplied_of_supplied (J.supplied_of_entry he))
    (J.progress_suppliedRelative h) (Space.invariant_of_verdicts (J.progress_crAdequate h))

end Form.Joint.JInput

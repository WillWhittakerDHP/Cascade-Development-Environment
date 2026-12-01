import Form.Progress
import Cascade.Answer.Readings

/-!
# Form.JointSlots — joint constraints that read domain slots: locality, the listed stratum, and its
exact adequacy procedure

This module holds what every adequacy standard for joint constraints that read domain slots
shares, and one standard that is **restricted**: the listed stratum, read off the constraint list
as written.  Book I's standard is `Form.JointPotential`, which agrees with it wherever the listed
contract finds the supplied meaning faithful (`Form.Joint.JInput.crAdequate_iff_listed`).

## Which readings an answer must survive

A domain slot is supplied by one **meaning** — a formula `SF Arg` over its arguments,
`Form.Joint.JInput.meaningOf` — and a **contract**, lower and upper bounds that are formulas too.
Under the supplied meaning the joint verdict is defined (`Form.Joint.JInput.jVerdict`).  Whether
it is an answer about the building depends on the other meanings the contract permits: the
standard is **completion-relative** (`Cascade.Answer.Readings.Space.Relative`), any reading of the
slot instances within their contracts at every member of a stratum, possibly different at different
members.  The supplied meaning is one such reading, a **rule**: one formula evaluated member by
member (`ruleReading`).  A rule can have different extensions at different members; it sees a
member only through its completion and valuation, never through reference (`ruleReading_factors`).

## Locality and the slot-free conditions

A joint formula reads the reading only at its own instances (`jholdsS_local`); a slot-free formula
reads none (`jholdsS_slotFree`).  `Base` is the conjunction of the conditions of joint
admissibility that read no slot as written — reference from the candidate lists,
denotation-implies-existence, completion, reports under their treatments, type content, and the
constraints without `.slot`; it mentions no meaning and no contract (`base_supply`).  Admissibility
is `Base` together with the constraints that read a slot (`JAdm_iff_base`), and under any reading
(`base_cons_iff`).  When two constraint lists hold together under every reading, the admissible
family and the answers under every reading are the same, and so is the joint verdict
(`listed_repackage_family`, `listed_repackage_field`, `repackage_jVerdict`).

## The listed stratum (a restricted standard)

`listedSpace J q` takes `Base` as the stratum and asks a reading to lie within its contracts at
every slot instance read there, by the question or by a constraint (`readInsts`).
`ListedSuppliedRelative q`: the supplied reading is one of its relative readings;
`ListedAdequate q v`: every relative reading gives `v`.  Both are needed: `ListedAdequate` alone
holds for every `v` when no reading is relative, and an invariant space can still give the supplied
reading, when it is not relative, a verdict no relative reading gives
(`Form.JointSlotsDemo.self_filtering_rejected`).  With the supplied reading relative, some verdict
is adequate iff the space is invariant, and that verdict is the joint verdict
(`exists_listedAdequate_iff`, `jVerdict_of_listedAdequate`).

This stratum depends on the wording of the constraints: a constraint that mentions a slot anywhere
is kept out of `Base` whole, so a slot-free conjunct packaged with a slot atom does not narrow it,
while the same conjunct listed separately does; and a slot mentioned without effect is still
checked.  Two lists that hold together under every reading can then differ in whether the supplied
meaning is relative on the listed stratum (`Form.JointSlotsDemo.packaging_listed`).

## The listed procedure

`listedAdequacy` checks well-formedness and supply over every slot the question and the constraints
use, the faithfulness of the supplied meaning on the listed stratum (`listedUnfaithfulB_iff`), then
decides the exact criterion `Cascade.Answer.Readings.Space.invariant_iff` by expanding, per
reference assignment, the `2 ^ k` assignments of the `k` slot instances read
(`listedPossibleB_iff`, `listedForcedB_iff`, `expansion_length`).  It answers iff the supplies are
complete, the supplied meaning is faithful on the listed stratum and invariance holds
(`listedAdequacy_answers_iff`, `listedAdequacy_decides`); an answer is the joint verdict
(`listedAdequacy_sound`); an unresolved meaning names the contested answers
(`listedAdequacy_unresolved`).  Wherever Book I's slot-free route `Form.Joint.JInput.progress`
reaches a verdict, `listedAdequacy` reaches the same verdict (`listedAdequacy_of_progress`), and that
verdict is adequate by Book I's own `meaning_independent` (`progress_listedAdequate`), with the
supplied reading relative (`progress_listedSupplied`).  Its supply gate (`Supplied`) reads the lists
as written: a meaning and a contract for every slot mentioned.  `Form.JointPotential` asks only for
the supplies of the instances a question needs, and shows that the written gate implies them
(`Form.Joint.JInput.neededSupplied_of_supplied`).  The expansion helpers (`selLf`, `withinLf`,
`slotConsLf`, `ansIs`, `assignOf`) and the diagnostics' formulas (`badLf`, `openLf`) are shared.
An unfaithful outcome names the culprits — the instances read at which the supplied meaning leaves
its contract at a member of the stratum (`listedAdequacy_unfaithful`); an unresolved one names the
instances read whose contract leaves the reading open.  There is no allowance and no bound on total
work.
-/

namespace Form.Joint.JInput
open Cascade Cascade.Answer.Readings

variable (J : JInput)


/-! ## Which formulas read the slot reading, and where -/

theorem instsF_not (ρ : Nat → Option Nat) (p : JF) : instsF ρ (.not p) = instsF ρ p := rfl

theorem instsF_and (ρ : Nat → Option Nat) (p q : JF) :
    instsF ρ (.and p q) = instsF ρ p ++ instsF ρ q := by
  simp [instsF, JF.slotOccs, List.filterMap_append]

theorem instsF_or (ρ : Nat → Option Nat) (p q : JF) :
    instsF ρ (.or p q) = instsF ρ p ++ instsF ρ q := by
  simp [instsF, JF.slotOccs, List.filterMap_append]

/-- **A formula reads the slot reading only at its own instances.** -/
theorem jholdsS_local (s : JSit) {σ σ' : String → List Nat → Prop} :
    ∀ φ : JF, (∀ p ∈ instsF s.ref φ, (σ p.1 p.2 ↔ σ' p.1 p.2)) →
      (J.jholdsS s σ φ ↔ J.jholdsS s σ' φ)
  | .tt, _ => Iff.rfl
  | .ff, _ => Iff.rfl
  | .denotes _, _ => Iff.rfl
  | .refIs _ _, _ => Iff.rfl
  | .coref _ _, _ => Iff.rfl
  | .attrIs _ _ _, _ => Iff.rfl
  | .route _ _ _, _ => Iff.rfl
  | .exists_ _, _ => Iff.rfl
  | .member _ _, _ => Iff.rfl
  | .role _ _ _, _ => Iff.rfl
  | .disputes _ _ _, _ => Iff.rfl
  | .slot name Ds, h => by
    simp only [jholdsS]
    cases e : Ds.mapM s.ref with
    | none => exact Iff.rfl
    | some args =>
      exact h (name, args) (by simp [instsF, JF.slotOccs, e])
  | .not p, h => by
    simp only [jholdsS]
    exact not_congr (jholdsS_local s p (by rw [← instsF_not]; exact h))
  | .and p q, h => by
    rw [instsF_and] at h
    simp only [jholdsS]
    exact and_congr (jholdsS_local s p (fun x hx => h x (List.mem_append_left _ hx)))
      (jholdsS_local s q (fun x hx => h x (List.mem_append_right _ hx)))
  | .or p q, h => by
    rw [instsF_or] at h
    simp only [jholdsS]
    exact or_congr (jholdsS_local s p (fun x hx => h x (List.mem_append_left _ hx)))
      (jholdsS_local s q (fun x hx => h x (List.mem_append_right _ hx)))

theorem instsF_nil_of_slots {φ : JF} (h : JF.slots φ = []) (ρ : Nat → Option Nat) :
    instsF ρ φ = [] := by
  unfold instsF
  rw [List.filterMap_eq_nil_iff]
  intro p hp
  have := slotOccs_slots φ (n := p.1) (Ds := p.2) hp
  rw [h] at this; cases this

/-- **A slot-free formula does not read the slot reading.** -/
theorem jholdsS_slotFree (s : JSit) {φ : JF} (h : JF.slots φ = []) (σ σ' : String → List Nat → Prop) :
    J.jholdsS s σ φ ↔ J.jholdsS s σ' φ :=
  J.jholdsS_local s φ (by intro p hp; rw [instsF_nil_of_slots h] at hp; cases hp)

/-! ## The slot-free conditions, as listed -/

/-- The joint constraints that read no domain slot. -/
def freeCons : List JF := J.constraints.filter (fun c => (JF.slots c).isEmpty)

/-- The joint constraints that read a domain slot. -/
def slotCons : List JF := J.constraints.filter (fun c => !(JF.slots c).isEmpty)

/-- **The listed slot-free conditions**: every condition of joint admissibility except the joint
constraints that mention a domain slot.  The slot-free constraints are evaluated with every slot read
false; they read none (`jholdsS_slotFree`).  No field mentions a meaning or a contract. -/
structure Base (s : JSit) : Prop where
  dom : ∀ d, s.ref d ∈ J.candOf d
  exist : ∀ d x, s.ref d = some x → J.pres.Exists s.G x
  comp : J.pres.Completes s.G
  rep : ∀ r ∈ J.reports, J.reportOK s r
  cons : ∀ c ∈ J.freeCons, J.jholdsS s (fun _ _ => False) c
  typ : J.typingOK s

theorem mem_freeCons {c : JF} : c ∈ J.freeCons ↔ c ∈ J.constraints ∧ JF.slots c = [] := by
  simp [freeCons]

theorem mem_slotCons {c : JF} : c ∈ J.slotCons ↔ c ∈ J.constraints ∧ JF.slots c ≠ [] := by
  simp [slotCons]

/-- **Admissibility splits into the stratum and the slot constraints.** -/
theorem JAdm_iff_base (s : JSit) :
    J.JAdm s ↔ J.Base s ∧ ∀ c ∈ J.slotCons, J.jholds s c := by
  constructor
  · intro h
    refine ⟨⟨h.dom, h.exist, h.comp, h.rep, fun c hc => ?_, h.typ⟩, fun c hc =>
      h.cons c ((J.mem_slotCons).mp hc).1⟩
    obtain ⟨hc1, hc2⟩ := (J.mem_freeCons).mp hc
    exact (J.jholdsS_slotFree s hc2 _ _).mp (h.cons c hc1)
  · rintro ⟨hb, hs⟩
    refine ⟨hb.dom, hb.exist, hb.comp, hb.rep, fun c hc => ?_, hb.typ⟩
    by_cases h0 : JF.slots c = []
    · exact (J.jholdsS_slotFree s h0 _ _).mp (hb.cons c ((J.mem_freeCons).mpr ⟨hc, h0⟩))
    · exact hs c ((J.mem_slotCons).mpr ⟨hc, h0⟩)

/-- **The stratum does not depend on the supplied meanings or contracts.** -/
theorem base_supply (ms : List Meaning) (ks : List Contract) (s : JSit) :
    ({ J with meanings := ms, contracts := ks } : JInput).Base s ↔ J.Base s :=
  let J' : JInput := { J with meanings := ms, contracts := ks }
  ⟨fun h => ⟨h.dom, h.exist, h.comp, h.rep,
      fun c hc => (J.jholdsS_congr (J' := J') rfl rfl s _ c).mp (h.cons c hc), h.typ⟩,
   fun h => ⟨h.dom, h.exist, h.comp, h.rep,
      fun c hc => (J.jholdsS_congr (J' := J') rfl rfl s _ c).mpr (h.cons c hc), h.typ⟩⟩

/-! ## Repackaging the constraints -/

/-- Admissibility under an arbitrary reading `σ` of the slot instances: the conditions of `JAdm`,
with every constraint read under `σ`. -/
structure AdmUnder (s : JSit) (σ : String → List Nat → Prop) : Prop where
  dom : ∀ d, s.ref d ∈ J.candOf d
  exist : ∀ d x, s.ref d = some x → J.pres.Exists s.G x
  comp : J.pres.Completes s.G
  rep : ∀ r ∈ J.reports, J.reportOK s r
  cons : ∀ c ∈ J.constraints, J.jholdsS s σ c
  typ : J.typingOK s

/-- **The stratum with the slot constraints is admissibility under the reading**: a member of the
stratum that satisfies the constraints reading a slot under `σ` is admissible under `σ`, and
conversely. -/
theorem base_cons_iff (s : JSit) (σ : String → List Nat → Prop) :
    (J.Base s ∧ ∀ c ∈ J.slotCons, J.jholdsS s σ c) ↔ J.AdmUnder s σ := by
  constructor
  · rintro ⟨hb, hs⟩
    refine ⟨hb.dom, hb.exist, hb.comp, hb.rep, fun c hc => ?_, hb.typ⟩
    by_cases h0 : JF.slots c = []
    · exact (J.jholdsS_slotFree s h0 _ _).mp (hb.cons c ((J.mem_freeCons).mpr ⟨hc, h0⟩))
    · exact hs c ((J.mem_slotCons).mpr ⟨hc, h0⟩)
  · intro h
    refine ⟨⟨h.dom, h.exist, h.comp, h.rep, fun c hc => ?_, h.typ⟩, fun c hc =>
      h.cons c ((J.mem_slotCons).mp hc).1⟩
    obtain ⟨hc1, hc2⟩ := (J.mem_freeCons).mp hc
    exact (J.jholdsS_slotFree s hc2 _ _).mp (h.cons c hc1)

theorem admUnder_repackage (cs : List JF)
    (h : ∀ s σ, (∀ c ∈ J.constraints, J.jholdsS s σ c) ↔ (∀ c ∈ cs, J.jholdsS s σ c))
    (s : JSit) (σ : String → List Nat → Prop) :
    ({ J with constraints := cs } : JInput).AdmUnder s σ ↔ J.AdmUnder s σ := by
  have hj : ∀ φ, ({ J with constraints := cs } : JInput).jholdsS s σ φ ↔ J.jholdsS s σ φ :=
    J.jholdsS_congr (J' := { J with constraints := cs }) rfl rfl s σ
  constructor
  · intro a
    exact ⟨a.dom, a.exist, a.comp, a.rep, (h s σ).mpr (fun c hc => (hj c).mp (a.cons c hc)), a.typ⟩
  · intro a
    exact ⟨a.dom, a.exist, a.comp, a.rep, fun c hc => (hj c).mpr ((h s σ).mp a.cons c hc), a.typ⟩

/-! ## Slot instances read and the contracts at them -/

/-- The slot instances read under a reference assignment, by the question and the constraints. -/
def readInsts (ρ : Nat → Option Nat) (q : JQ) : List (String × List Nat) :=
  ((q.pre :: q.body :: J.constraints).flatMap (instsF ρ)).dedup

theorem instsF_sub_read {ρ : Nat → Option Nat} {q : JQ} {φ : JF}
    (hφ : φ ∈ q.pre :: q.body :: J.constraints) {p : String × List Nat} (hp : p ∈ instsF ρ φ) :
    p ∈ J.readInsts ρ q :=
  List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨φ, hφ, hp⟩)

/-- A reading lies within the contracts at every slot instance read at `s`. -/
def WithinAll (s : JSit) (q : JQ) (σ : String → List Nat → Prop) : Prop :=
  ∀ p ∈ J.readInsts s.ref q, ∀ lo hi, J.contractLf p.1 p.2 = some (lo, hi) →
    (lo.holds J.pres s.G s.v → σ p.1 p.2) ∧ (σ p.1 p.2 → hi.holds J.pres s.G s.v)

/-- **The reading space of a joint question**: members are joint situations; readings are slot
valuations; the stratum, the contracts at the instances read, the slot constraints, the answer. -/
noncomputable def listedSpace (q : JQ) : Space JSit (String → List Nat → Prop) Ans where
  base := J.Base
  within := fun s σ => J.WithinAll s q σ
  cons := fun s σ => ∀ c ∈ J.slotCons, J.jholdsS s σ c
  ans := fun s σ => J.jAnsS s q σ

/-- The supplied meanings are faithful on the listed stratum. -/
def ListedSuppliedRelative (q : JQ) : Prop := (J.listedSpace q).Relative J.slotSem

/-- All completion-relative readings give the question one answer field. -/
def ListedInvariant (q : JQ) : Prop := (J.listedSpace q).Invariant

/-- **Completion-relative adequacy of a verdict**: every reading within the contracts at every
member of the listed stratum gives the question the verdict `v`. -/
def ListedAdequate (q : JQ) (v : Verdict) : Prop :=
  ∀ M, (J.listedSpace q).Relative M → (J.listedSpace q).verdict M = v

open Classical in
/-- **The joint verdict is the verdict of the supplied reading** in the reading space. -/
theorem jVerdict_eq_listed (q : JQ) : J.jVerdict q = (J.listedSpace q).verdict J.slotSem := by
  have h : ∀ a, J.JPossible q a ↔ a ∈ (J.listedSpace q).field J.slotSem := by
    intro a
    rw [Space.field_mem_iff]
    constructor
    · rintro ⟨s, hs, he⟩
      obtain ⟨hb, hc⟩ := (J.JAdm_iff_base s).mp hs
      exact ⟨s, hb, hc, he⟩
    · rintro ⟨s, hb, hc, he⟩
      exact ⟨s, (J.JAdm_iff_base s).mpr ⟨hb, hc⟩, he⟩
  unfold jVerdict Space.verdict
  simp only [h]

/-- Under adequacy the joint verdict is the adequate verdict. -/
theorem jVerdict_of_listedAdequate {q : JQ} {v : Verdict} (hs : J.ListedSuppliedRelative q) (h : J.ListedAdequate q v) :
    J.jVerdict q = v := by
  rw [J.jVerdict_eq_listed]; exact h _ hs

/-- **Adequacy with a relative supplied reading is invariance**: some verdict is shared by every
completion-relative reading, the supplied reading among them, iff the supplied reading is
completion-relative and all such readings give one field. -/
theorem exists_listedAdequate_iff (q : JQ) :
    (∃ v, J.ListedSuppliedRelative q ∧ J.ListedAdequate q v) ↔ J.ListedSuppliedRelative q ∧ J.ListedInvariant q := by
  constructor
  · rintro ⟨v, hs, h⟩; exact ⟨hs, Space.invariant_of_verdicts h⟩
  · rintro ⟨hs, hi⟩
    refine ⟨(J.listedSpace q).verdict J.slotSem, hs, fun M hM => ?_⟩
    have hi' : (J.listedSpace q).Invariant := hi
    rw [Space.verdict_of_invariant hi' hM, Space.verdict_of_invariant hi' hs]

/-- **Repackaging changes no family and no answer**: if two constraint lists hold together under
every reading, then under every reading of the slots the two inputs admit the same members
(`listed_repackage_family`) and give them the same answers, so every reading has the same field under
both (`listed_repackage_field`) and the joint verdicts agree (`repackage_jVerdict`).  What can differ is
the stratum, and with it which readings are completion-relative and whether the supplied one is
(`Form.JointSlotsDemo.packaging_listed`). -/
theorem listed_repackage_family (cs : List JF)
    (h : ∀ s σ, (∀ c ∈ J.constraints, J.jholdsS s σ c) ↔ (∀ c ∈ cs, J.jholdsS s σ c))
    (q : JQ) (M : JSit → String → List Nat → Prop) :
    (({ J with constraints := cs } : JInput).listedSpace q).family M = (J.listedSpace q).family M := by
  ext s
  exact ((({ J with constraints := cs } : JInput).base_cons_iff s (M s)).trans
    (J.admUnder_repackage cs h s (M s))).trans (J.base_cons_iff s (M s)).symm

theorem listed_repackage_field (cs : List JF)
    (h : ∀ s σ, (∀ c ∈ J.constraints, J.jholdsS s σ c) ↔ (∀ c ∈ cs, J.jholdsS s σ c))
    (q : JQ) (M : JSit → String → List Nat → Prop) :
    (({ J with constraints := cs } : JInput).listedSpace q).field M = (J.listedSpace q).field M := by
  have hans : ∀ s σ, ({ J with constraints := cs } : JInput).jAnsS s q σ = J.jAnsS s q σ := by
    intro s σ
    have e : ∀ φ, ({ J with constraints := cs } : JInput).jholdsS s σ φ = J.jholdsS s σ φ :=
      fun φ => propext (J.jholdsS_congr (J' := { J with constraints := cs }) rfl rfl s σ φ)
    unfold jAnsS
    have e1 := e q.pre
    have e2 := e q.body
    by_cases h1 : J.jholdsS s σ q.pre
    · rw [ite_eq_left (e1 ▸ h1), ite_eq_left h1]
      by_cases h2 : J.jholdsS s σ q.body
      · rw [ite_eq_left (e2 ▸ h2), ite_eq_left h2]
      · rw [ite_eq_right (fun h => h2 (e2 ▸ h)), ite_eq_right h2]
    · rw [ite_eq_right (fun h => h1 (e1 ▸ h)), ite_eq_right h1]
  unfold Space.field
  rw [J.listed_repackage_family cs h q M]
  congr 1
  funext x
  exact hans x (M x)

theorem repackage_jVerdict (cs : List JF)
    (h : ∀ s σ, (∀ c ∈ J.constraints, J.jholdsS s σ c) ↔ (∀ c ∈ cs, J.jholdsS s σ c)) (q : JQ) :
    ({ J with constraints := cs } : JInput).jVerdict q = J.jVerdict q := by
  rw [jVerdict_eq_listed, jVerdict_eq_listed]
  unfold Space.verdict
  rw [J.listed_repackage_field cs h q]
  rfl

/-! ## The finite expansion: one formula per assignment of the instances read -/

/-- Read the instances of `β` true, every other false. -/
def selLf (β : List (String × List Nat)) (n : String) (args : List Nat) : Lf :=
  if (n, args) ∈ β then .tt else .ff

/-- The reading of `β`. -/
def selσ (β : List (String × List Nat)) : String → List Nat → Prop := fun n args => (n, args) ∈ β

theorem selLf_holds (β : List (String × List Nat)) (G : Comp) (v : Val) (n : String) (args : List Nat) :
    (selLf β n args).holds J.pres G v ↔ selσ β n args := by
  unfold selLf selσ; split <;> simp_all [Lf.holds]

theorem trF_sel (ρ : Nat → Option Nat) (G : Comp) (v : Val) (β : List (String × List Nat)) (φ : JF) :
    J.jholdsS ⟨ρ, G, v⟩ (selσ β) φ ↔ (J.trF ρ (selLf β) φ).holds J.pres G v :=
  J.trF_correct ρ G v _ _ (fun n args => J.selLf_holds β G v n args) φ

/-- The contracts at the instances read, for the reading of `β`. -/
def withinLf (ρ : Nat → Option Nat) (q : JQ) (β : List (String × List Nat)) : Lf :=
  Lf.conj ((J.readInsts ρ q).map (fun p => match J.contractLf p.1 p.2 with
    | some (lo, hi) => if p ∈ β then hi else .not lo
    | none => .tt))

theorem withinLf_iff (ρ : Nat → Option Nat) (G : Comp) (v : Val) (q : JQ) (β : List (String × List Nat)) :
    (J.withinLf ρ q β).holds J.pres G v ↔ J.WithinAll ⟨ρ, G, v⟩ q (selσ β) := by
  simp only [withinLf, Lf.holds_conj, List.mem_map, WithinAll]
  constructor
  · intro h p hp lo hi hc
    have := h _ ⟨p, hp, rfl⟩
    simp only [hc] at this
    by_cases hb : p ∈ β
    · rw [if_pos hb] at this
      exact ⟨fun _ => hb, fun _ => this⟩
    · rw [if_neg hb] at this
      simp only [Lf.holds] at this
      exact ⟨fun hl => absurd hl this, fun h' => absurd h' hb⟩
  · rintro h _ ⟨p, hp, rfl⟩
    cases hc : J.contractLf p.1 p.2 with
    | none => simp [Lf.holds]
    | some lh =>
      obtain ⟨lo, hi⟩ := lh
      have := h p hp lo hi hc
      simp only
      by_cases hb : p ∈ β
      · rw [if_pos hb]; exact this.2 hb
      · rw [if_neg hb]; simp only [Lf.holds]; exact fun hl => hb (this.1 hl)

/-- The slot constraints, for the reading of `β`. -/
def slotConsLf (ρ : Nat → Option Nat) (β : List (String × List Nat)) : Lf :=
  Lf.conj (J.slotCons.map (J.trF ρ (selLf β)))

theorem slotConsLf_iff (ρ : Nat → Option Nat) (G : Comp) (v : Val) (β : List (String × List Nat)) :
    (J.slotConsLf ρ β).holds J.pres G v ↔ ∀ c ∈ J.slotCons, J.jholdsS ⟨ρ, G, v⟩ (selσ β) c := by
  simp only [slotConsLf, Lf.holds_conj, List.mem_map]
  constructor
  · intro h c hc; exact (J.trF_sel ρ G v β c).mpr (h _ ⟨c, hc, rfl⟩)
  · rintro h _ ⟨c, hc, rfl⟩; exact (J.trF_sel ρ G v β c).mp (h c hc)

/-- The question's answer is `a`, for the reading of `β`. -/
def ansIs (ρ : Nat → Option Nat) (q : JQ) (β : List (String × List Nat)) : Ans → Lf
  | .yes => .and (J.trF ρ (selLf β) q.pre) (J.trF ρ (selLf β) q.body)
  | .no => .and (J.trF ρ (selLf β) q.pre) (.not (J.trF ρ (selLf β) q.body))
  | .inapplicable => .not (J.trF ρ (selLf β) q.pre)

theorem ansIs_iff (ρ : Nat → Option Nat) (G : Comp) (v : Val) (q : JQ) (β : List (String × List Nat))
    (a : Ans) : (J.ansIs ρ q β a).holds J.pres G v ↔ J.jAnsS ⟨ρ, G, v⟩ q (selσ β) = a := by
  have hp := J.trF_sel ρ G v β q.pre
  have hb := J.trF_sel ρ G v β q.body
  unfold jAnsS
  by_cases h1 : J.jholdsS ⟨ρ, G, v⟩ (selσ β) q.pre <;>
    by_cases h2 : J.jholdsS ⟨ρ, G, v⟩ (selσ β) q.body <;>
    cases a <;> simp_all [ansIs, Lf.holds]

/-- One assignment `β`: within the contracts, the slot constraints hold, the answer is `a`. -/
def caseLf (ρ : Nat → Option Nat) (q : JQ) (β : List (String × List Nat)) (a : Ans) : Lf :=
  .and (J.withinLf ρ q β) (.and (J.slotConsLf ρ β) (J.ansIs ρ q β a))

/-- **The stratum, as a formula of the engine**: the constraints of the slot-free part. -/
def baseLf (ρ : Nat → Option Nat) : Lf :=
  ({ J with constraints := J.freeCons } : JInput).consLf ρ

theorem base_iff (ρ : Nat → Option Nat) (G : Comp) (v : Val) :
    J.Base ⟨ρ, G, v⟩ ↔ (∀ d, ρ d ∈ J.candOf d) ∧ J.pres.Completes G ∧ (J.baseLf ρ).holds J.pres G v := by
  let J' : JInput := { J with constraints := J.freeCons }
  have hA : J.Base ⟨ρ, G, v⟩ ↔ J'.JAdm ⟨ρ, G, v⟩ := by
    have hj : ∀ c ∈ J.freeCons, (J'.jholds ⟨ρ, G, v⟩ c ↔ J.jholdsS ⟨ρ, G, v⟩ (fun _ _ => False) c) := by
      intro c hc
      have h0 := ((J.mem_freeCons).mp hc).2
      exact ((J.jholds_congr (J' := J') rfl rfl rfl _ c)).trans (J.jholdsS_slotFree _ h0 _ _)
    have ht : J'.typingOK ⟨ρ, G, v⟩ ↔ J.typingOK ⟨ρ, G, v⟩ :=
      J.typingOK_congr (J' := J') rfl rfl rfl rfl _
    constructor
    · intro h
      exact ⟨h.dom, h.exist, h.comp, h.rep, fun c hc => (hj c hc).mpr (h.cons c hc), ht.mpr h.typ⟩
    · intro h
      exact ⟨h.dom, h.exist, h.comp, h.rep, fun c hc => (hj c hc).mp (h.cons c hc), ht.mp h.typ⟩
  exact hA.trans (J'.JAdm_iff ρ G v)

/-- Some assignment of the instances read realizes `a` at a member of the stratum. -/
def listedPossibleLf (ρ : Nat → Option Nat) (q : JQ) (a : Ans) : Lf :=
  .and (J.baseLf ρ) (Lf.disj ((J.readInsts ρ q).sublists.map (fun β => J.caseLf ρ q β a)))

/-- Every assignment within the contracts satisfies the slot constraints and gives `a`. -/
def listedForcedLf (ρ : Nat → Option Nat) (q : JQ) (a : Ans) : Lf :=
  .and (J.baseLf ρ) (Lf.conj ((J.readInsts ρ q).sublists.map (fun β =>
    Lf.imp (J.withinLf ρ q β) (.and (J.slotConsLf ρ β) (J.ansIs ρ q β a)))))

/-- The supplied meaning leaves its contract at some instance read, at a member of the stratum. -/
def listedUnfaithfulLf (ρ : Nat → Option Nat) (q : JQ) : Lf :=
  .and (J.baseLf ρ) (Lf.disj ((J.readInsts ρ q).map J.badLf))

def listedPossibleB (q : JQ) (a : Ans) : Bool := J.refChoices.any (fun l => J.pres.sat (J.listedPossibleLf (rhoOf l) q a))
def listedForcedB (q : JQ) (a : Ans) : Bool := J.refChoices.any (fun l => J.pres.sat (J.listedForcedLf (rhoOf l) q a))
def listedUnfaithfulB (q : JQ) : Bool := J.refChoices.any (fun l => J.pres.sat (J.listedUnfaithfulLf (rhoOf l) q))

/-! ### Every reading is represented by an assignment of the instances read -/

open Classical in
/-- The assignment of a reading on the instances read. -/
noncomputable def assignOf (ρ : Nat → Option Nat) (q : JQ) (σ : String → List Nat → Prop) :
    List (String × List Nat) :=
  (J.readInsts ρ q).filter (fun p => decide (σ p.1 p.2))

theorem assignOf_mem (ρ : Nat → Option Nat) (q : JQ) (σ : String → List Nat → Prop) :
    J.assignOf ρ q σ ∈ (J.readInsts ρ q).sublists :=
  List.mem_sublists.mpr List.filter_sublist

theorem assignOf_agree (ρ : Nat → Option Nat) (q : JQ) (σ : String → List Nat → Prop)
    {p : String × List Nat} (hp : p ∈ J.readInsts ρ q) : selσ (J.assignOf ρ q σ) p.1 p.2 ↔ σ p.1 p.2 := by
  simp [selσ, assignOf, List.mem_filter, hp]

theorem within_assign (ρ : Nat → Option Nat) (G : Comp) (v : Val) (q : JQ) (σ : String → List Nat → Prop) :
    J.WithinAll ⟨ρ, G, v⟩ q σ ↔ J.WithinAll ⟨ρ, G, v⟩ q (selσ (J.assignOf ρ q σ)) := by
  unfold WithinAll
  constructor
  · intro h p hp lo hi hc
    rw [J.assignOf_agree ρ q σ hp]; exact h p hp lo hi hc
  · intro h p hp lo hi hc
    rw [← J.assignOf_agree ρ q σ hp]; exact h p hp lo hi hc

theorem jholdsS_assign (ρ : Nat → Option Nat) (G : Comp) (v : Val) (q : JQ) (σ : String → List Nat → Prop)
    {φ : JF} (hφ : φ ∈ q.pre :: q.body :: J.constraints) :
    J.jholdsS ⟨ρ, G, v⟩ σ φ ↔ J.jholdsS ⟨ρ, G, v⟩ (selσ (J.assignOf ρ q σ)) φ :=
  J.jholdsS_local _ φ (fun p hp => (J.assignOf_agree ρ q σ (J.instsF_sub_read hφ hp)).symm)

theorem cons_assign (ρ : Nat → Option Nat) (G : Comp) (v : Val) (q : JQ) (σ : String → List Nat → Prop) :
    (∀ c ∈ J.slotCons, J.jholdsS ⟨ρ, G, v⟩ σ c) ↔
      ∀ c ∈ J.slotCons, J.jholdsS ⟨ρ, G, v⟩ (selσ (J.assignOf ρ q σ)) c := by
  constructor
  · intro h c hc
    exact (J.jholdsS_assign ρ G v q σ (by
      simp [((J.mem_slotCons).mp hc).1])).mp (h c hc)
  · intro h c hc
    exact (J.jholdsS_assign ρ G v q σ (by
      simp [((J.mem_slotCons).mp hc).1])).mpr (h c hc)

theorem ans_assign (ρ : Nat → Option Nat) (G : Comp) (v : Val) (q : JQ) (σ : String → List Nat → Prop) :
    J.jAnsS ⟨ρ, G, v⟩ q σ = J.jAnsS ⟨ρ, G, v⟩ q (selσ (J.assignOf ρ q σ)) := by
  have e1 := J.jholdsS_assign ρ G v q σ (φ := q.pre) (by simp)
  have e2 := J.jholdsS_assign ρ G v q σ (φ := q.body) (by simp)
  unfold jAnsS
  by_cases h1 : J.jholdsS ⟨ρ, G, v⟩ σ q.pre <;> by_cases h2 : J.jholdsS ⟨ρ, G, v⟩ σ q.body
  · rw [if_pos h1, if_pos h2, if_pos (e1.mp h1), if_pos (e2.mp h2)]
  · rw [if_pos h1, if_neg h2, if_pos (e1.mp h1), if_neg (fun h => h2 (e2.mpr h))]
  · rw [if_neg h1, if_neg (fun h => h1 (e1.mpr h))]
  · rw [if_neg h1, if_neg (fun h => h1 (e1.mpr h))]

/-! ### The three tests are exact -/

theorem listedPossibleB_iff (hs : J.pres.struct = true) (q : JQ) (a : Ans) :
    J.listedPossibleB q a = true ↔ (J.listedSpace q).Possible a := by
  unfold listedPossibleB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨l, hl, h⟩
    rw [J.pres.sat_iff hs] at h
    obtain ⟨G, v, hG, hb, hd⟩ := h
    rw [Lf.holds_disj] at hd
    obtain ⟨_, hmem, hc⟩ := hd
    obtain ⟨β, -, rfl⟩ := List.mem_map.mp hmem
    simp only [caseLf, Lf.holds] at hc
    refine ⟨⟨rhoOf l, G, v⟩, (J.base_iff _ G v).mpr ⟨J.rhoOf_dom hl, hG, hb⟩, selσ β,
      (J.withinLf_iff _ G v q β).mp hc.1, (J.slotConsLf_iff _ G v β).mp hc.2.1,
      (J.ansIs_iff _ G v q β a).mp hc.2.2⟩
  · rintro ⟨⟨ρ, G, v⟩, hb, σ, hw, hc, he⟩
    obtain ⟨hdom, hG, hbl⟩ := (J.base_iff ρ G v).mp hb
    obtain ⟨hl, hρ⟩ := J.rho_mem hdom
    refine ⟨_, hl, ?_⟩
    rw [hρ, J.pres.sat_iff hs]
    refine ⟨G, v, hG, hbl, ?_⟩
    rw [Lf.holds_disj]
    refine ⟨_, List.mem_map.mpr ⟨J.assignOf ρ q σ, J.assignOf_mem ρ q σ, rfl⟩, ?_⟩
    simp only [caseLf, Lf.holds]
    exact ⟨(J.withinLf_iff ρ G v q _).mpr ((J.within_assign ρ G v q σ).mp hw),
      (J.slotConsLf_iff ρ G v _).mpr ((J.cons_assign ρ G v q σ).mp hc),
      (J.ansIs_iff ρ G v q _ a).mpr ((J.ans_assign ρ G v q σ).symm.trans he)⟩

theorem listedForcedB_iff (hs : J.pres.struct = true) (q : JQ) (a : Ans) :
    J.listedForcedB q a = true ↔ (J.listedSpace q).Forced a := by
  unfold listedForcedB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨l, hl, h⟩
    rw [J.pres.sat_iff hs] at h
    obtain ⟨G, v, hG, hb, hall⟩ := h
    rw [Lf.holds_conj] at hall
    refine ⟨⟨rhoOf l, G, v⟩, (J.base_iff _ G v).mpr ⟨J.rhoOf_dom hl, hG, hb⟩, fun σ hw => ?_⟩
    have hi := hall _ (List.mem_map.mpr ⟨J.assignOf (rhoOf l) q σ, J.assignOf_mem _ q σ, rfl⟩)
    rw [Lf.holds_imp] at hi
    have hk := hi ((J.withinLf_iff _ G v q _).mpr ((J.within_assign _ G v q σ).mp hw))
    simp only [Lf.holds] at hk
    exact ⟨(J.cons_assign _ G v q σ).mpr ((J.slotConsLf_iff _ G v _).mp hk.1),
      (J.ans_assign _ G v q σ).trans ((J.ansIs_iff _ G v q _ a).mp hk.2)⟩
  · rintro ⟨⟨ρ, G, v⟩, hb, hf⟩
    obtain ⟨hdom, hG, hbl⟩ := (J.base_iff ρ G v).mp hb
    obtain ⟨hl, hρ⟩ := J.rho_mem hdom
    refine ⟨_, hl, ?_⟩
    rw [hρ, J.pres.sat_iff hs]
    refine ⟨G, v, hG, hbl, ?_⟩
    rw [Lf.holds_conj]
    intro x hx
    obtain ⟨β, -, rfl⟩ := List.mem_map.mp hx
    rw [Lf.holds_imp]
    intro hw
    obtain ⟨hc, he⟩ := hf (selσ β) ((J.withinLf_iff ρ G v q β).mp hw)
    simp only [Lf.holds]
    exact ⟨(J.slotConsLf_iff ρ G v β).mpr hc, (J.ansIs_iff ρ G v q β a).mpr he⟩

/-- `badLf` over any list of instances. -/
theorem badLf_list_iff (ρ : Nat → Option Nat) (G : Comp) (v : Val) (ps : List (String × List Nat)) :
    (Lf.disj (ps.map J.badLf)).holds J.pres G v ↔
      ∃ p ∈ ps, ∃ lo hi, J.contractLf p.1 p.2 = some (lo, hi) ∧
        ¬ ((lo.holds J.pres G v → J.slotSem ⟨ρ, G, v⟩ p.1 p.2) ∧
            (J.slotSem ⟨ρ, G, v⟩ p.1 p.2 → hi.holds J.pres G v)) := by
  simp only [Lf.holds_disj, List.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hb⟩
    unfold badLf at hb
    cases hc : J.contractLf p.1 p.2 with
    | none => simp [hc, Lf.holds] at hb
    | some lh =>
      obtain ⟨lo, hi⟩ := lh
      simp only [hc, Lf.holds] at hb
      refine ⟨p, hp, lo, hi, hc, fun ⟨h1, h2⟩ => ?_⟩
      rcases hb with ⟨hl, hm⟩ | ⟨hm, hh⟩
      · exact hm ((J.slotSupplied_holds ρ G v _ _).2 (h1 hl))
      · exact hh (h2 ((J.slotSupplied_holds ρ G v _ _).1 hm))
  · rintro ⟨p, hp, lo, hi, hc, hn⟩
    refine ⟨_, ⟨p, hp, rfl⟩, ?_⟩
    simp only [badLf, hc, Lf.holds]
    by_contra hb
    simp only [not_or, not_and, not_not] at hb
    exact hn ⟨fun hl => (J.slotSupplied_holds ρ G v _ _).1 (hb.1 hl),
      fun hs => Classical.byContradiction (fun hh => hh (hb.2 ((J.slotSupplied_holds ρ G v _ _).2 hs)))⟩

theorem listedUnfaithfulB_iff (hs : J.pres.struct = true) (q : JQ) :
    J.listedUnfaithfulB q = true ↔ ¬ J.ListedSuppliedRelative q := by
  unfold listedUnfaithfulB ListedSuppliedRelative Space.Relative
  rw [List.any_eq_true]
  constructor
  · rintro ⟨l, hl, h⟩ hrel
    rw [J.pres.sat_iff hs] at h
    obtain ⟨G, v, hG, hb, hd⟩ := h
    obtain ⟨p, hp, lo, hi, hc, hn⟩ := (J.badLf_list_iff _ G v _).mp hd
    exact hn (hrel ⟨rhoOf l, G, v⟩ ((J.base_iff _ G v).mpr ⟨J.rhoOf_dom hl, hG, hb⟩) p hp lo hi hc)
  · intro hn
    simp only [not_forall] at hn
    obtain ⟨⟨ρ, G, v⟩, hb, hw⟩ := hn
    obtain ⟨hdom, hG, hbl⟩ := (J.base_iff ρ G v).mp hb
    obtain ⟨hl, hρ⟩ := J.rho_mem hdom
    refine ⟨_, hl, ?_⟩
    rw [hρ, J.pres.sat_iff hs]
    refine ⟨G, v, hG, hbl, (J.badLf_list_iff ρ G v _).mpr ?_⟩
    simp only [listedSpace, WithinAll, not_forall] at hw
    obtain ⟨p, hp, lo, hi, hc, hn⟩ := hw
    exact ⟨p, hp, lo, hi, hc, hn⟩


/-! ## Supply gates over every slot instance read -/

/-- The domain slots the question and the constraints use. -/
def allSlots (q : JQ) : List String := ((q.pre :: q.body :: J.constraints).flatMap JF.slots).dedup

/-- The slots used without a contract. -/
def uncontracted (q : JQ) : List String := (J.allSlots q).filter (fun n => (J.contractOf n).isNone)

/-- The instances read whose contract does not instantiate, over all reference assignments. -/
def unusableAll (q : JQ) : List (String × List Nat) :=
  (J.refChoices.flatMap (fun l => (J.readInsts (rhoOf l) q).filter
    (fun p => (J.contractLf p.1 p.2).isNone))).dedup

/-- The memberships the contract bounds read, at every instance read. -/
def contractMemAll (q : JQ) : List (Nat × String) :=
  J.refChoices.flatMap (fun l => (J.readInsts (rhoOf l) q).flatMap (fun p =>
    match J.contractLf p.1 p.2 with
    | some (lo, hi) => (Lf.and lo hi).memOf
    | none => []))

/-- Memberships read by contract bounds without type content, named as `needs` names them. -/
def contractNeedsAll (q : JQ) : List JNeed :=
  let base := (J.contractMemAll q).filterMap (fun p =>
    if J.hasEntry p.1 p.2 then none else some (J.missingEntry p.1 p.2))
  (base ++ base.flatMap J.supNeed).dedup

/-! ## Diagnostics: where the supplied meaning leaves its contract, and where the contract is open -/

/-- The contract leaves the reading of `p` open here: its lower bound fails and its upper bound
holds, or no contract instantiates at `p`. -/
def openLf (p : String × List Nat) : Lf :=
  match J.contractLf p.1 p.2 with
  | some (lo, hi) => .and (.not lo) hi
  | none => .tt

/-- The contract leaves the reading of `p` open at `s`. -/
def OpenAt (s : JSit) (p : String × List Nat) : Prop :=
  ∀ lo hi, J.contractLf p.1 p.2 = some (lo, hi) → ¬ lo.holds J.pres s.G s.v ∧ hi.holds J.pres s.G s.v

theorem openLf_holds (s : JSit) (p : String × List Nat) :
    (J.openLf p).holds J.pres s.G s.v ↔ J.OpenAt s p := by
  unfold openLf OpenAt
  cases hc : J.contractLf p.1 p.2 with
  | none => simp [Lf.holds]
  | some lh =>
    obtain ⟨lo, hi⟩ := lh
    simp only [Lf.holds, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro h lo' hi' ⟨rfl, rfl⟩; exact h
    · intro h; exact h lo hi ⟨rfl, rfl⟩

/-- The instances read, under some reference assignment, at which the formula `x p` holds at a
member of the listed stratum. -/
def listedWhere (q : JQ) (x : String × List Nat → Lf) : List (String × List Nat) :=
  (J.refChoices.flatMap (fun l => (J.readInsts (rhoOf l) q).filter
    (fun p => J.pres.sat (.and (J.baseLf (rhoOf l)) (x p))))).dedup

theorem mem_listedWhere (hs : J.pres.struct = true) (q : JQ) (x : String × List Nat → Lf)
    (p : String × List Nat) :
    p ∈ J.listedWhere q x ↔
      ∃ s, J.Base s ∧ p ∈ J.readInsts s.ref q ∧ (x p).holds J.pres s.G s.v := by
  unfold listedWhere
  simp only [List.mem_dedup, List.mem_flatMap, List.mem_filter]
  constructor
  · rintro ⟨l, hl, hp, hsat⟩
    rw [J.pres.sat_iff hs] at hsat
    obtain ⟨G, v, hG, hbl, hx⟩ := hsat
    exact ⟨⟨rhoOf l, G, v⟩, (J.base_iff (rhoOf l) G v).mpr ⟨J.rhoOf_dom hl, hG, hbl⟩, hp, hx⟩
  · rintro ⟨⟨ρ, G, v⟩, hb, hp, hx⟩
    obtain ⟨hdom, hG, hbl⟩ := (J.base_iff ρ G v).mp hb
    obtain ⟨hl, hρ⟩ := J.rho_mem hdom
    refine ⟨_, hl, ?_, ?_⟩
    · rw [hρ]; exact hp
    · rw [hρ, J.pres.sat_iff hs]; exact ⟨G, v, hG, hbl, hx⟩

/-- **The culprits on the listed stratum**: the instances read at which the supplied meaning leaves
its contract at a member of the stratum. -/
def listedUnfaithfulInsts (q : JQ) : List (String × List Nat) := J.listedWhere q J.badLf

theorem mem_listedUnfaithfulInsts (hs : J.pres.struct = true) (q : JQ) (p : String × List Nat) :
    p ∈ J.listedUnfaithfulInsts q ↔
      ∃ s, J.Base s ∧ p ∈ J.readInsts s.ref q ∧ ∃ lo hi, J.contractLf p.1 p.2 = some (lo, hi) ∧
        ¬ ((lo.holds J.pres s.G s.v → J.slotSem s p.1 p.2) ∧ (J.slotSem s p.1 p.2 → hi.holds J.pres s.G s.v)) := by
  rw [listedUnfaithfulInsts, J.mem_listedWhere hs]
  constructor
  · rintro ⟨s, hb, hp, hx⟩; exact ⟨s, hb, hp, (J.badLf_holds s.ref s.G s.v p).mp hx⟩
  · rintro ⟨s, hb, hp, hx⟩; exact ⟨s, hb, hp, (J.badLf_holds s.ref s.G s.v p).mpr hx⟩

/-- The supplied meaning is faithful on the listed stratum iff there is no culprit. -/
theorem listedUnfaithfulInsts_nil_iff (hs : J.pres.struct = true) (q : JQ) :
    J.listedUnfaithfulInsts q = [] ↔ J.ListedSuppliedRelative q := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h s hb p hp lo hi hc
    by_contra hn
    exact h p ((J.mem_listedUnfaithfulInsts hs q p).mpr ⟨s, hb, hp, lo, hi, hc, hn⟩)
  · intro hr p hp
    obtain ⟨s, hb, hp', lo, hi, hc, hn⟩ := (J.mem_listedUnfaithfulInsts hs q p).mp hp
    exact hn (hr s hb p hp' lo hi hc)

/-- The instances read whose contract leaves the reading open at a member of the listed stratum. -/
def listedOpenInsts (q : JQ) : List (String × List Nat) := J.listedWhere q J.openLf

/-- The outcomes of a completion-relative analysis, pairwise distinct:

| outcome | meaning |
|---|---|
| `malformed` / `blocked` | malformed declarations or question; a missing meaning, type content or binding |
| `noContract names` | a slot that must be read has no contract |
| `unusableContract ps` | a contract does not instantiate at a slot instance that must be read |
| `blocked` (again) | a contract bound or a supplied meaning that must be read reads a membership without type content |
| `unfaithful ps` | the culprits: the slot instances at which the supplied meaning leaves its contract where the standard asks for it, each a witnessed departure |
| `unresolvedMeaning ps as` | the answers `as` are realized by one completion-relative reading and excluded by another; `ps` are the instances whose contract leaves the reading open where it matters — readings agreeing there agree on the answer field |
| `adequate v` | the supplied meaning is faithful where the standard asks, every completion-relative reading gives `v`, and `v` is the joint verdict |

Neither `unfaithful` nor `unresolvedMeaning` names a slot merely because it is mentioned.
-/
inductive SlotAdqOut where
  | malformed (why : String)
  | blocked (ns : List JNeed)
  | noContract (names : List String)
  | unusableContract (ps : List (String × List Nat))
  /-- `culprits`: the instances at which the supplied meaning leaves its contract -/
  | unfaithful (culprits : List (String × List Nat))
  /-- `latitude`: the instances whose contract leaves the reading open where it matters;
  `contested`: the answers realized by one completion-relative reading and excluded by another -/
  | unresolvedMeaning (latitude : List (String × List Nat)) (contested : List Ans)
  | adequate (v : Verdict)
  deriving DecidableEq, Repr

/-- The kind of an outcome: its constructor, with the verdict of an adequate outcome. -/
inductive SlotAdqKind where
  | malformed | blocked | noContract | unusableContract | unfaithful | unresolvedMeaning
  | adequate (v : Verdict)
  deriving DecidableEq, Repr

def SlotAdqOut.kind : SlotAdqOut → SlotAdqKind
  | .malformed _ => .malformed
  | .blocked _ => .blocked
  | .noContract _ => .noContract
  | .unusableContract _ => .unusableContract
  | .unfaithful _ => .unfaithful
  | .unresolvedMeaning _ _ => .unresolvedMeaning
  | .adequate v => .adequate v

/-- The possible answers, decided. -/
def listedPossibleP (q : JQ) : Poss := ⟨J.listedPossibleB q .yes, J.listedPossibleB q .no, J.listedPossibleB q .inapplicable⟩

/-- The answers possible under some reading and not forced at any member. -/
def listedContested (q : JQ) : List Ans :=
  [Ans.yes, .no, .inapplicable].filter (fun a => (J.listedPossibleP q).has a && !J.listedForcedB q a)

/-- **The adequacy analysis under completion-relative readings**: supply, faithfulness of the
supplied meaning on the stratum, then the exact criterion. -/
def listedAdequacy (q : JQ) : SlotAdqOut :=
  if !(J.wf && J.qOK q) then .malformed (J.whyMalformed q)
  else if !(J.needs q).isEmpty then .blocked (J.needs q)
  else if !(J.uncontracted q).isEmpty then .noContract (J.uncontracted q)
  else if !(J.unusableAll q).isEmpty then .unusableContract (J.unusableAll q)
  else if !(J.contractNeedsAll q).isEmpty then .blocked (J.contractNeedsAll q)
  else if J.listedUnfaithfulB q then .unfaithful (J.listedUnfaithfulInsts q)
  else if !(J.listedContested q).isEmpty then .unresolvedMeaning (J.listedOpenInsts q) (J.listedContested q)
  else .adequate (Verdict.ofPoss (J.listedPossibleP q))

/-! ## The guarantees -/

theorem listedPossibleP_has (hs : J.pres.struct = true) (q : JQ) (a : Ans) :
    (J.listedPossibleP q).has a = true ↔ (J.listedSpace q).Possible a := by
  cases a <;> exact J.listedPossibleB_iff hs q _

open Classical in
theorem listedPossibleP_eq (hs : J.pres.struct = true) (q : JQ) :
    J.listedPossibleP q = ⟨decide ((J.listedSpace q).Possible .yes), decide ((J.listedSpace q).Possible .no),
      decide ((J.listedSpace q).Possible .inapplicable)⟩ := by
  have e : ∀ a, (J.listedPossibleP q).has a = decide ((J.listedSpace q).Possible a) := fun a => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact J.listedPossibleP_has hs q a
  have e1 : J.listedPossibleB q .yes = decide ((J.listedSpace q).Possible .yes) := e .yes
  have e2 : J.listedPossibleB q .no = decide ((J.listedSpace q).Possible .no) := e .no
  have e3 : J.listedPossibleB q .inapplicable = decide ((J.listedSpace q).Possible .inapplicable) := e .inapplicable
  unfold listedPossibleP
  rw [e1, e2, e3]

theorem mem_listedContested (hs : J.pres.struct = true) (q : JQ) (a : Ans) :
    a ∈ J.listedContested q ↔ (J.listedSpace q).Possible a ∧ ¬ (J.listedSpace q).Forced a := by
  have hm : a ∈ [Ans.yes, .no, .inapplicable] := by cases a <;> simp
  simp only [listedContested, List.mem_filter, hm, true_and, Bool.and_eq_true, Bool.not_eq_true',
    J.listedPossibleP_has hs, ← Bool.not_eq_true, J.listedForcedB_iff hs]

theorem listedContested_nil_iff (hs : J.pres.struct = true) (q : JQ) :
    J.listedContested q = [] ↔ J.ListedInvariant q := by
  rw [ListedInvariant, Space.invariant_iff]
  constructor
  · intro h a hp
    by_contra hf
    have := (J.mem_listedContested hs q a).mpr ⟨hp, hf⟩
    rw [h] at this; cases this
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨hp, hf⟩ := (J.mem_listedContested hs q a).mp ha
    exact hf (h a hp)

/-- The gates passed before the semantic stages. -/
structure Supplied (q : JQ) : Prop where
  wf : J.wf = true
  qok : J.qOK q = true
  needs : J.needs q = []
  contracts : J.uncontracted q = []
  usable : J.unusableAll q = []
  contractNeeds : J.contractNeedsAll q = []

theorem listedAdequacy_supplied {q : JQ} {o : SlotAdqOut} (h : J.listedAdequacy q = o)
    (ho : (∃ ns, o = .unfaithful ns) ∨ (∃ ns cs, o = .unresolvedMeaning ns cs) ∨ ∃ v, o = .adequate v) :
    J.Supplied q := by
  unfold listedAdequacy at h
  split at h
  · subst h; rcases ho with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  rename_i hw
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hw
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
  simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, not_not] at hn hc hu hk
  exact ⟨hw.1, hw.2, hn, hc, hu, hk⟩

/-- **Soundness**: an adequate verdict is certified under every completion-relative reading, the
supplied meaning is faithful on the stratum, and the verdict is the joint verdict. -/
theorem listedAdequacy_sound {q : JQ} {v : Verdict} (h : J.listedAdequacy q = .adequate v) :
    J.ListedSuppliedRelative q ∧ J.ListedInvariant q ∧ J.ListedAdequate q v ∧ v = J.jVerdict q := by
  have hsup := J.listedAdequacy_supplied h (Or.inr (Or.inr ⟨v, rfl⟩))
  have hs := J.wf_struct hsup.wf
  unfold listedAdequacy at h
  simp only [hsup.wf, hsup.qok, hsup.needs, hsup.contracts, hsup.usable, hsup.contractNeeds,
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
  have hrel : J.ListedSuppliedRelative q := by
    by_contra hn; exact hu ((J.listedUnfaithfulB_iff hs q).mpr hn)
  have hinv : J.ListedInvariant q := (J.listedContested_nil_iff hs q).mp hc
  have hadq : J.ListedAdequate q (Verdict.ofPoss (J.listedPossibleP q)) := by
    intro M hM
    rw [Space.verdict_of_invariant hinv hM, J.listedPossibleP_eq hs q]
    rfl
  exact ⟨hrel, hinv, hadq, (J.jVerdict_of_listedAdequate hrel hadq).symm⟩

/-- **`unfaithful` names exactly the culprits**: the supplied meaning is not faithful on the listed
stratum, and the instances named are those read at which it leaves its contract at a member of the
stratum — each a witnessed departure, and every departure named. -/
theorem listedAdequacy_unfaithful {q : JQ} {ps : List (String × List Nat)}
    (h : J.listedAdequacy q = .unfaithful ps) :
    ¬ J.ListedSuppliedRelative q ∧ ps = J.listedUnfaithfulInsts q ∧ ps ≠ [] := by
  have hsup := J.listedAdequacy_supplied h (Or.inl ⟨ps, rfl⟩)
  have hs := J.wf_struct hsup.wf
  unfold listedAdequacy at h
  simp only [hsup.wf, hsup.qok, hsup.needs, hsup.contracts, hsup.usable, hsup.contractNeeds,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false, List.isEmpty_nil] at h
  split at h
  · rename_i hu
    simp only [SlotAdqOut.unfaithful.injEq] at h
    subst h
    have hn := (J.listedUnfaithfulB_iff hs q).mp hu
    exact ⟨hn, rfl, fun he => hn ((J.listedUnfaithfulInsts_nil_iff hs q).mp he)⟩
  split at h <;> cases h

/-- **An unresolved meaning is a genuine dependence on the reading**: each contested answer is in
the field of one completion-relative reading and not in the field of another. -/
theorem listedAdequacy_unresolved {q : JQ} {ns : List (String × List Nat)} {cs : List Ans}
    (h : J.listedAdequacy q = .unresolvedMeaning ns cs) :
    J.ListedSuppliedRelative q ∧ ¬ J.ListedInvariant q ∧ cs ≠ [] ∧
      ∀ a ∈ cs, ∃ M M', (J.listedSpace q).Relative M ∧ (J.listedSpace q).Relative M' ∧
        a ∈ (J.listedSpace q).field M ∧ a ∉ (J.listedSpace q).field M' := by
  have hsup := J.listedAdequacy_supplied h (Or.inr (Or.inl ⟨ns, cs, rfl⟩))
  have hs := J.wf_struct hsup.wf
  unfold listedAdequacy at h
  simp only [hsup.wf, hsup.qok, hsup.needs, hsup.contracts, hsup.usable, hsup.contractNeeds,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false, List.isEmpty_nil] at h
  split at h
  · cases h
  rename_i hu
  split at h
  · rename_i hc
    simp only [SlotAdqOut.unresolvedMeaning.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc
    refine ⟨?_, ?_, hc, ?_⟩
    · by_contra hn; exact hu ((J.listedUnfaithfulB_iff hs q).mpr hn)
    · intro hi; exact hc ((J.listedContested_nil_iff hs q).mpr hi)
    · intro a ha
      obtain ⟨hp, hf⟩ := (J.mem_listedContested hs q a).mp ha
      exact Space.contested hp hf
  · cases h

/-- **Completeness**: with the supplies in place, a faithful supplied meaning and completion-relative
invariance, the analysis answers, with the joint verdict. -/
theorem listedAdequacy_complete {q : JQ} (hsup : J.Supplied q) (hrel : J.ListedSuppliedRelative q)
    (hinv : J.ListedInvariant q) : J.listedAdequacy q = .adequate (J.jVerdict q) := by
  have hs := J.wf_struct hsup.wf
  have hu : J.listedUnfaithfulB q = false := by
    cases e : J.listedUnfaithfulB q
    · rfl
    · exact absurd hrel ((J.listedUnfaithfulB_iff hs q).mp e)
  have hc : J.listedContested q = [] := (J.listedContested_nil_iff hs q).mpr hinv
  have hres : J.listedAdequacy q = .adequate (Verdict.ofPoss (J.listedPossibleP q)) := by
    unfold listedAdequacy
    simp [hsup.wf, hsup.qok, hsup.needs, hsup.contracts, hsup.usable, hsup.contractNeeds, hu, hc]
  rw [hres, (J.listedAdequacy_sound hres).2.2.2]

/-- **The analysis decides its domain**: it answers iff the supplies are in place, the supplied
meaning is faithful on the stratum, and completion-relative invariance holds. -/
theorem listedAdequacy_answers_iff (q : JQ) :
    (∃ v, J.listedAdequacy q = .adequate v) ↔
      J.Supplied q ∧ J.ListedSuppliedRelative q ∧ J.ListedInvariant q := by
  constructor
  · rintro ⟨v, h⟩
    obtain ⟨h1, h2, -, -⟩ := J.listedAdequacy_sound h
    exact ⟨J.listedAdequacy_supplied h (Or.inr (Or.inr ⟨v, rfl⟩)), h1, h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨_, J.listedAdequacy_complete h1 h2 h3⟩

/-- **The analysis decides adequacy on supplied questions**: it answers iff the supplies are in
place and some verdict is completion-relative adequate with the supplied reading relative. -/
theorem listedAdequacy_decides (q : JQ) :
    (∃ v, J.listedAdequacy q = .adequate v) ↔
      J.Supplied q ∧ ∃ v, J.ListedSuppliedRelative q ∧ J.ListedAdequate q v := by
  rw [J.listedAdequacy_answers_iff, J.exists_listedAdequate_iff]

/-! ## The three-way distinction is preserved under every reading -/

theorem listedAdequacy_noAdmissible {q : JQ} (h : J.listedAdequacy q = .adequate .noAdmissible) :
    ∀ M, (J.listedSpace q).Relative M → (J.listedSpace q).family M = ∅ := fun M hM =>
  Space.verdict_noAdmissible_iff.mp ((J.listedAdequacy_sound h).2.2.1 M hM)

theorem listedAdequacy_determined {q : JQ} {a : Ans} (h : J.listedAdequacy q = .adequate (.determined a)) :
    ∀ M, (J.listedSpace q).Relative M → (J.listedSpace q).field M = {a} := fun M hM =>
  Space.verdict_determined_iff.mp ((J.listedAdequacy_sound h).2.2.1 M hM)

/-! ## Uniform rules: one formula per slot, evaluated member by member -/

/-- **The reading of one rule per slot**: the formula supplied for `n`, instantiated at the
arguments and evaluated in the member.  The vocabulary is Book I's meaning grammar `SF Arg`
(quantifier-free; route, existence, attribute and membership atoms over argument positions and
declared referents); an instance whose formula names an argument position it lacks reads false. -/
def ruleReading (Φ : String → Option (SF Arg)) (s : JSit) (n : String) (args : List Nat) : Prop :=
  ∃ ψ, (Φ n).bind (SF.inst (argF args)) = some ψ ∧ ψ.holds J.pres s.G s.v

/-- The supplied meaning is the rule reading of the supplied formulas. -/
theorem slotSem_eq_rule : J.slotSem = J.ruleReading J.meaningOf := rfl

/-- **A rule sees a member only through its completion and its valuation**: one formula can have
different extensions in different members, but members with the same completion and valuation get
the same extension.  Reference is invisible to it. -/
theorem ruleReading_factors (Φ : String → Option (SF Arg)) :
    Space.Factors (fun s : JSit => (s.G, s.v)) (J.ruleReading Φ) :=
  ⟨fun gv n args => ∃ ψ, (Φ n).bind (SF.inst (argF args)) = some ψ ∧ ψ.holds J.pres gv.1 gv.2,
    fun _ => rfl⟩

/-- **Faithful rules are completion-relative readings**, so under completion-relative invariance
every faithful assignment of rules gives the joint verdict. -/
theorem listed_rule_verdict {q : JQ} {v : Verdict} (hrel : J.ListedSuppliedRelative q) (h : J.ListedAdequate q v)
    (Φ : String → Option (SF Arg)) (hΦ : (J.listedSpace q).Relative (J.ruleReading Φ)) :
    (J.listedSpace q).verdict (J.ruleReading Φ) = J.jVerdict q := by
  rw [h _ hΦ, J.jVerdict_of_listedAdequate hrel h]

/-! ## The finite expansion -/

/-- The assignments examined per reference assignment: `2 ^ k` for the `k` distinct instances
read. -/
theorem expansion_length (ρ : Nat → Option Nat) (q : JQ) :
    (J.readInsts ρ q).sublists.length = 2 ^ (J.readInsts ρ q).length :=
  List.length_sublists _


theorem slots_occ : ∀ (φ : JF) {n : String}, n ∈ JF.slots φ → ∃ Ds, (n, Ds) ∈ JF.slotOccs φ
  | .slot m Ds, n, h => by simp [JF.slots] at h; subst h; exact ⟨Ds, by simp [JF.slotOccs]⟩
  | .not p, n, h => slots_occ p h
  | .and p q, n, h => by
    simp only [JF.slots, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨Ds, hD⟩ := slots_occ p h; exact ⟨Ds, by simp [JF.slotOccs, hD]⟩
    · obtain ⟨Ds, hD⟩ := slots_occ q h; exact ⟨Ds, by simp [JF.slotOccs, hD]⟩
  | .or p q, n, h => by
    simp only [JF.slots, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨Ds, hD⟩ := slots_occ p h; exact ⟨Ds, by simp [JF.slotOccs, hD]⟩
    · obtain ⟨Ds, hD⟩ := slots_occ q h; exact ⟨Ds, by simp [JF.slotOccs, hD]⟩
  | .tt, _, h => by simp [JF.slots] at h
  | .ff, _, h => by simp [JF.slots] at h
  | .denotes _, _, h => by simp [JF.slots] at h
  | .refIs _ _, _, h => by simp [JF.slots] at h
  | .coref _ _, _, h => by simp [JF.slots] at h
  | .attrIs _ _ _, _, h => by simp [JF.slots] at h
  | .route _ _ _, _, h => by simp [JF.slots] at h
  | .exists_ _, _, h => by simp [JF.slots] at h
  | .member _ _, _, h => by simp [JF.slots] at h
  | .role _ _ _, _, h => by simp [JF.slots] at h
  | .disputes _ _ _, _, h => by simp [JF.slots] at h

theorem slotCons_nil (hsf : J.slotFree) : J.slotCons = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c hc
  obtain ⟨h1, h2⟩ := (J.mem_slotCons).mp hc
  exact h2 (hsf c h1)

theorem readInsts_iff (hsf : J.slotFree) (ρ : Nat → Option Nat) (q : JQ) (p : String × List Nat) :
    p ∈ J.readInsts ρ q ↔ p ∈ insts ρ q := by
  rw [insts_eq]
  simp only [readInsts, List.mem_dedup, List.mem_flatMap, List.mem_cons, List.mem_append]
  constructor
  · rintro ⟨φ, hφ | hφ | hφ, hp⟩
    · subst hφ; exact .inl hp
    · subst hφ; exact .inr hp
    · rw [instsF_nil_of_slots (hsf φ hφ)] at hp; cases hp
  · rintro (hp | hp)
    · exact ⟨_, .inl rfl, hp⟩
    · exact ⟨_, .inr (.inl rfl), hp⟩

theorem withinAll_iff (hsf : J.slotFree) (s : JSit) (q : JQ) (σ : String → List Nat → Prop) :
    J.WithinAll s q σ ↔ J.Within s q σ := by
  unfold WithinAll Within
  simp only [J.readInsts_iff hsf]

theorem base_iff_JAdm (hsf : J.slotFree) (s : JSit) : J.Base s ↔ J.JAdm s := by
  rw [J.JAdm_iff_base, J.slotCons_nil hsf]; simp

theorem supplied_of_entry {q : JQ} (he : J.Entry q) : J.Supplied q := by
  refine ⟨he.wf, he.qok, he.supplied, ?_, ?_, ?_⟩
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro n hn
    simp only [uncontracted, List.mem_filter, allSlots, List.mem_dedup, List.mem_flatMap,
      List.mem_cons, Option.isNone_iff_eq_none] at hn
    obtain ⟨⟨φ, hφ, hn⟩, hc⟩ := hn
    have hq : n ∈ qSlots q := by
      rcases hφ with rfl | rfl | hφ
      · obtain ⟨Ds, hD⟩ := slots_occ _ hn
        simp only [qSlots, List.mem_dedup, List.mem_map, occs, List.mem_append]
        exact ⟨(n, Ds), .inl hD, rfl⟩
      · obtain ⟨Ds, hD⟩ := slots_occ _ hn
        simp only [qSlots, List.mem_dedup, List.mem_map, occs, List.mem_append]
        exact ⟨(n, Ds), .inr hD, rfl⟩
      · rw [he.slotFree φ hφ] at hn; cases hn
    have := he.contracts n hq
    rw [hc] at this; cases this
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    simp only [unusableAll, List.mem_dedup, List.mem_flatMap, List.mem_filter,
      Option.isNone_iff_eq_none] at hp
    obtain ⟨l, hl, hp, hc⟩ := hp
    obtain ⟨lo, hi, e⟩ := he.usable (rhoOf l) (J.rhoOf_dom hl) p
      ((J.readInsts_iff he.slotFree _ q p).mp hp)
    rw [hc] at e; cases e
  · have hb : ∀ x ∈ J.contractMemAll q, J.hasEntry x.1 x.2 = true := by
      intro x hx
      simp only [contractMemAll, List.mem_flatMap] at hx
      obtain ⟨l, hl, p, hp, hx⟩ := hx
      have hp' := (J.readInsts_iff he.slotFree _ q p).mp hp
      cases hc : J.contractLf p.1 p.2 with
      | none => rw [hc] at hx; cases hx
      | some lh =>
        obtain ⟨lo, hi⟩ := lh
        rw [hc] at hx
        exact J.contractNeeds_nil_mem he.contractSupplied (J.rhoOf_dom hl) hp' hc
          (Lf.mem_memOf.mp hx)
    have hbase : (J.contractMemAll q).filterMap (fun p =>
        if J.hasEntry p.1 p.2 then none else some (J.missingEntry p.1 p.2)) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro x hx; simp [hb x hx]
    simp only [contractNeedsAll, hbase, List.flatMap_nil, List.append_nil]
    rfl

/-- **Book I's pointwise meaning-invariance is the pointwise fragment of the reading space.** -/
theorem listed_pointwise_of_entry {q : JQ} (he : J.Entry q) : (J.listedSpace q).Pointwise := by
  intro s hb σ σ' hw hw'
  have hA := (J.base_iff_JAdm he.slotFree s).mp hb
  refine ⟨?_, fun _ => ?_⟩
  · simp [listedSpace, J.slotCons_nil he.slotFree]
  · exact he.invariant s hA σ σ' ((J.withinAll_iff he.slotFree s q σ).mp hw)
      ((J.withinAll_iff he.slotFree s q σ').mp hw')

/-- **Book I's slot-free verdicts come with a relative supplied reading**: `progress` checks
faithfulness on the admissible members, which are the stratum when no constraint reads a slot. -/
theorem progress_listedSupplied {q : JQ} {v : Verdict} (h : J.progress q = .verdict v) :
    J.ListedSuppliedRelative q := by
  have he := (J.progress_verdict_iff q).mp ⟨v, h⟩
  intro s hb
  exact (J.withinAll_iff he.slotFree s q _).mpr (he.faithful s ((J.base_iff_JAdm he.slotFree s).mp hb))

/-- **The completion-relative analysis extends Book I's route**: wherever `progress` reaches a
verdict, `listedAdequacy` reaches the same verdict. -/
theorem listedAdequacy_of_progress {q : JQ} {v : Verdict} (h : J.progress q = .verdict v) :
    J.listedAdequacy q = .adequate v := by
  have he := (J.progress_verdict_iff q).mp ⟨v, h⟩
  have hv : v = J.jVerdict q := by
    have := J.progress_reaches he; rw [h] at this; exact ProgOut.verdict.inj this
  subst hv
  exact J.listedAdequacy_complete (J.supplied_of_entry he) (J.progress_listedSupplied h)
    (Space.pointwise_invariant (J.listed_pointwise_of_entry he))

/-- With slot-free constraints, the verdict of a reading in the reading space is Book I's verdict
under that interpretation of the question's slots (`jVerdictM`). -/
theorem listed_verdict_eq_jVerdictM (hsf : J.slotFree) (q : JQ) (M : JSit → String → List Nat → Prop) :
    (J.listedSpace q).verdict M = J.jVerdictM q M := by
  have h : ∀ a, a ∈ (J.listedSpace q).field M ↔ ∃ s, J.JAdm s ∧ J.jAnsS s q (M s) = a := by
    intro a
    rw [Space.field_mem_iff]
    simp only [listedSpace, J.slotCons_nil hsf, List.not_mem_nil, false_imp_iff, imp_true_iff, true_and,
      J.base_iff_JAdm hsf]
  unfold Space.verdict jVerdictM
  congr 1
  simp only [Poss.mk.injEq, decide_eq_decide]
  exact ⟨h _, h _, h _⟩

/-- **Book I's slot-free verdicts are completion-relative adequate**, by Book I's own sufficiency
theorem `meaning_independent`: on slot-free inputs the readings of the reading space are exactly
the interpretations it quantifies over. -/
theorem progress_listedAdequate {q : JQ} {v : Verdict} (h : J.progress q = .verdict v) :
    J.ListedAdequate q v := by
  have he := (J.progress_verdict_iff q).mp ⟨v, h⟩
  have hv : v = J.jVerdict q := by
    have := J.progress_reaches he; rw [h] at this; exact ProgOut.verdict.inj this
  intro M hM
  rw [J.listed_verdict_eq_jVerdictM he.slotFree, hv]
  exact J.meaning_independent he.faithful he.invariant M (fun s hs =>
    (J.withinAll_iff he.slotFree s q _).mp (hM s ((J.base_iff_JAdm he.slotFree s).mpr hs)))

end Form.Joint.JInput

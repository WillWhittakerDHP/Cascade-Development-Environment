import Form.Progress
import Form.JointPotential
import Form.JointSlots

/-!
# Form.JointLimits — joint counterexamples that bound the criteria of the joint answer

Joint inputs over the joint family alone.  They show that the criteria of the joint answer are
exactly as strong as stated and no stronger:

* in one strict family the leaking pipe may be pipe B, and pipe B may reach the furnace
  (`Form.JointDemo.leak_may_be_B`, `Form.JointDemo.B_may_reach_furnace`), but not both at once
  (`Form.JointDemo.not_jointly`), so whether the leaking pipe reaches the furnace is determined *no*
  (`Form.JointDemo.reach_determined_no`);
* the question can be entitled to its answer while the data is not globally faithful: an idle slot supplied
  against its contract leaves the answer standing and fails the global audit
  (`Form.JointPotentialDemo.idle_rival_refuses`);
* a slot can be needed although no reading respecting another slot's contract lets it matter, and the refusal
  that follows is conservative (`Form.JointPotentialDemo.needed_not_contract_relative`,
  `Form.JointPotentialDemo.conservative_unfaithful`);
* faithfulness judged on the admitted family would certify a false meaning
  (`Form.JointSlotsDemo.self_filtering_rejected`); the completion-relative criterion certifies an input that the
  pointwise test refuses (`Form.JointSlotsDemo.jbq_routes`); the listed stratum of a packaged constraint list finds
  the supplied meaning unfaithful where the packaged list does not (`Form.JointSlotsDemo.packaging_listed`); a
  contract-respecting projection can miss the supplied verdict, which is why the hypothetical readings are
  unrestricted (`Form.JointPotentialDemo.restricted_projection_misses`);
* needs that come from no slot are judged as written: equivalent constraint lists differ when one is malformed,
  or mentions an uninterpreted membership or an unbound role reading
  (`Form.JointPotentialDemo.malformed_written_form`, `Form.JointPotentialDemo.membership_written_form`,
  `Form.JointPotentialDemo.role_written_form`).

The type contents, meanings and contracts are supplied assumptions chosen to exercise the criteria.  The
declarations are named in the namespaces of the worked collections that continue them (Form.JointDemo,
Form.JointSlotsDemo, Form.JointPotentialDemo), which import this module.
-/

set_option maxRecDepth 100000

namespace Form.JointDemo
open Form Form.Pres Form.Joint Form.Joint.JInput

def Pl : Pres where
  refs := [1, 2, 3, 4]
  parent := []
  openI := [3]
  closedB := [1, 4]
  unsettled := [2]
  known := []
  possible := [(1, 4)]
  excluded := [(2, 4)]

def Pl2 : Pres := { Pl with possible := [(1, 4), (2, 4)], excluded := [] }

def Jd (p : Cascade.Policy) : JInput :=
  { pres := Pl2, nDesc := 4, cands := [[some 1, some 2], [some 4], [some 3], [some 2]],
    reports := [⟨0, .link 0 1 true⟩], policy := [(0, p)],
    constraints := [.not (.and (.route [3] [1] 1) (.route [3] [2] 2))] }

/-- In the strict family, the leaking pipe may be pipe B … -/
theorem leak_may_be_B : ∃ s, (Jd .strict).JAdm s ∧ s.ref 0 = some 2 := by
  obtain ⟨s, hs, h⟩ := (Jd .strict).exists_true_sound (φ := .refIs 0 2) (by decide)
  exact ⟨s, hs, h⟩

/-- … and, in the same family, pipe B may reach the furnace within two connections … -/
theorem B_may_reach_furnace : ∃ s, (Jd .strict).JAdm s ∧ (Jd .strict).jholds s (.route [3] [2] 2) :=
  (Jd .strict).exists_true_sound (by decide)

/-- "Does the leaking pipe reach the furnace within two connections?" -/
def qReach : JQ := ⟨.tt, .route [0] [2] 2⟩

/-- **No false possibility**: in the strict family "does the leaking pipe reach the furnace?" is
determined *no* (the semantic verdict over the joint family), where pairing the family's possible
reference with its possible structure would admit *yes*. -/
theorem reach_determined_no : (Jd .strict).jVerdict qReach = .determined .no :=
  ((Jd .strict).jointAsk_eq (by decide : (Jd .strict).jointAsk qReach = .verdict (.determined .no))).symm

/-- … **but not together**: no admissible situation of that family has the leaking pipe be B *and*
B reach the furnace. -/
theorem not_jointly : ¬ ∃ s, (Jd .strict).JAdm s ∧
    (Jd .strict).jholds s (.and (.refIs 0 2) (.route [3] [2] 2)) :=
  (Jd .strict).exists_false_sound (by decide)

end Form.JointDemo

namespace Form.JointSlotsDemo
open Cascade Form Form.Joint Form.Joint.JInput Cascade.Answer.Readings

def Pone : Pres where
  refs := [0]
  parent := []
  openI := []
  closedB := []
  unsettled := []
  known := []
  possible := []
  excluded := []

def qAttr : JQ := ⟨.tt, .attrIs 0 0 true⟩

def mAttr : SF Arg := .atom (.attr 0 (.arg 0))

def Jpack (cs : List JF) : JInput :=
  { pres := Pone, nDesc := 1, cands := [[some 0]], meanings := [⟨"S", mAttr⟩],
    contracts := [⟨"S", .tt, .tt⟩], constraints := cs }

def cJoined : List JF := [.and (.attrIs 0 0 true) (.slot "S" [0])]

/-- Collar `2`, flue `4`, pipe `6`; the collar is known to connect to the pipe; the pipe–flue and
collar–flue connections are possible. -/
def PB : Pres where
  refs := [2, 4, 6]
  parent := []
  openI := []
  closedB := []
  unsettled := []
  known := [(2, 6)]
  possible := [(6, 4), (2, 4)]
  excluded := []

/-- "Vents" read as reaching the flue within two connections; the contract: within one suffices,
within two is necessary. -/
def mV : Meaning := ⟨"vents", .atom (.route [.arg 0] [.ext 4] 2)⟩

def kV : Contract := ⟨"vents", .atom (.route [.arg 0] [.ext 4] 1), .atom (.route [.arg 0] [.ext 4] 2)⟩

/-- The constraint: the collar vents. -/
def JB : JInput :=
  { pres := PB, nDesc := 2, cands := [[some 2], [some 4]], meanings := [mV], contracts := [kV],
    constraints := [.slot "vents" [0]] }

/-- The contract fixes the slot true; the constraint requires it; the supplied meaning `m`. -/
def Jself (m : SF Arg) : JInput :=
  { pres := Pone, nDesc := 1, cands := [[some 0]], meanings := [⟨"S", m⟩],
    contracts := [⟨"S", .tt, .tt⟩], constraints := [.slot "S" [0]] }

theorem self_routes :
    (Jself mAttr).jointAsk qAttr = .verdict (.determined .yes) ∧
    (Jself mAttr).slotAdequacy qAttr = .unfaithful [("S", [0])] ∧
    (Jself .tt).slotAdequacy qAttr = .adequate (.underdetermined ⟨true, true, false⟩) := by decide

/-- **The circular test passes**: on every member the supplied meaning admits, it is within its
contract. -/
theorem self_faithful_on_admitted :
    ∀ s, (Jself mAttr).JAdm s → (Jself mAttr).WithinAll s qAttr ((Jself mAttr).slotSem s) := by
  intro s hs p hp lo hi hc
  have hk : ∀ args, (Jself mAttr).contractLf "S" args = some (.tt, .tt) := fun _ => rfl
  have hcons := hs.cons (.slot "S" [0]) (by simp [Jself])
  have hd := hs.dom 0
  simp only [candOf, Jself, List.getD, show 0 < 1 from Nat.one_pos, if_true] at hd
  simp only [readInsts, List.mem_dedup, List.mem_flatMap, List.mem_cons, List.mem_nil_iff,
    or_false] at hp
  obtain ⟨φ, hφ, hp⟩ := hp
  have hφ' : φ = .tt ∨ φ = .attrIs 0 0 true ∨ φ = .slot "S" [0] := by
    simpa [Jself, qAttr] using hφ
  rcases hφ' with rfl | rfl | rfl
  · simp [instsF, JF.slotOccs] at hp
  · simp [instsF, JF.slotOccs] at hp
  · simp only [instsF, JF.slotOccs, List.filterMap_cons, List.filterMap_nil] at hp
    have hr : s.ref 0 = some 0 := by simpa using hd
    simp only [List.mapM_cons, List.mapM_nil, hr] at hp
    simp at hp
    subst hp
    rw [hk] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    simp only [jholds, jholdsS, List.mapM_cons, List.mapM_nil, hr] at hcons
    simp only [Lf.holds]
    exact ⟨fun _ => by simpa using hcons, fun _ => trivial⟩

/-- **Circular admission would certify a false meaning**: the supplied meaning passes the circular
test and its verdict is `determined yes`; every reading faithful on the stratum gives
`underdetermined [yes, no]`; the analysis reports `unfaithful`. -/
theorem self_filtering_rejected :
    (∀ s, (Jself mAttr).JAdm s → (Jself mAttr).WithinAll s qAttr ((Jself mAttr).slotSem s)) ∧
    (Jself mAttr).jVerdict qAttr = .determined .yes ∧
    ¬ (Jself mAttr).SuppliedRelative qAttr ∧
    (Jself mAttr).CRAdequate qAttr (.underdetermined ⟨true, true, false⟩) := by
  refine ⟨self_faithful_on_admitted, ?_, ((Jself mAttr).slotAdequacy_unfaithful self_routes.2.1).1, ?_⟩
  · exact ((Jself mAttr).jointAsk_eq self_routes.1).symm
  · have h := ((Jself .tt).slotAdequacy_sound self_routes.2.2).2.2.1
    have e : (Jself mAttr).crSpace qAttr = (Jself .tt).crSpace qAttr :=
      (Jself .tt).crSpace_meanings [⟨"S", mAttr⟩] qAttr
    intro M hM
    rw [e] at hM ⊢
    exact h M hM

def JBq : JInput := { JB with constraints := [] }

def qOr : JQ := ⟨.tt, .or (.slot "vents" [0]) (.attrIs 0 0 true)⟩

theorem jbq_routes :
    JBq.progress qOr = .unresolvedMeaning ["vents"] ∧
    JBq.slotAdequacy qOr = .adequate (.underdetermined ⟨true, true, false⟩) := by decide

def cSplit : List JF := [.attrIs 0 0 true, .slot "S" [0]]

/-- **The listed stratum distinguishes the two lists**: it finds the packaged list's supplied
meaning unfaithful and certifies the separate listing. -/
theorem packaging_listed :
    (Jpack cJoined).listedAdequacy qAttr = .unfaithful [("S", [0])] ∧
    (Jpack cSplit).listedAdequacy qAttr = .adequate (.determined .yes) ∧
    ¬ (Jpack cJoined).ListedSuppliedRelative qAttr ∧ (Jpack cSplit).ListedSuppliedRelative qAttr := by
  have h : (Jpack cJoined).listedAdequacy qAttr = .unfaithful [("S", [0])] ∧
      (Jpack cSplit).listedAdequacy qAttr = .adequate (.determined .yes) := by decide
  exact ⟨h.1, h.2, ((Jpack cJoined).listedAdequacy_unfaithful h.1).1,
    ((Jpack cSplit).listedAdequacy_sound h.2).1⟩

end Form.JointSlotsDemo

namespace Form.JointPotentialDemo
open Cascade Form Form.Joint Form.Joint.JInput Cascade.Answer.Readings Form.JointSlotsDemo

def A : JF := .attrIs 0 0 true

def S : JF := .slot "S" [0]

def T : JF := .slot "T" [0]

/-- The supplied meaning of `T` is `ff`; its contract fixes it `tt`. -/
def JpackT (cs : List JF) : JInput :=
  { Jpack cs with meanings := [⟨"S", mAttr⟩, ⟨"T", .ff⟩], contracts := [⟨"S", .tt, .tt⟩, ⟨"T", .tt, .tt⟩] }

/-- One interpreted type, `Pipe`, with no typing entry for the referent. -/
def IPipe : Form.Interp := ⟨[⟨"Pipe", [], [], []⟩], [], []⟩

/-- **An ill-formed idle conjunct**: `d5 ∨ ¬ d5` names an undeclared description.  The lists are
equivalent; one is malformed.  Malformed input is refused, never read as arbitrary. -/
def cMal : List JF := [.and A S, .or (.denotes 5) (.not (.denotes 5))]

theorem malformed_written_form :
    (Jpack cJoined).ConsEquiv cMal ∧
    (Jpack cJoined).slotAdequacy qAttr = .adequate (.determined .yes) ∧
    ((Jpack cMal).slotAdequacy qAttr).kind = .malformed ∧ (Jpack cMal).wf = false := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro s _ σ; simp [Jpack, cMal, cJoined, A, S, jholdsS] <;> tauto

/-- **An uninterpreted idle membership**: `member d0 Pipe ∨ ¬ member d0 Pipe`, with no type content
for the referent.  The lists are equivalent; the needs that come from no slot are judged as written,
so the second is refused for want of that type content. -/
def JPipeF (cs : List JF) : JInput := { Jpack cs with interp := IPipe }

def cMem : List JF := [.and A S, .or (.member 0 "Pipe") (.not (.member 0 "Pipe"))]

theorem membership_written_form :
    (JPipeF cJoined).ConsEquiv cMem ∧
    (JPipeF cJoined).slotAdequacy qAttr = .adequate (.determined .yes) ∧
    (JPipeF cMem).slotAdequacy qAttr = .blocked [.typeContent 0 "Pipe"] ∧
    (JPipeF cMem).nonSlotNeeds qAttr ≠ [] ∧ (JPipeF cJoined).nonSlotNeeds qAttr = [] := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  intro s hf σ
  have hd := hf.dom 0
  simp [candOf, JPipeF, Jpack] at hd
  simp only [JPipeF, Jpack, cMem, cJoined, A, S, jholdsS, hd, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq]
  cases s.v.mem 0 "Pipe" <;> simp

/-- **An idle role reading without its binding, and a role reading outside its type**: the role
reading `r1` of the bearer's `Pipe` entry needs slot 1 bound.  Written idle (`r1 ∨ ¬ r1`) with the
binding missing, the list is refused for want of it — a need from no slot, judged as written; with the
binding supplied it is answered.  A role reading of slot 2, which `Pipe` lacks, is malformed. -/
def IRole : Form.Interp := ⟨[⟨"Pipe", [1], [], []⟩], [], []⟩

def rPipe (k : Nat) : JF := .role 0 "Pipe" (.atom (.ex (.role k)))

def JRole (cs : List JF) : JInput := { Jpack cs with interp := IRole, typing := [(0, "Pipe", [])] }

def JRoleB (cs : List JF) : JInput := { Jpack cs with interp := IRole, typing := [(0, "Pipe", [(1, 0)])] }

def cRole (k : Nat) : List JF := [.and A S, .or (rPipe k) (.not (rPipe k))]

theorem role_written_form :
    (JRole cJoined).ConsEquiv (cRole 1) ∧
    (JRole cJoined).slotAdequacy qAttr = .adequate (.determined .yes) ∧
    (JRole (cRole 1)).slotAdequacy qAttr = .blocked [.binding 0 "Pipe"] ∧
    (JRoleB (cRole 1)).slotAdequacy qAttr = .adequate (.determined .yes) ∧
    ((JRole (cRole 2)).slotAdequacy qAttr).kind = .malformed := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  intro s _ σ; simp [JRole, Jpack, cRole, cJoined, A, S, jholdsS] <;> tauto

open Classical in
/-- **The question is entitled to its answer, the data is not globally faithful**: `JpackT` supplies
the idle slot `T` the meaning `ff` against a contract fixing it `tt`.  `T` is needed nowhere, so the
answer *determined yes* stands; the global audit refuses the data. -/
theorem idle_rival_refuses :
    (JpackT cJoined).slotAdequacy qAttr = .adequate (.determined .yes) ∧ ¬ (JpackT cJoined).GloballyFaithful := by
  refine ⟨by decide, fun hg => ?_⟩
  have hj : (JpackT cJoined).jointAsk qAttr = .verdict (.determined .yes) := by decide
  have hv : (JpackT cJoined).jVerdict qAttr = .determined .yes := ((JpackT cJoined).jointAsk_eq hj).symm
  have hp : (JpackT cJoined).JPossible qAttr .yes := by
    by_contra hn
    unfold jVerdict at hv
    rw [decide_eq_false hn] at hv
    generalize decide ((JpackT cJoined).JPossible qAttr .no) = x at hv
    generalize decide ((JpackT cJoined).JPossible qAttr .inapplicable) = y at hv
    revert hv; cases x <;> cases y <;> decide
  obtain ⟨s, hs, -⟩ := hp
  have hk : (JpackT cJoined).contractLf "T" [0] = some (.tt, .tt) := by decide
  obtain ⟨φ, hφ, hh⟩ := (hg s ((JpackT cJoined).jAdm_potential hs) "T" [0] .tt .tt hk).1 trivial
  have : (JpackT cJoined).slotLf "T" [0] = some .ff := by decide
  rw [this] at hφ
  cases hφ
  exact hh

/-- `S` fixed true by its contract and supplied `tt`; the constraint `S ∨ T`; `T` fixed true by its
contract, supplied with the meanings `ms`. -/
def Jrel (ms : List Meaning) : JInput :=
  { pres := Pone, nDesc := 1, cands := [[some 0]], meanings := ⟨"S", .tt⟩ :: ms,
    contracts := [⟨"S", .tt, .tt⟩, ⟨"T", .tt, .tt⟩], constraints := [.or S T] }

/-- **`T` is needed although no reading respecting `S`'s contract lets it matter**: whenever `S` is
read true, as its contract requires, the reading of `T` changes no contribution at any situation; yet
`T` is essential under readings that make `S` false, so it is needed, a missing meaning of `T` is
refused, and a meaning of `T` outside its contract is unfaithful. -/
theorem needed_not_contract_relative :
    (Jrel []).neededInsts qAttr = [("S", [0]), ("T", [0])] ∧
    (Jrel []).slotAdequacy qAttr = .blocked [.meaning "T"] ∧
    (Jrel [⟨"T", .ff⟩]).slotAdequacy qAttr = .unfaithful [("T", [0])] ∧
    (Jrel [⟨"T", .tt⟩]).slotAdequacy qAttr = .adequate (.underdetermined ⟨true, true, false⟩) ∧
    ∀ (s : JSit), s.ref 0 = some 0 → ∀ (σ σ' : String → List Nat → Prop), σ "S" [0] → σ' "S" [0] →
      (Jrel []).SameOut s qAttr σ σ' := by
  refine ⟨by decide, by decide, by decide, by decide, fun s h0 σ σ' hS hS' => ⟨?_, fun _ => ?_⟩⟩
  · simp [ConsUnder, Jrel, S, T, jholdsS, h0, hS, hS']
  · simp [jAnsS, qAttr, jholdsS]

/-- **The refusal is conservative**: the unfaithful input's supplied verdict is the verdict of every
completion-relative reading; it is refused only because `T`, needed, leaves its contract where it is
essential under readings that `S`'s contract excludes. -/
theorem conservative_unfaithful :
    (Jrel [⟨"T", .ff⟩]).jVerdict qAttr = .underdetermined ⟨true, true, false⟩ ∧
    (Jrel [⟨"T", .ff⟩]).CRAdequate qAttr (.underdetermined ⟨true, true, false⟩) ∧
    ¬ (Jrel [⟨"T", .ff⟩]).SuppliedRelative qAttr := by
  have hg := (Jrel [⟨"T", .tt⟩]).slotAdequacy_sound needed_not_contract_relative.2.2.2.1
  have e : (Jrel [⟨"T", .ff⟩]).crSpace qAttr = (Jrel [⟨"T", .tt⟩]).crSpace qAttr :=
    (Jrel [⟨"T", .tt⟩]).crSpace_meanings [⟨"S", .tt⟩, ⟨"T", .ff⟩] qAttr
  have hj : (Jrel [⟨"T", .ff⟩]).jointAsk qAttr = .verdict (.underdetermined ⟨true, true, false⟩) := by decide
  refine ⟨((Jrel [⟨"T", .ff⟩]).jointAsk_eq hj).symm, fun M hM => ?_,
    ((Jrel [⟨"T", .ff⟩]).slotAdequacy_unfaithful needed_not_contract_relative.2.2.1).1⟩
  have hM' : ((Jrel [⟨"T", .tt⟩]).crSpace qAttr).Relative M := by
    have : ((Jrel [⟨"T", .ff⟩]).crSpace qAttr).Relative M := hM
    rw [e] at this; exact this
  show ((Jrel [⟨"T", .ff⟩]).crSpace qAttr).verdict M = _
  rw [e]; exact hg.2.2.1 M hM'

/-- The contract fixes `S` true; the constraint requires it false; the supplied meaning is `ff`. -/
def JK : JInput :=
  { pres := Pone, nDesc := 1, cands := [[some 0]], meanings := [⟨"S", .ff⟩],
    contracts := [⟨"S", .tt, .tt⟩], constraints := [.not S] }

def qTT : JQ := ⟨.tt, .tt⟩

/-- The rival stratum: the members that some reading **within the contracts** admits. -/
def RestrictedPotential (J : JInput) (q : JQ) (s : JSit) : Prop :=
  ∃ σ, J.WithinAll s q σ ∧ J.AdmUnder s σ

/-- The reading space over the rival stratum. -/
noncomputable def restrictedSpace (J : JInput) (q : JQ) : Space JSit (String → List Nat → Prop) Ans :=
  { J.crSpace q with base := RestrictedPotential J q }

/-- **The rival stratum misses what the supplied meaning admits**: it is empty, so the supplied
meaning is vacuously relative there and every relative reading gives `noAdmissible`; yet the supplied
verdict is *determined yes*.  On the potential-admission stratum the supplied meaning is unfaithful
and the input is refused. -/
theorem restricted_projection_misses :
    (∀ s, ¬ RestrictedPotential JK qTT s) ∧
    (restrictedSpace JK qTT).Relative JK.slotSem ∧
    (∀ M, (restrictedSpace JK qTT).Relative M → (restrictedSpace JK qTT).verdict M = .noAdmissible) ∧
    JK.jVerdict qTT = .determined .yes ∧
    JK.slotAdequacy qTT = .unfaithful [("S", [0])] := by
  have hempty : ∀ s, ¬ RestrictedPotential JK qTT s := by
    rintro s ⟨σ, hw, h⟩
    have hd := h.dom 0
    simp [candOf, JK] at hd
    have hc := h.cons _ (List.mem_singleton_self _)
    simp [S, jholdsS, hd] at hc
    have hr : ("S", [0]) ∈ JK.readInsts s.ref qTT := by
      simp [readInsts, JK, qTT, instsF, JF.slotOccs, S, hd]
    have := (hw _ hr .tt .tt (by decide)).1 trivial
    exact hc this
  refine ⟨hempty, fun s hs => absurd hs (hempty s), fun M _ => Space.verdict_noAdmissible_iff.mpr ?_,
    ?_, by decide⟩
  · ext s
    simp only [Set.mem_empty_iff_false, iff_false]
    exact fun hs => hempty s hs.1
  · have : JK.jointAsk qTT = .verdict (.determined .yes) := by decide
    exact (JK.jointAsk_eq this).symm

end Form.JointPotentialDemo

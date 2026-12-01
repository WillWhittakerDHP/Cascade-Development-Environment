import Form.Member

/-!
# Form.Adequacy — adequacy of supplied domain meanings for an inquiry

## What is analyzed

A question may use **domain slots** (`JF.slot name Ds`: e.g. "drains to", "vents to") — words whose
meaning is not part of the formal vocabulary.  Two kinds of supply are distinguished:

* a **meaning** (`Meaning`): one concrete interpretation of the slot as a formula over its
  arguments (what the evaluator uses);
* a **contract** (`Contract`): what *any* faithful meaning must satisfy, as a lower and an upper
  bound (`lo ⇒ slot ⇒ hi`), supplied by whoever is entitled to say what the word means.

Detection of missing formal names (`JNeed.meaning`) is the first, syntactic stage.  This module goes beyond it with two **semantic adequacy
targets**, stated over the joint family and independent of any procedure:

* `Faithful q` — in every admissible situation, at every slot instance the question uses, the
  supplied meaning lies within its contract;
* `MeaningInvariant q` — in every admissible situation, **any two** interpretations of the slot
  instances within their contracts give the question the same answer.  The distinctions the
  contract leaves open are irrelevant to this inquiry.

## The check and its guarantees

`adequacy` returns one of these pairwise distinct outcomes:

| outcome | meaning |
|---|---|
| `malformed` / `blocked` | malformed declarations or question; a missing meaning, type content or binding (syntactic stage) |
| `constraintSlots names` | a joint constraint uses a domain slot: the admissible family would itself depend on the meaning being assessed, which this analysis does not cover (`Form.JointSlots` does); outside its scope, never adequate here |
| `noContract names` | a slot without a contract: adequacy cannot be assessed |
| `unusableContract ps` | a supplied contract does not instantiate at these slot instances (it names an argument position the instance lacks): unusable supply |
| `blocked` (again) | a contract bound reads a membership without supplied type content (`contractNeeds`) |
| `unfaithful names` | the supplied meaning is present but violates its contract in some admissible situation (`adequacy_unfaithful`) |
| `unresolvedMeaning names` | contract-compatible interpretations answer differently in some admissible situation, so this pointwise test cannot certify the verdict (`adequacy_unresolved`); the completion-relative criterion of `Form.JointSlots` still certifies some such questions (`Form.JointSlotsDemo.jbq_routes`) |
| `adequate v` | `Faithful` and `MeaningInvariant` hold, and `v` is the joint verdict (`adequacy_sound`) |

**Sufficiency** (`meaning_independent`): if the inquiry is meaning-invariant, *every* interpretation
within the contracts — any predicate on situations, not only the supplied formula — yields the
same verdict.  So an `adequate` verdict does not depend on how the open part of the meaning is
resolved.  An `underdetermined` adequate verdict is genuine underdetermination of a fully
interpreted question; `noAdmissible` is inconsistent evidence; `unresolvedMeaning` is a refusal of
the pointwise test for want of meaning, which can be conservative (`Form.JointSlotsDemo.jbq_routes`).
The three are never conflated.

**Supply completeness.**  When the check decides (`unfaithful`, `unresolvedMeaning`, `adequate`),
every slot instance the question reads, under every reference assignment drawn from the candidate
lists (all the assignments `badLf` and `boundsLf` are evaluated at), instantiates both its meaning
and its contract, and every membership read by a contract bound has type content
(`adequacy_supplied`): no default of `slotSupplied`, `badLf` or `boundsLf` is used.

**Scope.**  Domain slots may occur in the question; the joint constraints must be slot-free
(`slotFree`), so that the admissible family does not depend on the meanings whose adequacy is
assessed.  The names reported with `unfaithful` and `unresolvedMeaning` are the slots of the
question: the checks are joint over all its slot instances and do not attribute the failure to one
slot.  `faithful_invariant_of_exact` gives an intelligible sufficient condition that needs no
search: every instance the question can use has an exact contract equal to its supplied meaning.

This does not invent physical laws from a word: meanings and contracts are supplied.  What is
constructed is the mechanism that decides whether what was supplied suffices for this inquiry; it
operates on supplied interpretations.
-/

namespace Form
namespace Joint

-- `JF.slotOccs` and `JInput.instsF` are defined in `Form.Joint` (used by `needs`).

namespace JInput
variable (J : JInput)

def contractOf (name : String) : Option Contract := J.contracts.find? (fun K => K.name == name)

/-- The contract's bounds at referent arguments `args`. -/
def contractLf (name : String) (args : List Nat) : Option (Lf × Lf) :=
  match J.contractOf name with
  | some K => match K.lo.inst (argF args), K.hi.inst (argF args) with
    | some lo, some hi => some (lo, hi)
    | _, _ => none
  | none => none

def occs (q : JQ) : List (String × List Nat) := q.pre.slotOccs ++ q.body.slotOccs

/-- The slot instances the question uses under reference assignment `ρ`. -/
def insts (ρ : Nat → Option Nat) (q : JQ) : List (String × List Nat) :=
  (occs q).filterMap (fun p => (p.2.mapM ρ).map (fun a => (p.1, a)))

/-- A slot valuation is within the contracts at the question's instances in `s`. -/
def Within (s : JSit) (q : JQ) (σ : String → List Nat → Prop) : Prop :=
  ∀ p ∈ insts s.ref q, ∀ lo hi, J.contractLf p.1 p.2 = some (lo, hi) →
    (lo.holds J.pres s.G s.v → σ p.1 p.2) ∧ (σ p.1 p.2 → hi.holds J.pres s.G s.v)

open Classical in
/-- The answer with the slot instances read from `σ`. -/
noncomputable def jAnsS (s : JSit) (q : JQ) (σ : String → List Nat → Prop) : Cascade.Ans :=
  if J.jholdsS s σ q.pre then (if J.jholdsS s σ q.body then .yes else .no) else .inapplicable

/-- **Faithfulness** of the supplied meanings for the inquiry. -/
def Faithful (q : JQ) : Prop := ∀ s, J.JAdm s → J.Within s q (J.slotSem s)

/-- **Meaning-invariance** of the inquiry under its contracts. -/
def MeaningInvariant (q : JQ) : Prop :=
  ∀ s, J.JAdm s → ∀ σ σ', J.Within s q σ → J.Within s q σ' → J.jAnsS s q σ = J.jAnsS s q σ'

theorem jAnsS_slotSem (s : JSit) (q : JQ) : J.jAnsS s q (J.slotSem s) = J.jAns s q := rfl

open Classical in
/-- The verdict with the slot instances read from an arbitrary interpretation `M`. -/
noncomputable def jVerdictM (q : JQ) (M : JSit → String → List Nat → Prop) : Cascade.Verdict :=
  Cascade.Verdict.ofPoss ⟨decide (∃ s, J.JAdm s ∧ J.jAnsS s q (M s) = .yes),
    decide (∃ s, J.JAdm s ∧ J.jAnsS s q (M s) = .no),
    decide (∃ s, J.JAdm s ∧ J.jAnsS s q (M s) = .inapplicable)⟩

/-- **Sufficiency of a meaning-invariant inquiry**: every interpretation within the contracts gives
the verdict of the supplied meanings, provided those are faithful. -/
theorem meaning_independent {q : JQ} (hf : J.Faithful q) (hi : J.MeaningInvariant q)
    (M : JSit → String → List Nat → Prop) (hM : ∀ s, J.JAdm s → J.Within s q (M s)) :
    J.jVerdictM q M = J.jVerdict q := by
  have key : ∀ s, J.JAdm s → J.jAnsS s q (M s) = J.jAns s q := fun s hs =>
    (hi s hs _ _ (hM s hs) (hf s hs)).trans (J.jAnsS_slotSem s q)
  unfold jVerdictM jVerdict JPossible
  congr 2 <;> (rw [decide_eq_decide]; constructor <;> rintro ⟨s, hs, h⟩ <;>
    exact ⟨s, hs, by rw [← h]; first | exact (key s hs).symm | exact key s hs⟩)

/-! ## The per-assignment formulas -/

def slotA (c : Nat) (name : String) (args : List Nat) : Lf := .atom (.slot name args c)

/-- The contract bounds on copy `c` of the question's slot instances.  (An instance whose contract
does not instantiate imposes nothing here; `adequacy` refuses such supplies before this formula is
used: `unusableContract`, `adequacy_wf`.) -/
def boundsLf (c : Nat) (ρ : Nat → Option Nat) (q : JQ) : Lf :=
  Lf.conj ((insts ρ q).map (fun p => match J.contractLf p.1 p.2 with
    | some (lo, hi) => .and (Lf.imp lo (slotA c p.1 p.2)) (Lf.imp (slotA c p.1 p.2) hi)
    | none => .tt))

/-- The supplied meaning leaves its contract at instance `p`.  (Unreachable defaults — a contract or
meaning that does not instantiate — are refused before this formula is used: `unusableContract`,
`JNeed.meaningAt`.) -/
def badLf (p : String × List Nat) : Lf :=
  match J.contractLf p.1 p.2 with
  | some (lo, hi) => .or (.and lo (.not (J.slotSupplied p.1 p.2))) (.and (J.slotSupplied p.1 p.2) (.not hi))
  | none => .ff

/-- The three answers, for copy `c` of the slot instances. -/
def ansLf (c : Nat) (ρ : Nat → Option Nat) (q : JQ) : List Lf :=
  let pre := J.trF ρ (slotA c) q.pre
  let body := J.trF ρ (slotA c) q.body
  [.and pre body, .and pre body.not, pre.not]

/-- The two copies answer differently. -/
def differLf (ρ : Nat → Option Nat) (q : JQ) : Lf :=
  Lf.disj ((List.range 3).flatMap (fun i => (List.range 3).filterMap (fun j =>
    if i = j then none else some (.and ((J.ansLf 0 ρ q).getD i .ff) ((J.ansLf 1 ρ q).getD j .ff)))))

/-- Some admissible situation of assignment `l` makes a supplied meaning leave its contract. -/
def unfaithfulAt (q : JQ) (l : List (Option Nat)) : Bool :=
  J.pres.sat (.and (J.consLf (rhoOf l)) (Lf.disj ((insts (rhoOf l) q).map J.badLf)))

/-- Some admissible situation of assignment `l` has two contract-compatible interpretations
answering differently. -/
def variesAt (q : JQ) (l : List (Option Nat)) : Bool :=
  J.pres.sat (.and (J.consLf (rhoOf l)) (.and (J.boundsLf 0 (rhoOf l) q)
    (.and (J.boundsLf 1 (rhoOf l) q) (J.differLf (rhoOf l) q))))

/-! ## Usable contracts, stated on the supplies -/

/-- **Contract usability**: for every reference assignment drawn from the candidate lists, the
contract of every slot instance the question uses instantiates (none names an argument position
the instance lacks). -/
def ContractsUsable (q : JQ) : Prop :=
  ∀ ρ : Nat → Option Nat, (∀ d, ρ d ∈ J.candOf d) → ∀ p ∈ insts ρ q,
    ∃ lo hi, J.contractLf p.1 p.2 = some (lo, hi)

/-- The contract instances that cannot be instantiated, over all reference assignments. -/
def unusableContracts (q : JQ) : List (String × List Nat) :=
  (J.refChoices.flatMap (fun l => (insts (rhoOf l) q).filter (fun p => (J.contractLf p.1 p.2).isNone))).dedup

theorem unusableContracts_nil_iff (q : JQ) : J.unusableContracts q = [] ↔ J.ContractsUsable q := by
  unfold unusableContracts ContractsUsable
  simp only [List.dedup_eq_nil, List.flatMap_eq_nil_iff, List.filter_eq_nil_iff, Bool.not_eq_true,
    Option.isNone_eq_false_iff]
  constructor
  · intro h ρ hρ p hp
    obtain ⟨hl, hρl⟩ := J.rho_mem hρ
    have := h _ hl p (by rw [hρl]; exact hp)
    obtain ⟨⟨lo, hi⟩, e⟩ := Option.isSome_iff_exists.1 this
    exact ⟨lo, hi, e⟩
  · intro h l hl p hp
    obtain ⟨lo, hi, e⟩ := h (rhoOf l) (J.rhoOf_dom hl) p hp
    simp [e]

/-- The membership atoms of the contract bounds at the question's instances. -/
def contractMem (q : JQ) : List (Nat × String) :=
  J.refChoices.flatMap (fun l => (insts (rhoOf l) q).flatMap (fun p => match J.contractLf p.1 p.2 with
    | some (lo, hi) => (Lf.and lo hi).memOf
    | none => []))

/-- Membership read by a contract bound without supplied type content, named as `needs` names it
(`missingEntry`: a type for which no coherent entry could exist is named as such) and closed under
the declared supertypes (`supNeed`). -/
def contractNeeds (q : JQ) : List JNeed :=
  let base := (J.contractMem q).filterMap (fun p => if J.hasEntry p.1 p.2 then none else some (J.missingEntry p.1 p.2))
  (base ++ base.flatMap J.supNeed).dedup

/-- **Every membership a contract bound reads has supplied type content** when `contractNeeds` is
empty. -/
theorem contractNeeds_nil_mem {q : JQ} (h : J.contractNeeds q = []) {ρ : Nat → Option Nat}
    (hρ : ∀ d, ρ d ∈ J.candOf d) {p : String × List Nat} (hp : p ∈ insts ρ q) {lo hi : Lf}
    (hc : J.contractLf p.1 p.2 = some (lo, hi)) {b : Nat} {t : String}
    (hm : Atom.mem b t ∈ (Lf.and lo hi).atoms) : J.hasEntry b t = true := by
  unfold contractNeeds at h
  simp only [List.dedup_eq_nil, List.append_eq_nil_iff, List.filterMap_eq_nil_iff] at h
  replace h := h.1
  obtain ⟨hl, hρl⟩ := J.rho_mem hρ
  have hmem : (b, t) ∈ J.contractMem q := by
    unfold contractMem
    refine List.mem_flatMap.2 ⟨_, hl, List.mem_flatMap.2 ⟨p, by rw [hρl]; exact hp, ?_⟩⟩
    rw [hc]; exact Lf.mem_memOf.2 hm
  have := h (b, t) hmem
  cases e : J.hasEntry b t <;> simp_all

/-! ## The adequacy check -/

inductive AdqOut where
  | malformed (why : String)
  | blocked (ns : List JNeed)
  /-- a joint constraint uses these domain slots: outside the analyzed scope -/
  | constraintSlots (names : List String)
  | noContract (names : List String)
  /-- a supplied contract cannot be instantiated at these slot instances: unusable supply -/
  | unusableContract (ps : List (String × List Nat))
  | unfaithful (names : List String)
  | unresolvedMeaning (names : List String)
  | adequate (v : Cascade.Verdict)
  deriving DecidableEq, Repr

def qSlots (q : JQ) : List String := ((occs q).map Prod.fst).dedup

/-- **The culprits of the pointwise test**: the slots of the question's instances at which, in some
admissible situation, the supplied meaning leaves its contract. -/
def unfaithfulNames (q : JQ) : List String :=
  ((J.refChoices.flatMap (fun l => (insts (rhoOf l) q).filter
    (fun p => J.pres.sat (.and (J.consLf (rhoOf l)) (J.badLf p))))).map Prod.fst).dedup

/-- **The adequacy analysis.** -/
def adequacy (q : JQ) : AdqOut :=
  if !(J.wf && J.qOK q) then .malformed (J.whyMalformed q)
  else if !(J.needs q).isEmpty then .blocked (J.needs q)
  else if !(J.constraints.flatMap JF.slots).isEmpty then
    .constraintSlots (J.constraints.flatMap JF.slots).dedup
  else if !((qSlots q).filter (fun n => (J.contractOf n).isNone)).isEmpty then
    .noContract ((qSlots q).filter (fun n => (J.contractOf n).isNone))
  else if !(J.unusableContracts q).isEmpty then .unusableContract (J.unusableContracts q)
  else if !(J.contractNeeds q).isEmpty then .blocked (J.contractNeeds q)
  else if J.refChoices.any (J.unfaithfulAt q) then .unfaithful (J.unfaithfulNames q)
  else if J.refChoices.any (J.variesAt q) then .unresolvedMeaning (qSlots q)
  else .adequate (Cascade.Verdict.ofPoss (J.possAll q))

/-! ## Correctness of the per-assignment formulas -/

/-- The valuation-copy slot interpretation. -/
def σc (v : Val) (c : Nat) : String → List Nat → Prop := fun n args => v.slot n args c = true

theorem trF_copy (ρ : Nat → Option Nat) (G : Comp) (v : Val) (c : Nat) (φ : JF) :
    J.jholdsS ⟨ρ, G, v⟩ (σc v c) φ ↔ (J.trF ρ (slotA c) φ).holds J.pres G v :=
  J.trF_correct ρ G v _ _ (fun n args => by simp [slotA, Lf.holds, Pres.AHolds, σc]) φ

theorem boundsLf_iff (c : Nat) (ρ : Nat → Option Nat) (G : Comp) (v : Val) (q : JQ) :
    (J.boundsLf c ρ q).holds J.pres G v ↔ J.Within ⟨ρ, G, v⟩ q (σc v c) := by
  simp only [boundsLf, Lf.holds_conj, List.mem_map, Within]
  constructor
  · intro h p hp lo hi hc
    have := h _ ⟨p, hp, rfl⟩
    simp only [hc, Lf.holds, Lf.holds_imp] at this
    exact ⟨fun hl => by simpa [slotA, Lf.holds, Pres.AHolds, σc] using this.1 hl,
      fun hs => this.2 (by simpa [slotA, Lf.holds, Pres.AHolds, σc] using hs)⟩
  · rintro h _ ⟨p, hp, rfl⟩
    cases hc : J.contractLf p.1 p.2 with
    | none => simp [Lf.holds]
    | some lh =>
      obtain ⟨lo, hi⟩ := lh
      have := h p hp lo hi hc
      simp only [Lf.holds, Lf.holds_imp]
      exact ⟨fun hl => by simpa [slotA, Lf.holds, Pres.AHolds, σc] using this.1 hl,
        fun hs => this.2 (by simpa [slotA, Lf.holds, Pres.AHolds, σc] using hs)⟩

theorem badLf_iff (ρ : Nat → Option Nat) (G : Comp) (v : Val) (q : JQ) :
    (Lf.disj ((insts ρ q).map J.badLf)).holds J.pres G v ↔ ¬ J.Within ⟨ρ, G, v⟩ q (J.slotSem ⟨ρ, G, v⟩) := by
  simp only [Lf.holds_disj, List.mem_map, Within, not_forall]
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
      fun hs => Classical.byContradiction (fun hh => (hb.2 ((J.slotSupplied_holds ρ G v _ _).2 hs)) |> fun h => hh h)⟩

/-- Answers by position in `ansLf`. -/
def ansCode : Nat → Cascade.Ans
  | 0 => .yes
  | 1 => .no
  | _ => .inapplicable

theorem ansCode_inj {i j : Nat} (hi : i < 3) (hj : j < 3) (h : ansCode i = ansCode j) : i = j := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
  first | rfl | (simp [ansCode] at h)

theorem ansLf_iff (c : Nat) (ρ : Nat → Option Nat) (G : Comp) (v : Val) (q : JQ) (i : Nat) (hi : i < 3) :
    ((J.ansLf c ρ q).getD i .ff).holds J.pres G v ↔ J.jAnsS ⟨ρ, G, v⟩ q (σc v c) = ansCode i := by
  have hp := J.trF_copy ρ G v c q.pre
  have hb := J.trF_copy ρ G v c q.body
  unfold jAnsS
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · simp only [ansLf, List.getD_cons_zero, Lf.holds, ← hp, ← hb, ansCode]
    by_cases h1 : J.jholdsS ⟨ρ, G, v⟩ (σc v c) q.pre <;> by_cases h2 : J.jholdsS ⟨ρ, G, v⟩ (σc v c) q.body <;>
      simp [h1, h2]
  · simp only [ansLf, List.getD_cons_succ, List.getD_cons_zero, Lf.holds, ← hp, ← hb, ansCode]
    by_cases h1 : J.jholdsS ⟨ρ, G, v⟩ (σc v c) q.pre <;> by_cases h2 : J.jholdsS ⟨ρ, G, v⟩ (σc v c) q.body <;>
      simp [h1, h2]
  · simp only [ansLf, List.getD_cons_succ, List.getD_cons_zero, Lf.holds, ← hp, ansCode]
    by_cases h1 : J.jholdsS ⟨ρ, G, v⟩ (σc v c) q.pre
    · simp only [h1, ite_true, not_true_eq_false, false_iff]; split <;> simp
    · simp [h1]

theorem differLf_iff (ρ : Nat → Option Nat) (G : Comp) (v : Val) (q : JQ) :
    (J.differLf ρ q).holds J.pres G v ↔ J.jAnsS ⟨ρ, G, v⟩ q (σc v 0) ≠ J.jAnsS ⟨ρ, G, v⟩ q (σc v 1) := by
  simp only [differLf, Lf.holds_disj, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  have code : ∀ a : Cascade.Ans, ∃ i < 3, a = ansCode i := by
    intro a; cases a
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
  constructor
  · rintro ⟨_, ⟨i, hi, j, hj, hx⟩, hh⟩
    split at hx
    · cases hx
    · rename_i hij
      simp only [Option.some.injEq] at hx; subst hx
      simp only [Lf.holds] at hh
      rw [J.ansLf_iff 0 ρ G v q i hi, J.ansLf_iff 1 ρ G v q j hj] at hh
      rw [hh.1, hh.2]
      exact fun e => hij (ansCode_inj hi hj e)
  · intro hne
    obtain ⟨i, hi, ei⟩ := code (J.jAnsS ⟨ρ, G, v⟩ q (σc v 0))
    obtain ⟨j, hj, ej⟩ := code (J.jAnsS ⟨ρ, G, v⟩ q (σc v 1))
    have hij : i ≠ j := by
      rintro rfl; exact hne (ei.trans ej.symm)
    refine ⟨.and ((J.ansLf 0 ρ q).getD i .ff) ((J.ansLf 1 ρ q).getD j .ff),
      ⟨i, hi, j, hj, by simp [hij]⟩, ?_⟩
    simp only [Lf.holds]
    exact ⟨(J.ansLf_iff 0 ρ G v q i hi).2 ei, (J.ansLf_iff 1 ρ G v q j hj).2 ej⟩

/-! ## Soundness and completeness of the check -/

theorem unfaithfulAt_iff (hs : J.pres.struct = true) (q : JQ) (l : List (Option Nat)) (hl : l ∈ J.refChoices) :
    J.unfaithfulAt q l = true ↔ ∃ G v, J.JAdm ⟨rhoOf l, G, v⟩ ∧ ¬ J.Within ⟨rhoOf l, G, v⟩ q (J.slotSem ⟨rhoOf l, G, v⟩) := by
  unfold unfaithfulAt
  rw [J.pres.sat_iff hs]
  simp only [Lf.holds, J.badLf_iff]
  constructor
  · rintro ⟨G, v, hG, hC, hb⟩
    exact ⟨G, v, (J.JAdm_iff _ G v).2 ⟨J.rhoOf_dom hl, hG, hC⟩, hb⟩
  · rintro ⟨G, v, hA, hb⟩
    obtain ⟨-, hG, hC⟩ := (J.JAdm_iff _ G v).1 hA
    exact ⟨G, v, hG, hC, hb⟩

/-- The supplied meaning leaves its contract at `p`, stated on situations. -/
theorem badLf_holds (ρ : Nat → Option Nat) (G : Comp) (v : Val) (p : String × List Nat) :
    (J.badLf p).holds J.pres G v ↔ ∃ lo hi, J.contractLf p.1 p.2 = some (lo, hi) ∧
      ¬ ((lo.holds J.pres G v → J.slotSem ⟨ρ, G, v⟩ p.1 p.2) ∧
          (J.slotSem ⟨ρ, G, v⟩ p.1 p.2 → hi.holds J.pres G v)) := by
  unfold badLf
  cases hc : J.contractLf p.1 p.2 with
  | none => simp [Lf.holds]
  | some lh =>
    obtain ⟨lo, hi⟩ := lh
    simp only [Lf.holds, J.slotSupplied_holds ρ G v, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro (⟨hl, hn⟩ | ⟨hm, hh⟩)
      · exact ⟨lo, hi, ⟨rfl, rfl⟩, fun ⟨h1, _⟩ => hn (h1 hl)⟩
      · exact ⟨lo, hi, ⟨rfl, rfl⟩, fun ⟨_, h2⟩ => hh (h2 hm)⟩
    · rintro ⟨lo', hi', ⟨rfl, rfl⟩, hn⟩
      by_contra hb
      simp only [not_or, not_and, not_not] at hb
      exact hn ⟨hb.1, hb.2⟩

/-- **The culprits are exact**: a slot is named iff at some admissible situation, at some instance of
it that the question reads, the supplied meaning leaves its contract. -/
theorem mem_unfaithfulNames (hs : J.pres.struct = true) (q : JQ) (n : String) :
    n ∈ J.unfaithfulNames q ↔ ∃ s, J.JAdm s ∧ ∃ p ∈ insts s.ref q, p.1 = n ∧
      ∃ lo hi, J.contractLf p.1 p.2 = some (lo, hi) ∧
        ¬ ((lo.holds J.pres s.G s.v → J.slotSem s p.1 p.2) ∧ (J.slotSem s p.1 p.2 → hi.holds J.pres s.G s.v)) := by
  unfold unfaithfulNames
  simp only [List.mem_dedup, List.mem_map, List.mem_flatMap, List.mem_filter]
  constructor
  · rintro ⟨p, ⟨l, hl, hp, hsat⟩, rfl⟩
    rw [J.pres.sat_iff hs] at hsat
    obtain ⟨G, v, hG, hC, hb⟩ := hsat
    exact ⟨⟨rhoOf l, G, v⟩, (J.JAdm_iff _ G v).2 ⟨J.rhoOf_dom hl, hG, hC⟩, p, hp, rfl,
      (J.badLf_holds _ G v p).mp hb⟩
  · rintro ⟨⟨ρ, G, v⟩, hA, p, hp, rfl, hn⟩
    obtain ⟨hdom, hG, hC⟩ := (J.JAdm_iff _ G v).1 hA
    obtain ⟨hl, hρ⟩ := J.rho_mem hdom
    refine ⟨p, ⟨_, hl, by rw [hρ]; exact hp, ?_⟩, rfl⟩
    rw [hρ, J.pres.sat_iff hs]
    exact ⟨G, v, hG, hC, (J.badLf_holds ρ G v p).mpr hn⟩

/-- The joint constraints use no domain slot. -/
def slotFree : Prop := ∀ c ∈ J.constraints, JF.slots c = []

theorem slotFree_iff : (J.constraints.flatMap JF.slots).isEmpty = true ↔ J.slotFree := by
  simp [slotFree, List.flatMap_eq_nil_iff]

theorem variesAt_iff (hs : J.pres.struct = true) (q : JQ) (l : List (Option Nat)) (hl : l ∈ J.refChoices) :
    J.variesAt q l = true ↔ ∃ G v, J.JAdm ⟨rhoOf l, G, v⟩ ∧ J.Within ⟨rhoOf l, G, v⟩ q (σc v 0) ∧
      J.Within ⟨rhoOf l, G, v⟩ q (σc v 1) ∧
      J.jAnsS ⟨rhoOf l, G, v⟩ q (σc v 0) ≠ J.jAnsS ⟨rhoOf l, G, v⟩ q (σc v 1) := by
  unfold variesAt
  rw [J.pres.sat_iff hs]
  simp only [Lf.holds, J.boundsLf_iff, J.differLf_iff]
  constructor
  · rintro ⟨G, v, hG, hC, h0, h1, hd⟩
    exact ⟨G, v, (J.JAdm_iff _ G v).2 ⟨J.rhoOf_dom hl, hG, hC⟩, h0, h1, hd⟩
  · rintro ⟨G, v, hA, h0, h1, hd⟩
    obtain ⟨-, hG, hC⟩ := (J.JAdm_iff _ G v).1 hA
    exact ⟨G, v, hG, hC, h0, h1, hd⟩

/-! ## Admissibility does not read slot copies -/

theorem SAtom_inst_slot {τ : Type} {f : τ → Option Nat} {P : Pres} {G : Comp} {v : Val}
    {sl : String → List Nat → Nat → Bool} : ∀ (a : SAtom τ) (b : Atom), a.inst f = some b →
      (P.AHolds G v b ↔ P.AHolds G { v with slot := sl } b)
  | .route S T ℓ, b, h => by
    simp only [SAtom.inst] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact Iff.rfl
    · cases h
  | .ex t, b, h => by
    simp only [SAtom.inst, Option.map_eq_some_iff] at h
    obtain ⟨x, -, rfl⟩ := h; exact Iff.rfl
  | .attr a t, b, h => by
    simp only [SAtom.inst, Option.map_eq_some_iff] at h
    obtain ⟨x, -, rfl⟩ := h; exact Iff.rfl
  | .mem t ty, b, h => by
    simp only [SAtom.inst, Option.map_eq_some_iff] at h
    obtain ⟨x, -, rfl⟩ := h; exact Iff.rfl

theorem SF_inst_slot {τ : Type} {f : τ → Option Nat} {P : Pres} {G : Comp} {v : Val}
    {sl : String → List Nat → Nat → Bool} : ∀ (φ : SF τ) (ψ : Lf), φ.inst f = some ψ →
      (ψ.holds P G v ↔ ψ.holds P G { v with slot := sl })
  | .tt, ψ, h => by simp only [SF.inst, Option.some.injEq] at h; subst h; exact Iff.rfl
  | .ff, ψ, h => by simp only [SF.inst, Option.some.injEq] at h; subst h; exact Iff.rfl
  | .atom a, ψ, h => by
    simp only [SF.inst, Option.map_eq_some_iff] at h
    obtain ⟨b, hb, rfl⟩ := h
    exact SAtom_inst_slot a b hb
  | .not p, ψ, h => by
    simp only [SF.inst, Option.map_eq_some_iff] at h
    obtain ⟨p', hp, rfl⟩ := h
    simp only [Lf.holds, SF_inst_slot (P := P) (G := G) (v := v) (sl := sl) p p' hp]
  | .and p q, ψ, h => by
    simp only [SF.inst] at h
    split at h
    · rename_i a b ha hb
      simp only [Option.some.injEq] at h; subst h
      simp only [Lf.holds, SF_inst_slot (P := P) (G := G) (v := v) (sl := sl) p a ha,
        SF_inst_slot (P := P) (G := G) (v := v) (sl := sl) q b hb]
    · cases h
  | .or p q, ψ, h => by
    simp only [SF.inst] at h
    split at h
    · rename_i a b ha hb
      simp only [Option.some.injEq] at h; subst h
      simp only [Lf.holds, SF_inst_slot (P := P) (G := G) (v := v) (sl := sl) p a ha,
        SF_inst_slot (P := P) (G := G) (v := v) (sl := sl) q b hb]
    · cases h

theorem jholdsS_slot (s : JSit) (sl : String → List Nat → Nat → Bool) (σ : String → List Nat → Prop) :
    ∀ φ : JF, J.jholdsS s σ φ ↔ J.jholdsS ⟨s.ref, s.G, { s.v with slot := sl }⟩ σ φ
  | .tt => Iff.rfl
  | .ff => Iff.rfl
  | .denotes _ => Iff.rfl
  | .refIs _ _ => Iff.rfl
  | .coref _ _ => Iff.rfl
  | .attrIs _ _ _ => Iff.rfl
  | .route _ _ _ => Iff.rfl
  | .exists_ _ => Iff.rfl
  | .member _ _ => Iff.rfl
  | .slot _ _ => Iff.rfl
  | .disputes _ _ _ => Iff.rfl
  | .role d t φ => by
    simp only [jholdsS]
    constructor
    · rintro ⟨b, hb, ψ, hψ, hh⟩
      refine ⟨b, hb, ψ, hψ, ?_⟩
      unfold roleLf at hψ
      cases hβ : J.bindingOf b t with
      | none => simp [hβ] at hψ
      | some β =>
        simp only [hβ, Option.bind_some] at hψ
        exact (SF_inst_slot φ ψ hψ).1 hh
    · rintro ⟨b, hb, ψ, hψ, hh⟩
      refine ⟨b, hb, ψ, hψ, ?_⟩
      unfold roleLf at hψ
      cases hβ : J.bindingOf b t with
      | none => simp [hβ] at hψ
      | some β =>
        simp only [hβ, Option.bind_some] at hψ
        exact (SF_inst_slot (sl := sl) φ ψ hψ).2 hh
  | .not p => by simp only [jholdsS, jholdsS_slot s sl σ p]
  | .and p q => by simp only [jholdsS, jholdsS_slot s sl σ p, jholdsS_slot s sl σ q]
  | .or p q => by simp only [jholdsS, jholdsS_slot s sl σ p, jholdsS_slot s sl σ q]

theorem slotSem_slot (s : JSit) (sl : String → List Nat → Nat → Bool) :
    J.slotSem s = J.slotSem ⟨s.ref, s.G, { s.v with slot := sl }⟩ := by
  funext n args
  apply propext
  unfold slotSem slotLf
  constructor
  · rintro ⟨ψ, hψ, hh⟩
    refine ⟨ψ, hψ, ?_⟩
    cases hm : J.meaningOf n with
    | none => simp [hm] at hψ
    | some m => simp only [hm, Option.bind_some] at hψ; exact (SF_inst_slot m ψ hψ).1 hh
  · rintro ⟨ψ, hψ, hh⟩
    refine ⟨ψ, hψ, ?_⟩
    cases hm : J.meaningOf n with
    | none => simp [hm] at hψ
    | some m => simp only [hm, Option.bind_some] at hψ; exact (SF_inst_slot (sl := sl) m ψ hψ).2 hh

theorem jholds_slot (s : JSit) (sl : String → List Nat → Nat → Bool) (φ : JF) :
    J.jholds s φ ↔ J.jholds ⟨s.ref, s.G, { s.v with slot := sl }⟩ φ := by
  unfold jholds; rw [← J.slotSem_slot s sl]; exact J.jholdsS_slot s sl _ φ

/-- **Admissibility does not read slot copies.** -/
theorem JAdm_slot (s : JSit) (sl : String → List Nat → Nat → Bool) :
    J.JAdm s ↔ J.JAdm ⟨s.ref, s.G, { s.v with slot := sl }⟩ := by
  have htyp : J.typingOK s ↔ J.typingOK ⟨s.ref, s.G, { s.v with slot := sl }⟩ := by
    unfold typingOK
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨fun e he n hn hm => (SF_inst_slot _ n hn).1 (h1 e he n hn hm),
        fun e he f hf hh => h2 e he f hf ((SF_inst_slot _ f hf).2 hh), h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨fun e he n hn hm => (SF_inst_slot (sl := sl) _ n hn).2 (h1 e he n hn hm),
        fun e he f hf hh => h2 e he f hf ((SF_inst_slot (sl := sl) _ f hf).1 hh), h3, h4⟩
  constructor
  · intro h
    exact ⟨h.dom, h.exist, h.comp, fun r hr => h.rep r hr,
      fun c hc => (J.jholds_slot s sl c).1 (h.cons c hc), htyp.1 h.typ⟩
  · intro h
    exact ⟨h.dom, h.exist, h.comp, fun r hr => h.rep r hr,
      fun c hc => (J.jholds_slot s sl c).2 (h.cons c hc), htyp.2 h.typ⟩

theorem jAnsS_congr (s : JSit) (q : JQ) {σ σ' : String → List Nat → Prop} (h : ∀ n a, σ n a ↔ σ' n a) :
    J.jAnsS s q σ = J.jAnsS s q σ' := by
  have : σ = σ' := funext fun n => funext fun a => propext (h n a)
  rw [this]

theorem Within_congr (s : JSit) (q : JQ) {σ σ' : String → List Nat → Prop} (h : ∀ n a, σ n a ↔ σ' n a) :
    J.Within s q σ ↔ J.Within s q σ' := by
  have : σ = σ' := funext fun n => funext fun a => propext (h n a)
  rw [this]

theorem contractLf_slot {n : String} {a : List Nat} {lo hi : Lf} (h : J.contractLf n a = some (lo, hi))
    (G : Comp) (w : Val) (sl : String → List Nat → Nat → Bool) :
    (lo.holds J.pres G w ↔ lo.holds J.pres G { w with slot := sl }) ∧
      (hi.holds J.pres G w ↔ hi.holds J.pres G { w with slot := sl }) := by
  unfold contractLf at h
  split at h
  · split at h
    · rename_i K _ l' h' hl hh
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨SF_inst_slot _ _ hl, SF_inst_slot _ _ hh⟩
    · cases h
  · cases h

theorem Within_slot (ρ : Nat → Option Nat) (G : Comp) (w : Val) (sl : String → List Nat → Nat → Bool)
    (q : JQ) (σ : String → List Nat → Prop) :
    J.Within ⟨ρ, G, w⟩ q σ ↔ J.Within ⟨ρ, G, { w with slot := sl }⟩ q σ := by
  unfold Within
  constructor
  · intro h p hp lo hi hc
    obtain ⟨e1, e2⟩ := J.contractLf_slot hc G w sl
    exact ⟨fun hl => (h p hp lo hi hc).1 (e1.2 hl), fun hs => e2.1 ((h p hp lo hi hc).2 hs)⟩
  · intro h p hp lo hi hc
    obtain ⟨e1, e2⟩ := J.contractLf_slot hc G w sl
    exact ⟨fun hl => (h p hp lo hi hc).1 (e1.1 hl), fun hs => e2.2 ((h p hp lo hi hc).2 hs)⟩

theorem jAnsS_slot (s : JSit) (sl : String → List Nat → Nat → Bool) (q : JQ) (σ : String → List Nat → Prop) :
    J.jAnsS s q σ = J.jAnsS ⟨s.ref, s.G, { s.v with slot := sl }⟩ q σ := by
  unfold jAnsS
  have e1 := J.jholdsS_slot s sl σ q.pre
  have e2 := J.jholdsS_slot s sl σ q.body
  by_cases h1 : J.jholdsS s σ q.pre <;> by_cases h2 : J.jholdsS s σ q.body
  · simp only [h1, h2, ite_true, e1.1 h1, e2.1 h2]
  · simp only [h1, h2, ite_true, ite_false, e1.1 h1, (not_congr e2).1 h2]
  · simp only [h1, ite_false, (not_congr e1).1 h1]
  · simp only [h1, ite_false, (not_congr e1).1 h1]

/-! ## The check is exact -/

theorem adequacy_wf {q : JQ} {o : AdqOut} (h : J.adequacy q = o)
    (ho : (∃ ns, o = .unfaithful ns) ∨ (∃ ns, o = .unresolvedMeaning ns) ∨ ∃ v, o = .adequate v) :
    J.wf = true ∧ J.qOK q = true ∧ J.needs q = [] ∧ J.slotFree ∧
      (∀ n ∈ qSlots q, (J.contractOf n).isSome) ∧ J.ContractsUsable q ∧ J.contractNeeds q = [] := by
  unfold adequacy at h
  split at h
  · subst h; rcases ho with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  rename_i hw
  split at h
  · subst h; rcases ho with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  rename_i hn
  split at h
  · subst h; rcases ho with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  rename_i hsf
  split at h
  · subst h; rcases ho with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  rename_i hc
  split at h
  · subst h; rcases ho with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  rename_i hu
  split at h
  · subst h; rcases ho with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  rename_i hcn
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hw
  simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, not_not] at hn hu hcn
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hsf
  simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, not_not, List.filter_eq_nil_iff,
    Option.isNone_iff_eq_none] at hc
  refine ⟨hw.1, hw.2, hn, (J.slotFree_iff).1 hsf, fun n hn' => ?_, (J.unusableContracts_nil_iff q).1 hu, hcn⟩
  have := hc n hn'
  simpa [Option.isSome_iff_ne_none] using this

/-- **`unfaithful` is a present-but-violated contract**: some admissible situation puts a supplied
meaning outside its contract. -/
theorem adequacy_unfaithful {q : JQ} {ns : List String} (h : J.adequacy q = .unfaithful ns) :
    ¬ J.Faithful q := by
  obtain ⟨hw, -, -, -, -, -, -⟩ := J.adequacy_wf h (Or.inl ⟨ns, rfl⟩)
  have hs := J.wf_struct hw
  unfold adequacy at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · rename_i hu
    simp only [List.any_eq_true] at hu
    obtain ⟨l, hl, hu⟩ := hu
    obtain ⟨G, v, hA, hn⟩ := (J.unfaithfulAt_iff hs q l hl).1 hu
    exact fun hf => hn (hf _ hA)
  · split at h <;> cases h

/-- **`unresolvedMeaning` is a genuine dependence on the open meaning**: some admissible
situation has two contract-compatible interpretations giving different answers. -/
theorem adequacy_unresolved {q : JQ} {ns : List String} (h : J.adequacy q = .unresolvedMeaning ns) :
    ¬ J.MeaningInvariant q := by
  obtain ⟨hw, -, -, -, -, -, -⟩ := J.adequacy_wf h (Or.inr (Or.inl ⟨ns, rfl⟩))
  have hs := J.wf_struct hw
  unfold adequacy at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · rename_i hv
    simp only [List.any_eq_true] at hv
    obtain ⟨l, hl, hv⟩ := hv
    obtain ⟨G, v, hA, h0, h1, hd⟩ := (J.variesAt_iff hs q l hl).1 hv
    exact fun hi => hd (hi _ hA _ _ h0 h1)
  · cases h

/-- **`adequate` is sound**: the supplied meanings are faithful, the inquiry is meaning-invariant,
and the verdict is the joint verdict. -/
theorem adequacy_sound {q : JQ} {v : Cascade.Verdict} (h : J.adequacy q = .adequate v) :
    J.Faithful q ∧ J.MeaningInvariant q ∧ v = J.jVerdict q := by
  obtain ⟨hw, -, -, -, -, -, -⟩ := J.adequacy_wf h (Or.inr (Or.inr ⟨v, rfl⟩))
  have hs := J.wf_struct hw
  unfold adequacy at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i hu hv
  simp only [AdqOut.adequate.injEq] at h
  simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at hu hv
  refine ⟨?_, ?_, ?_⟩
  · intro s hA
    obtain ⟨ρ, G, w⟩ := s
    obtain ⟨hdom, -, -⟩ := (J.JAdm_iff ρ G w).1 hA
    obtain ⟨hl, hρ⟩ := J.rho_mem hdom
    by_contra hn
    have := (J.unfaithfulAt_iff hs q _ hl).2 ⟨G, w, by rw [hρ]; exact hA, by rw [hρ]; exact hn⟩
    rw [hu _ hl] at this; cases this
  · intro s hA σ σ' h0 h1
    obtain ⟨ρ, G, w⟩ := s
    obtain ⟨hdom, -, -⟩ := (J.JAdm_iff ρ G w).1 hA
    obtain ⟨hl, hρ⟩ := J.rho_mem hdom
    classical
    let sl : String → List Nat → Nat → Bool := fun n a c => if c = 0 then decide (σ n a) else decide (σ' n a)
    let w' : Val := { w with slot := sl }
    have hA' : J.JAdm ⟨ρ, G, w'⟩ := (J.JAdm_slot ⟨ρ, G, w⟩ sl).1 hA
    have e0 : ∀ n a, σc w' 0 n a ↔ σ n a := fun n a => by simp [σc, w', sl]
    have e1 : ∀ n a, σc w' 1 n a ↔ σ' n a := fun n a => by simp [σc, w', sl]
    have hw0 : J.Within ⟨ρ, G, w'⟩ q (σc w' 0) := by
      rw [J.Within_congr _ q e0]; exact (J.Within_slot ρ G w sl q σ).1 h0
    have hw1 : J.Within ⟨ρ, G, w'⟩ q (σc w' 1) := by
      rw [J.Within_congr _ q e1]; exact (J.Within_slot ρ G w sl q σ').1 h1
    by_contra hd
    have hd' : J.jAnsS ⟨ρ, G, w'⟩ q (σc w' 0) ≠ J.jAnsS ⟨ρ, G, w'⟩ q (σc w' 1) := by
      rw [J.jAnsS_congr _ q e0, J.jAnsS_congr _ q e1]
      rw [← J.jAnsS_slot ⟨ρ, G, w⟩ sl q σ, ← J.jAnsS_slot ⟨ρ, G, w⟩ sl q σ']
      exact hd
    have := (J.variesAt_iff hs q _ hl).2 ⟨G, w', by rw [hρ]; exact hA', by rw [hρ]; exact hw0,
      by rw [hρ]; exact hw1, by rw [hρ]; exact hd'⟩
    rw [hv _ hl] at this; cases this
  · subst h
    unfold jVerdict
    congr 1
    rcases hp : J.possAll q with ⟨y, n, i⟩
    have hy := J.possAll_yes q; have hn' := J.possAll_no q; have hi := J.possAll_inap q
    rw [hp] at hy hn' hi
    simp only at hy hn' hi
    classical
    have ey : y = decide (J.JPossible q .yes) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, hy, J.jPossible_iff hs]
    have en : n = decide (J.JPossible q .no) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, hn', J.jPossible_iff hs]
    have ei : i = decide (J.JPossible q .inapplicable) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, hi, J.jPossible_iff hs]
    rw [ey, en, ei]

/-! ## A sufficient condition that needs no search -/

/-- A joint formula reads the slot interpretation only at its own instances. -/
theorem jholdsS_congr_insts (s : JSit) {σ σ' : String → List Nat → Prop} : ∀ φ : JF,
    (∀ p ∈ instsF s.ref φ, (σ p.1 p.2 ↔ σ' p.1 p.2)) → (J.jholdsS s σ φ ↔ J.jholdsS s σ' φ)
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
    split
    · rename_i args hm
      exact h (name, args) (by simp [instsF, JF.slotOccs, hm])
    · exact Iff.rfl
  | .not p, h => by
    simp only [jholdsS]
    rw [jholdsS_congr_insts s p (fun x hx => h x hx)]
  | .and p q, h => by
    simp only [jholdsS]
    rw [jholdsS_congr_insts s p (fun x hx => h x (by
          simp only [instsF, JF.slotOccs, List.filterMap_append, List.mem_append]; exact Or.inl hx)),
        jholdsS_congr_insts s q (fun x hx => h x (by
          simp only [instsF, JF.slotOccs, List.filterMap_append, List.mem_append]; exact Or.inr hx))]
  | .or p q, h => by
    simp only [jholdsS]
    rw [jholdsS_congr_insts s p (fun x hx => h x (by
          simp only [instsF, JF.slotOccs, List.filterMap_append, List.mem_append]; exact Or.inl hx)),
        jholdsS_congr_insts s q (fun x hx => h x (by
          simp only [instsF, JF.slotOccs, List.filterMap_append, List.mem_append]; exact Or.inr hx))]

theorem insts_eq (ρ : Nat → Option Nat) (q : JQ) : insts ρ q = instsF ρ q.pre ++ instsF ρ q.body := by
  simp [insts, occs, instsF, List.filterMap_append]

/-- The answer depends on the slot interpretation only at the question's instances. -/
theorem jAnsS_congr_insts (s : JSit) (q : JQ) {σ σ' : String → List Nat → Prop}
    (h : ∀ p ∈ insts s.ref q, (σ p.1 p.2 ↔ σ' p.1 p.2)) : J.jAnsS s q σ = J.jAnsS s q σ' := by
  rw [insts_eq] at h
  have hp := J.jholdsS_congr_insts s q.pre (fun x hx => h x (List.mem_append_left _ hx))
  have hb := J.jholdsS_congr_insts s q.body (fun x hx => h x (List.mem_append_right _ hx))
  classical
  unfold jAnsS
  by_cases h1 : J.jholdsS s σ q.pre
  · have h1' := hp.1 h1
    by_cases h2 : J.jholdsS s σ q.body
    · have h2' := hb.1 h2
      simp only [h1, h1', h2, h2', ite_true]
    · have h2' : ¬ J.jholdsS s σ' q.body := fun x => h2 (hb.2 x)
      simp only [h1, h1', h2, h2', ite_true, ite_false]
  · have h1' : ¬ J.jholdsS s σ' q.pre := fun x => h1 (hp.2 x)
    simp only [h1, h1', ite_false]

/-- **Exact contracts equal to the supplied meanings suffice**: if every slot instance the question
can use (under any reference assignment) has a contract whose lower and upper bounds coincide and
equal the supplied meaning there, the meanings are faithful and the inquiry is meaning-invariant.
The premise is about the supplies alone; no search is involved. -/
theorem faithful_invariant_of_exact {q : JQ}
    (hex : ∀ ρ, ∀ p ∈ insts ρ q, ∃ φ, J.contractLf p.1 p.2 = some (φ, φ) ∧ J.slotLf p.1 p.2 = some φ) :
    J.Faithful q ∧ J.MeaningInvariant q := by
  refine ⟨fun s _ p hp lo hi hc => ?_, fun s _ σ σ' h0 h1 => ?_⟩
  · obtain ⟨φ, hc', hs⟩ := hex s.ref p hp
    rw [hc'] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨fun h => ⟨φ, hs, h⟩, fun ⟨φ', h1, h2⟩ => by rw [hs] at h1; cases h1; exact h2⟩
  · apply J.jAnsS_congr_insts
    intro p hp
    obtain ⟨φ, hc, -⟩ := hex s.ref p hp
    have a := h0 p hp φ φ hc
    have b := h1 p hp φ φ hc
    exact ⟨fun x => b.1 (a.2 x), fun x => a.1 (b.2 x)⟩

/-- **Supply completeness of a decided adequacy outcome.**  When `adequacy` decides (`unfaithful`,
`unresolvedMeaning` or `adequate`), then for every reference assignment drawn from the candidate
lists — every assignment the checks evaluate, admissible or not — every slot instance the question
reads instantiates both its supplied meaning and its contract, so neither the meaning's `ff`
default nor a vacuous contract is ever used, and every membership read by a contract bound at such
an instance has supplied type content.  (Instances read by constraints are covered by
`needs_nil_slot`; memberships of the evaluated formula by `needs_nil_mem`.) -/
theorem adequacy_supplied {q : JQ} {o : AdqOut} (h : J.adequacy q = o)
    (ho : (∃ ns, o = .unfaithful ns) ∨ (∃ ns, o = .unresolvedMeaning ns) ∨ ∃ v, o = .adequate v)
    {ρ : Nat → Option Nat} (hρ : ∀ d, ρ d ∈ J.candOf d) {p : String × List Nat} (hp : p ∈ insts ρ q) :
    (∃ ψ, J.slotLf p.1 p.2 = some ψ) ∧ ∃ lo hi, J.contractLf p.1 p.2 = some (lo, hi) ∧
      ∀ b t, Atom.mem b t ∈ (Lf.and lo hi).atoms → J.hasEntry b t = true := by
  obtain ⟨-, -, hn, -, -, hu, hcn⟩ := J.adequacy_wf h ho
  have hp' := hp
  rw [insts_eq] at hp'
  have hm : ∃ ψ, J.slotLf p.1 p.2 = some ψ := by
    rcases List.mem_append.1 hp' with h1 | h1
    · exact J.needs_nil_slot hn hρ (by simp) h1
    · exact J.needs_nil_slot hn hρ (by simp) h1
  obtain ⟨lo, hi, hc⟩ := hu ρ hρ p hp
  exact ⟨hm, lo, hi, hc, fun b t hbt => J.contractNeeds_nil_mem hcn hρ hp hc hbt⟩

/-- **A question without domain slots** has faithful meanings and is meaning-invariant. -/
theorem faithful_invariant_of_slotless {q : JQ} (ho : occs q = []) :
    J.Faithful q ∧ J.MeaningInvariant q :=
  J.faithful_invariant_of_exact (fun ρ p hp => by simp [insts, ho] at hp)

end JInput
end Joint
end Form

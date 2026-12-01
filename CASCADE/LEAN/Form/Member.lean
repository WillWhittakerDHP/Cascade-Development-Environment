import Form.Joint

/-!
# Form.Member — modeled type membership in joint situations, connected to assessment

## Membership as a component of the situation

`Form.assessType` is an **explicit evidence policy**: a decision table over supplied
classification facts and the status of necessary criteria, with no completion-level membership
predicate.  This module supplies an **independently interpreted** membership.

In a joint situation (`Form.Joint.JSit`) the valuation component `v.mem b t` is the **modeled
membership** of referent `b` in type `t`.  It is not computed by any assessor.  What constrains it
is supplied content, stated declaratively in `JInput.typingOK`:

* **necessary conditions**: membership implies the interpretation's classification criteria of
  `t` and the supplied further conditions `TypeDef.nec`, read through the entry's role bindings,
  (the agreement of a bearer's bindings on the roles the declared slot maps identify is a
  well-formedness condition, `JInput.bindingChecks`);
* **sufficient conditions**: `TypeDef.suff` implies membership;
* **generalization** along the closure of the supplied generalizations (`JInput.genStar`,
  `genStar_iff`), and **incompatibility** inherited downward along it (`JInput.exclStar`),
  between types of the same bearer.  Every declared supertype of a typed type needs its own typing
  entry for the bearer (`JInput.needs` names it otherwise), so the supertype's content is imposed
  too and membership is inherited along the whole closure (`needs_nil_inherit`);
* **classification evidence** is an attributed claim (`Claim.cls`) under its source's treatment:
  a trusted source *constrains* membership, a recorded or rejected source imposes nothing.

So necessary criteria are not sufficient (`Form.JointDemo.criteria_hold_without_membership`), a member can violate a conformance requirement (requirements are not
membership conditions), and a supported policy outcome is not membership.

## Raw and restricted families

The **raw observational family** (`rawOf`) is the joint family without classification evidence
(classification *reports*; supplied joint constraints are assumptions of the input, not
classification evidence, and are kept).
The family with the evidence is exactly the raw family intersected with the evidence's treatment
(`restricted_iff`); evidence from recorded or rejected sources does not restrict at all
(`untrusted_cls_inert`).  `clsWarrant` lists each classification claim with the treatment that
warrants (or does not warrant) the restriction.  Nothing is deleted from the raw family to make a
hypothesis verify itself: if trusted evidence contradicts the observations and type content, the
restricted family is empty and the status is `emptyFamily`, never `established`.

## Membership status and explanation questions (exact)

`memAssess J d t` reads the joint verdict of `⟨denotes d, member d t⟩`: `established` (a member
wherever `d` refers), `refuted`, `unresolved` (both occur), `neverRefers`, `emptyFamily`, with
characterization theorems; malformed declarations and missing type content are reported, never
read as a status.  `exists_` decides whether some admissible situation satisfies a joint formula,
exactly (`exists_true_sound`, `exists_false_sound`: each answer is proved to mean what it says);
the explanation questions below use it,
so a member violating a requirement with an uncertain criterion and an uncertain requirement is
**decided**, not left unassessed (contrast `Form.Pres.viabNoGiven`, `jointLeaf_y_certain`).
-/

namespace Form
namespace Joint
namespace JInput
variable (J : JInput)

/-! ## Deciding whether some admissible situation satisfies a joint formula -/

/-- Some admissible situation satisfies `φ`?  (`none`: malformed or blocked.) -/
def exists_ (φ : JF) : Option Bool :=
  match J.jointAsk ⟨φ, .tt⟩ with
  | .verdict v => some (match v with
    | .noAdmissible => false
    | .determined a => a == .yes
    | .underdetermined p => p.yes)
  | _ => none

theorem jVerdict_yes_iff (q : JQ) :
    (∃ p, J.jVerdict q = .underdetermined p ∧ p.yes = true) ∨ J.jVerdict q = .determined .yes ↔
      J.JPossible q .yes := by
  classical
  unfold jVerdict
  generalize hy : decide (J.JPossible q .yes) = y
  generalize hn : decide (J.JPossible q .no) = n
  generalize hi : decide (J.JPossible q .inapplicable) = i
  have : J.JPossible q .yes ↔ y = true := by rw [← hy]; simp
  rw [this]
  cases y <;> cases n <;> cases i <;> simp [Cascade.Verdict.ofPoss]

/-- **`exists_` is exact**: `some true` means some admissible situation satisfies `φ`. -/
theorem exists_true_sound {φ : JF} (h : J.exists_ φ = some true) : ∃ s, J.JAdm s ∧ J.jholds s φ := by
  unfold exists_ at h
  split at h
  · rename_i v hv
    have hv' := J.jointAsk_eq hv; subst hv'
    simp only [Option.some.injEq] at h
    have hp : J.JPossible ⟨φ, .tt⟩ .yes := by
      rw [← J.jVerdict_yes_iff]
      revert h
      cases J.jVerdict ⟨φ, .tt⟩ with
      | noAdmissible => simp
      | determined a => cases a <;> simp
      | underdetermined p => intro h; exact Or.inl ⟨p, rfl, h⟩
    obtain ⟨s, hs, ha⟩ := hp
    refine ⟨s, hs, ?_⟩
    unfold jAns at ha
    split at ha
    · assumption
    · cases ha
  · cases h

/-- `some false` means no admissible situation satisfies `φ`. -/
theorem exists_false_sound {φ : JF} (h : J.exists_ φ = some false) : ¬ ∃ s, J.JAdm s ∧ J.jholds s φ := by
  unfold exists_ at h
  split at h
  · rename_i v hv
    have hv' := J.jointAsk_eq hv; subst hv'
    simp only [Option.some.injEq] at h
    rintro ⟨s, hs, hφ⟩
    have hp : J.JPossible ⟨φ, .tt⟩ .yes := ⟨s, hs, by
      simp only [jAns]; rw [ite_eq_left hφ, ite_eq_left (by simp [jholds, jholdsS])]⟩
    rw [← J.jVerdict_yes_iff] at hp
    rcases hp with ⟨p, hp, hy⟩ | hp <;> rw [hp] at h <;> simp_all
  · cases h

/-! ## Membership status -/

/-- Modeled membership of `d`'s referent in `t`, over the joint family. -/
inductive MemStatus where
  /-- a member in every admissible situation in which `d` refers (and it refers in some) -/
  | established
  /-- a non-member in every admissible situation in which `d` refers (and it refers in some) -/
  | refuted
  /-- member in some admissible situation, non-member in another -/
  | unresolved
  /-- `d` refers in no admissible situation (the family is nonempty) -/
  | neverRefers
  /-- no admissible situation -/
  | emptyFamily
  deriving DecidableEq, Repr

/-- Outcomes of a membership assessment. -/
inductive MemOut where
  | malformed (why : String)
  | blocked (ns : List JNeed)
  | status (m : MemStatus)
  deriving DecidableEq, Repr

/-- The membership question `⟨denotes d, member d t⟩`. -/
def memQ (d : Nat) (t : String) : JQ := ⟨.denotes d, .member d t⟩

def MemStatus.ofPoss (p : Cascade.Poss) : MemStatus :=
  if p.yes && p.no then .unresolved
  else if p.yes then .established
  else if p.no then .refuted
  else if p.inap then .neverRefers
  else .emptyFamily

/-- **The executable membership assessment** (exact; reads the joint family, not a policy). -/
def memAssess (d : Nat) (t : String) : MemOut :=
  if !(J.wf && J.qOK (memQ d t)) then .malformed (J.whyMalformed (memQ d t))
  else if !(J.needs (memQ d t)).isEmpty then .blocked (J.needs (memQ d t))
  else .status (MemStatus.ofPoss (J.possAll (memQ d t)))

theorem jPossible_member (d : Nat) (t : String) :
    (J.JPossible (memQ d t) .yes ↔ ∃ s, J.JAdm s ∧ ∃ b, s.ref d = some b ∧ s.v.mem b t = true) ∧
    (J.JPossible (memQ d t) .no ↔ ∃ s, J.JAdm s ∧ ∃ b, s.ref d = some b ∧ s.v.mem b t = false) ∧
    (J.JPossible (memQ d t) .inapplicable ↔ ∃ s, J.JAdm s ∧ s.ref d = none) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨s, hs, ha⟩
    refine ⟨s, hs, ?_⟩
    simp only [jAns, memQ, jholds, jholdsS] at ha
    split at ha
    · split at ha
      · assumption
      · cases ha
    · cases ha
  · rintro ⟨s, hs, b, hb, hm⟩
    exact ⟨s, hs, by simp [jAns, memQ, jholds, jholdsS, hb, hm]⟩
  · rintro ⟨s, hs, ha⟩
    refine ⟨s, hs, ?_⟩
    simp only [jAns, memQ, jholds, jholdsS] at ha
    split at ha
    · rename_i hd
      split at ha
      · cases ha
      · rename_i hm
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hd
        exact ⟨b, hb, by simpa [hb] using hm⟩
    · cases ha
  · rintro ⟨s, hs, b, hb, hm⟩
    exact ⟨s, hs, by simp [jAns, memQ, jholds, jholdsS, hb, hm]⟩
  · rintro ⟨s, hs, ha⟩
    refine ⟨s, hs, ?_⟩
    simp only [jAns, memQ, jholds, jholdsS] at ha
    split at ha
    · split at ha <;> cases ha
    · rename_i hd; simpa using hd
  · rintro ⟨s, hs, hd⟩
    exact ⟨s, hs, by simp [jAns, memQ, jholds, jholdsS, hd]⟩

theorem memAssess_status {d : Nat} {t : String} {m : MemStatus} (h : J.memAssess d t = .status m) :
    J.wf = true ∧ m = MemStatus.ofPoss (J.possAll (memQ d t)) := by
  unfold memAssess at h
  split at h; · cases h
  rename_i hw
  split at h; · cases h
  simp only [MemOut.status.injEq] at h
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hw
  exact ⟨hw.1, h.symm⟩

theorem possAll_member_iff (hs : J.pres.struct = true) (d : Nat) (t : String) :
    ((J.possAll (memQ d t)).yes = true ↔ ∃ s, J.JAdm s ∧ ∃ b, s.ref d = some b ∧ s.v.mem b t = true) ∧
    ((J.possAll (memQ d t)).no = true ↔ ∃ s, J.JAdm s ∧ ∃ b, s.ref d = some b ∧ s.v.mem b t = false) ∧
    ((J.possAll (memQ d t)).inap = true ↔ ∃ s, J.JAdm s ∧ s.ref d = none) := by
  obtain ⟨hy, hn, hi⟩ := J.jPossible_member d t
  refine ⟨?_, ?_, ?_⟩
  · rw [J.possAll_yes, ← hy, J.jPossible_iff hs]
  · rw [J.possAll_no, ← hn, J.jPossible_iff hs]
  · rw [J.possAll_inap, ← hi, J.jPossible_iff hs]

/-- **`established` means modeled membership wherever `d` refers.** -/
theorem memAssess_established {d : Nat} {t : String} (h : J.memAssess d t = .status .established) :
    (∃ s, J.JAdm s ∧ ∃ b, s.ref d = some b) ∧
      ∀ s, J.JAdm s → ∀ b, s.ref d = some b → s.v.mem b t = true := by
  obtain ⟨hw, hm⟩ := J.memAssess_status h
  obtain ⟨hy, hn, -⟩ := J.possAll_member_iff (J.wf_struct hw) d t
  unfold MemStatus.ofPoss at hm
  split at hm
  · cases hm
  · split at hm
    · rename_i h1 h2
      obtain ⟨s, hs, b, hb, -⟩ := hy.1 h2
      refine ⟨⟨s, hs, b, hb⟩, fun s' hs' b' hb' => ?_⟩
      cases hv : s'.v.mem b' t
      · have := hn.2 ⟨s', hs', b', hb', hv⟩
        simp_all
      · rfl
    · split at hm <;> (try split at hm) <;> cases hm

/-- **`refuted` means modeled non-membership wherever `d` refers.** -/
theorem memAssess_refuted {d : Nat} {t : String} (h : J.memAssess d t = .status .refuted) :
    (∃ s, J.JAdm s ∧ ∃ b, s.ref d = some b) ∧
      ∀ s, J.JAdm s → ∀ b, s.ref d = some b → s.v.mem b t = false := by
  obtain ⟨hw, hm⟩ := J.memAssess_status h
  obtain ⟨hy, hn, -⟩ := J.possAll_member_iff (J.wf_struct hw) d t
  unfold MemStatus.ofPoss at hm
  split at hm
  · cases hm
  · split at hm
    · cases hm
    · split at hm
      · rename_i h1 h2 h3
        obtain ⟨s, hs, b, hb, -⟩ := hn.1 h3
        refine ⟨⟨s, hs, b, hb⟩, fun s' hs' b' hb' => ?_⟩
        cases hv : s'.v.mem b' t
        · rfl
        · have := hy.2 ⟨s', hs', b', hb', hv⟩
          simp_all
      · split at hm <;> cases hm

/-- **`unresolved` means both occur**, each in an admissible situation. -/
theorem memAssess_unresolved {d : Nat} {t : String} (h : J.memAssess d t = .status .unresolved) :
    (∃ s, J.JAdm s ∧ ∃ b, s.ref d = some b ∧ s.v.mem b t = true) ∧
      (∃ s, J.JAdm s ∧ ∃ b, s.ref d = some b ∧ s.v.mem b t = false) := by
  obtain ⟨hw, hm⟩ := J.memAssess_status h
  obtain ⟨hy, hn, -⟩ := J.possAll_member_iff (J.wf_struct hw) d t
  unfold MemStatus.ofPoss at hm
  split at hm
  · rename_i h1
    simp only [Bool.and_eq_true] at h1
    exact ⟨hy.1 h1.1, hn.1 h1.2⟩
  · split at hm
    · cases hm
    · split at hm
      · cases hm
      · split at hm <;> cases hm

theorem MemStatus.ofPoss_empty {p : Cascade.Poss} (h : MemStatus.ofPoss p = .emptyFamily) :
    p.yes = false ∧ p.no = false ∧ p.inap = false := by
  rcases p with ⟨_ | _, _ | _, _ | _⟩ <;> simp_all [MemStatus.ofPoss]

/-- **`emptyFamily` means no admissible situation.** -/
theorem memAssess_empty {d : Nat} {t : String} (h : J.memAssess d t = .status .emptyFamily) :
    ¬ ∃ s, J.JAdm s := by
  obtain ⟨hw, hm⟩ := J.memAssess_status h
  obtain ⟨hy, hn, hi⟩ := J.possAll_member_iff (J.wf_struct hw) d t
  obtain ⟨e1, e2, e3⟩ := MemStatus.ofPoss_empty hm.symm
  rintro ⟨s, hs⟩
  cases hr : s.ref d with
  | none => have := hi.2 ⟨s, hs, hr⟩; simp_all
  | some b =>
    cases hv : s.v.mem b t
    · have := hn.2 ⟨s, hs, b, hr, hv⟩; simp_all
    · have := hy.2 ⟨s, hs, b, hr, hv⟩; simp_all

/-! ## Raw and evidence-restricted families -/

/-- Classification claims. -/
def isCls (r : JReport) : Bool :=
  match r.claim with
  | .cls .. => true
  | _ => false

/-- **The raw observational family**: the same input without classification evidence (and without
the rejections of sources left with no report, so that a well-formed input has a well-formed raw
family). -/
def rawOf : JInput :=
  { J with reports := J.reports.filter (fun r => !isCls r),
           rejected := J.rejected.filter (fun x => (J.reports.filter (fun r => !isCls r)).any (fun r => r.source == x)) }

/-- **A well-formed input has a well-formed raw family**: only reports and rejections change, and
every check reading them still holds. -/
theorem wf_rawOf (h : J.wf = true) : J.rawOf.wf = true := by
  have hsub : ∀ r ∈ J.rawOf.reports, r ∈ J.reports := fun r hr => (List.mem_filter.1 hr).1
  simp only [wf, declsOK, declChecks, namesChecks, bindingChecks, policyChecks, interpChecks,
    rolesChecks, List.cons_append, List.nil_append, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true] at h ⊢
  obtain ⟨hp, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30⟩ := h
  refine ⟨hp, h1, h2, ?_, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_, h16, h17, h18, h19,
    h20, h21, ?_, ?_, h24, h25, h26, h27, h28, h29, h30⟩
  · simp only [List.all_eq_true] at h3 ⊢
    exact fun r hr => h3 r (hsub r hr)
  · simp only [List.all_eq_true] at h15 ⊢
    exact fun r hr => h15 r (hsub r hr)
  · simp only [List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq] at h22 ⊢
    intro r hr
    rcases h22 r (hsub r hr) with hrej | hpol
    · left
      simp only [rawOf, List.mem_filter, List.any_eq_true, beq_iff_eq]
      exact ⟨hrej, r, List.mem_filter.1 hr, rfl⟩
    · right; exact hpol
  · simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq] at h23 ⊢
    intro x hx
    simp only [rawOf, List.mem_filter, List.any_eq_true, beq_iff_eq] at hx
    obtain ⟨-, r, hr, hrx⟩ := hx
    exact ⟨r, List.mem_filter.2 hr, hrx⟩

/-- The classification claims with the treatment that warrants (constrains, qualifies) or does
not warrant (records, rejects) a restriction of the family. -/
def clsWarrant : List (JReport × Treat) :=
  (J.reports.filter isCls).map (fun r => (r, J.treatOf r.source))

theorem jholds_rawOf (s : JSit) (φ : JF) : (J.rawOf).jholds s φ ↔ J.jholds s φ :=
  J.jholds_congr (J' := J.rawOf) rfl rfl rfl s φ
theorem typingOK_rawOf (s : JSit) : (J.rawOf).typingOK s = J.typingOK s :=
  propext (J.typingOK_congr (J' := J.rawOf) rfl rfl rfl rfl s)

/-- A report kept in the raw family keeps its treatment. -/
theorem reportOK_rawOf {r : JReport} (hr : r ∈ J.rawOf.reports) (s : JSit) :
    J.rawOf.reportOK s r ↔ J.reportOK s r := by
  have ht : J.rawOf.treatOf r.source = J.treatOf r.source := by
    have hin : (r.source ∈ J.rawOf.rejected) ↔ r.source ∈ J.rejected := by
      have hr' : r ∈ J.reports ∧ (!isCls r) = true := List.mem_filter.1 hr
      simp only [rawOf, List.mem_filter, List.any_eq_true, beq_iff_eq, and_iff_left_iff_imp]
      exact fun _ => ⟨r, hr', rfl⟩
    unfold treatOf
    by_cases h : r.source ∈ J.rejected
    · simp only [hin.2 h, h, ite_true]
    · have h2 : r.source ∉ J.rawOf.rejected := fun h' => h (hin.1 h')
      simp only [h, h2, ite_false]; rfl
  unfold reportOK
  rw [ht]; rfl

/-- **The restricted family is the raw family intersected with the classification evidence under
its treatment.** -/
theorem restricted_iff (s : JSit) :
    J.JAdm s ↔ (J.rawOf).JAdm s ∧ ∀ r ∈ J.reports, isCls r = true → J.reportOK s r := by
  constructor
  · intro h
    refine ⟨⟨h.dom, h.exist, h.comp, fun r hr => (J.reportOK_rawOf hr s).2 (h.rep r (List.mem_filter.1 hr).1),
      fun c hc => (J.jholds_rawOf s c).2 (h.cons c hc), (J.typingOK_rawOf s) ▸ h.typ⟩,
      fun r hr _ => h.rep r hr⟩
  · rintro ⟨h, hc⟩
    refine ⟨h.dom, h.exist, h.comp, fun r hr => ?_, fun c hc => (J.jholds_rawOf s c).1 (h.cons c hc),
      (J.typingOK_rawOf s) ▸ h.typ⟩
    cases hcl : isCls r
    · have hr' : r ∈ J.rawOf.reports := List.mem_filter.2 ⟨hr, by simp [hcl]⟩
      exact (J.reportOK_rawOf hr' s).1 (h.rep r hr')
    · exact hc r hr hcl

/-- **Untrusted classification evidence is inert**: when every classification claim is recorded or
rejected, the family is the raw family. -/
theorem untrusted_cls_inert
    (hu : ∀ r ∈ J.reports, isCls r = true → J.treatOf r.source = .records ∨ J.treatOf r.source = .rejects)
    (s : JSit) : J.JAdm s ↔ (J.rawOf).JAdm s := by
  rw [J.restricted_iff]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, fun r hr hc => ?_⟩
    unfold reportOK
    rcases hu r hr hc with h' | h' <;> rw [h'] <;> trivial

/-! ## Exact explanation questions about membership and a requirement -/

/-- The focal description `d` is read as a `t`; `q` is a role-level requirement of `t`. -/
def memberViolates (d : Nat) (t : String) (q : SF Term) : JF :=
  .and (.member d t) (.not (.role d t q))

/-- The departure from `q` by a referent that is not a member of `t` (misclassification). -/
def nonMemberViolates (d : Nat) (t : String) (q : SF Term) : JF :=
  .and (.denotes d) (.and (.not (.member d t)) (.not (.role d t q)))

/-- Necessary criteria (the interpretation's, through the bindings) hold without membership. -/
def criteriaWithoutMembership (d : Nat) (t : String) : JF :=
  .and (.role d t (J.necSF t)) (.and (.denotes d) (.not (.member d t)))

end JInput
end Joint
end Form

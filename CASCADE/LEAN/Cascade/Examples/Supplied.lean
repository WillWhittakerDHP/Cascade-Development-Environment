import Cascade.Reference.VaryingEvaluator

/-!
# Cascade.Examples.Supplied — reference questions over supplied structural relations, decided

Worked cases for the reference evaluator over certified suppliers (`Cascade.Supplied.run`,
`Cascade.Supplied.runFamily`).  No organization is
involved.  Each semantic verdict is proved from the definitions; each evaluator outcome follows
from the end-to-end theorems.

| case | what it establishes |
|---|---|
| `room_run` | an incidence table, no higraph: the evaluator decides a structural question |
| `old_vocabulary_agree`, `extended_differs` | two suppliers agreeing on the old wholes give every old question one verdict and differ on an extended one |
| `varying_family` | a listed family whose verdict differs from every fixed-supplier reading, the union and the intersection readings included |
| `interval_mixed` | an interval whose verdict differs from the reading by its two extremes; the irrelevant open entry costs nothing; one entry fewer of allowance stops |
| `qualification_run` | a qualification over a participating bearer, an existing bearer that participates in nothing, and a description that denotes nothing |
| `empty_answered` | an empty listed family and an inconsistent constraint are answered *no admissible situation*; a contradictory interval has an empty family of suppliers |
-/

namespace Cascade.Examples.Supplied
open Cascade Cascade.Reference Cascade.Supplied
open Classical

/-! ## Tools -/

/-- The interpretation in which description `d` denotes `l[d]` (nothing beyond the list), every
bearer exists and every attribute is false. -/
def world (l : List (Option Nat)) : World := ⟨fun d => l.getD d none, fun _ => true, fun _ _ => false⟩

/-- Such an interpretation respects a candidate table it is drawn from. -/
theorem world_dom (I : InputA) (l : List (Option Nat)) (hl : l.length = I.nDesc)
    (h : ∀ i (hi : i < l.length), l[i] ∈ I.cands.getD i []) : ∀ d, (world l).ref d ∈ I.candOf d := by
  intro d
  by_cases hd : d < I.nDesc
  · have hd' : d < l.length := by omega
    have := h d hd'
    simpa [world, InputA.candOf, hd, List.getD_eq_getElem?_getD, hd'] using this
  · have hd' : l.length ≤ d := by omega
    simp [world, InputA.candOf, hd, List.getD_eq_getElem?_getD, hd']

/-- Without constraints and reports, such an interpretation is admissible under every supplier. -/
theorem world_admissible {A : Atoms} {I : InputA} (hc : I.constraints = []) (hr : I.reports = [])
    (l : List (Option Nat)) (hl : l.length = I.nDesc)
    (h : ∀ i (hi : i < l.length), l[i] ∈ I.cands.getD i []) : AdmissibleA A I (world l) where
  dom := world_dom I l hl h
  exist := fun _ _ _ _ => rfl
  cons := by rw [hc]; intro c hc'; cases hc'
  rep := by rw [hr]; intro r hr'; cases hr'

theorem answer_yes {A : Atoms} {I : InputA} {q : Question} {W : World}
    (h1 : fsemA A I.nDesc W I.laws [] q.presup) (h2 : fsemA A I.nDesc W I.laws [] q.body) :
    answerOfA A I q W = .yes := by
  unfold answerOfA; rw [ite_eq_left h1, ite_eq_left h2]

theorem answer_no {A : Atoms} {I : InputA} {q : Question} {W : World}
    (h1 : fsemA A I.nDesc W I.laws [] q.presup) (h2 : ¬ fsemA A I.nDesc W I.laws [] q.body) :
    answerOfA A I q W = .no := by
  unfold answerOfA; rw [ite_eq_left h1, ite_eq_right h2]

/-- The answer of a question with presupposition `tt`: `yes` exactly when the body holds. -/
theorem answer_tt {A : Atoms} {I : InputA} {q : Question} (hq : q.presup = .tt) (W : World) :
    answerOfA A I q W = if fsemA A I.nDesc W I.laws [] q.body then .yes else .no := by
  unfold answerOfA
  have : fsemA A I.nDesc W I.laws [] q.presup := by rw [hq, fsemA]; trivial
  rw [ite_eq_left this]

/-- A verdict is computed from any possible-answer set that is exact. -/
theorem verdict_of {A : Atoms} {I : InputA} {q : Question} (p : Poss)
    (h : ∀ a, p.has a = true ↔ PossibleAnsA A I q a) : semanticAnswerA A I q = Verdict.ofPoss p :=
  ofPoss_eq_of_has fun a => by rw [possSemA_has, h a]

theorem verdictOver_of {𝒜 : Set Atoms} {I : InputA} {q : Question} (p : Poss)
    (h : ∀ a, p.has a = true ↔ PossibleAnsOver 𝒜 I q a) :
    semanticAnswerOver 𝒜 I q = Verdict.ofPoss p :=
  ofPoss_eq_of_has fun a => by rw [possSemOver_has, h a]

/-- An admitted table. -/
theorem admitted (T : AtomTable) (h : T.problems = []) : T.InVocabulary :=
  (T.problems_eq_nil_iff).1 h

/-- An admitted family. -/
theorem admittedF (F : SupplierFamily) (h : F.problems = []) : F.Admitted :=
  (F.problems_eq_nil_iff).1 h

/-- A refused family. -/
theorem refusedF (F : SupplierFamily) (h : F.problems ≠ []) : ¬ F.Admitted :=
  fun hF => h ((F.problems_eq_nil_iff).2 hF)

/-- Structural atoms of an atom table read its entries. -/
theorem table_constituent (T : AtomTable) (X b : Nat) :
    T.toAtoms.constituent X b ↔ (Key.constituent X, b) ∈ T.entries := Iff.rfl

/-! ## An incidence table, no higraph -/

/-- One description that denotes bearer 0 or bearer 1. -/
def Iroom : InputA := ⟨1, [[some 0, some 1]], [], [], [], []⟩

/-- Bearer 0 is in room 0, bearer 1 in room 1. -/
def Troom : AtomTable := ⟨2, [(.constituent 0, 0), (.constituent 1, 1)]⟩

/-- "Is the bearer of `d0` in room 0?" -/
def qRoom : Question := ⟨.tt, .constituent 0 (.d 0)⟩

theorem fsem_qRoom (W : World) :
    fsemA Troom.toAtoms Iroom.nDesc W Iroom.laws [] qRoom.body ↔ W.ref 0 = some 0 := by
  simp only [qRoom, fsemA, Tm.eval, table_constituent, Troom]
  constructor
  · rintro ⟨b, hb, hm⟩
    simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, List.not_mem_nil,
      or_false] at hm
    rcases hm with ⟨-, rfl⟩ | ⟨h, -⟩
    · exact hb
    · simp at h
  · intro h; exact ⟨0, h, by simp⟩

/-- **The incidence table leaves the room open**: both answers occur. -/
theorem room_semantic :
    semanticAnswerA Troom.toAtoms Iroom qRoom = .underdetermined ⟨true, true, false⟩ := by
  rw [verdict_of ⟨true, true, false⟩]; · rfl
  intro a
  have hadm : ∀ l : List (Option Nat), l.length = 1 → (∀ i (hi : i < l.length),
      l[i] ∈ Iroom.cands.getD i []) → AdmissibleA Troom.toAtoms Iroom (world l) :=
    fun l hl h => world_admissible rfl rfl l hl h
  cases a
  · simp only [Poss.has, true_iff]
    refine ⟨world [some 0], hadm _ rfl (by decide), ?_⟩
    rw [answer_tt rfl, if_pos ((fsem_qRoom (world [some 0])).2 rfl)]
  · simp only [Poss.has, true_iff]
    refine ⟨world [some 1], hadm _ rfl (by decide), ?_⟩
    rw [answer_tt rfl, if_neg (by rw [fsem_qRoom]; simp [world])]
  · simp only [Poss.has, Bool.false_eq_true, false_iff]
    rintro ⟨W, -, h⟩
    rw [answer_tt rfl] at h; split at h <;> cases h

/-- **The evaluator over the incidence table**: the semantic verdict. -/
theorem room_run :
    runTable Iroom Troom (.polar qRoom) none = .verdict (.underdetermined ⟨true, true, false⟩) := by
  rw [runTable_eq_semanticAnswerA _ _ _ (admitted _ rfl) (by decide) (by decide), room_semantic]

/-! ## Two suppliers that agree on the old vocabulary -/

/-- The old vocabulary is whole 0; both tables put bearer 0 in it.  Only `Text` puts bearer 0 in
the added whole 1. -/
def Told : AtomTable := ⟨2, [(.constituent 0, 0)]⟩
def Text : AtomTable := ⟨2, [(.constituent 0, 0), (.constituent 1, 0)]⟩

/-- **Every question that reads only the old whole has one verdict under both suppliers.** -/
theorem old_vocabulary_agree (I : InputA) (q : Question)
    (h : ∀ k ∈ relevantKeys I q, k.whole = 0) :
    semanticAnswerA Told.toAtoms I q = semanticAnswerA Text.toAtoms I q := by
  apply semanticAnswerA_congr
  intro k hk b _
  have hw := h k hk
  simp only [AtomTable.toAtoms, Atoms.holds_ofHolds, Told, Text, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · intro h1; exact Or.inl h1
  · rintro (h1 | h1)
    · exact h1
    · simp only [Prod.mk.injEq] at h1; obtain ⟨rfl, -⟩ := h1; simp [Key.whole] at hw

/-- One description that denotes bearer 0. -/
def Ione : InputA := ⟨1, [[some 0]], [], [], [], []⟩

/-- "Is the bearer of `d0` in whole 1?" — a question of the extended vocabulary. -/
def qExt : Question := ⟨.tt, .constituent 1 (.d 0)⟩

theorem ref_Ione {A : Atoms} {W : World} (hW : AdmissibleA A Ione W) : W.ref 0 = some 0 := by
  have := hW.dom 0
  simpa [Ione, InputA.candOf] using this

/-- Under any supplier, the extended question about `Ione` is determined by one atom. -/
theorem qExt_semantic (A : Atoms) :
    semanticAnswerA A Ione qExt = .determined (if A.constituent 1 0 then .yes else .no) := by
  have hb : ∀ W, AdmissibleA A Ione W →
      (fsemA A Ione.nDesc W Ione.laws [] qExt.body ↔ A.constituent 1 0) := by
    intro W hW
    simp only [qExt, fsemA, Tm.eval, ref_Ione hW, Option.some.injEq, exists_eq_left']
  have hadm : AdmissibleA A Ione (world [some 0]) := world_admissible rfl rfl _ rfl (by decide)
  by_cases hA : A.constituent 1 0
  · rw [if_pos hA, verdict_of ⟨true, false, false⟩]; · rfl
    intro a
    cases a
    · simp only [Poss.has, true_iff]
      exact ⟨_, hadm, by rw [answer_tt rfl, if_pos ((hb _ hadm).2 hA)]⟩
    · simp only [Poss.has, Bool.false_eq_true, false_iff]
      rintro ⟨W, hW, h⟩
      rw [answer_tt rfl, if_pos ((hb W hW).2 hA)] at h; cases h
    · simp only [Poss.has, Bool.false_eq_true, false_iff]
      rintro ⟨W, -, h⟩
      rw [answer_tt rfl] at h; split at h <;> cases h
  · rw [if_neg hA, verdict_of ⟨false, true, false⟩]; · rfl
    intro a
    cases a
    · simp only [Poss.has, Bool.false_eq_true, false_iff]
      rintro ⟨W, hW, h⟩
      rw [answer_tt rfl, if_neg (fun h' => hA ((hb W hW).1 h'))] at h; cases h
    · simp only [Poss.has, true_iff]
      exact ⟨_, hadm, by rw [answer_tt rfl, if_neg (fun h' => hA ((hb _ hadm).1 h'))]⟩
    · simp only [Poss.has, Bool.false_eq_true, false_iff]
      rintro ⟨W, -, h⟩
      rw [answer_tt rfl] at h; split at h <;> cases h

/-- **The two suppliers differ on the extended question**: `yes` under `Text`, `no` under `Told`. -/
theorem extended_differs :
    semanticAnswerA Text.toAtoms Ione qExt = .determined .yes ∧
      semanticAnswerA Told.toAtoms Ione qExt = .determined .no := by
  have hT : Text.toAtoms.constituent 1 0 := (table_constituent _ _ _).2 (by decide)
  have hO : ¬ Told.toAtoms.constituent 1 0 := fun h => by
    have := (table_constituent _ _ _).1 h; revert this; decide
  rw [qExt_semantic, qExt_semantic, if_pos hT, if_neg hO]
  exact ⟨rfl, rfl⟩

theorem extended_run :
    runTable Ione Text (.polar qExt) none = .verdict (.determined .yes) ∧
      runTable Ione Told (.polar qExt) none = .verdict (.determined .no) := by
  rw [runTable_eq_semanticAnswerA _ _ _ (admitted _ rfl) (by decide) (by decide),
    runTable_eq_semanticAnswerA _ _ _ (admitted _ rfl) (by decide) (by decide)]
  exact ⟨congrArg _ extended_differs.1, congrArg _ extended_differs.2⟩

/-! ## A family that varies in the structural relations -/

/-- The listed family of the two suppliers. -/
def Fpair : SupplierFamily := .listed 2 [Told, Text]

/-- **Over the family the extended question is open.** -/
theorem varying_semantic :
    semanticAnswerOver Fpair.denote Ione qExt = .underdetermined ⟨true, true, false⟩ := by
  rw [verdictOver_of ⟨true, true, false⟩]; · rfl
  intro a
  rw [possibleAnsOver_iff]
  have hT : Text.toAtoms ∈ Fpair.denote := ⟨Text, by simp [Fpair], rfl⟩
  have hO : Told.toAtoms ∈ Fpair.denote := ⟨Told, by simp [Fpair], rfl⟩
  have pos : ∀ A, PossibleAnsA A Ione qExt (if A.constituent 1 0 then .yes else .no) := by
    intro A
    have : (Verdict.ofPoss (possSemA A Ione qExt)) = _ := qExt_semantic A
    have h := (Verdict.ofPoss_determined_iff _ _).1 this (if A.constituent 1 0 then .yes else .no)
    exact (possSemA_has _ _ _ _).1 (h.2 rfl)
  have only : ∀ A a, PossibleAnsA A Ione qExt a → a ≠ .inapplicable := by
    intro A a h
    have : (Verdict.ofPoss (possSemA A Ione qExt)) = _ := qExt_semantic A
    have h' := ((Verdict.ofPoss_determined_iff _ _).1 this a).1 ((possSemA_has _ _ _ _).2 h)
    subst h'; split <;> simp
  cases a
  · simp only [Poss.has, true_iff]
    refine ⟨_, hT, ?_⟩
    have := pos Text.toAtoms
    rwa [if_pos ((table_constituent _ _ _).2 (by decide))] at this
  · simp only [Poss.has, true_iff]
    refine ⟨_, hO, ?_⟩
    have := pos Told.toAtoms
    rwa [if_neg (fun h => by have := (table_constituent _ _ _).1 h; revert this; decide)] at this
  · simp only [Poss.has, Bool.false_eq_true, false_iff]
    rintro ⟨A, -, h⟩
    exact only A _ h rfl

/-- **No fixed supplier gives the family's verdict**, whatever the supplier: the union reading
(`Text`, the union of the two tables), the intersection reading (`Told`) and every other one. -/
theorem varying_family :
    semanticAnswerOver Fpair.denote Ione qExt = .underdetermined ⟨true, true, false⟩ ∧
      semanticAnswerA Text.toAtoms Ione qExt = .determined .yes ∧
      semanticAnswerA Told.toAtoms Ione qExt = .determined .no ∧
      ∀ A : Atoms, semanticAnswerA A Ione qExt ≠ semanticAnswerOver Fpair.denote Ione qExt := by
  refine ⟨varying_semantic, extended_differs.1, extended_differs.2, fun A => ?_⟩
  rw [qExt_semantic, varying_semantic]
  intro h; cases h

/-- **The evaluator over the listed family** returns the family's verdict. -/
theorem varying_run :
    runFamily Ione Fpair (.polar qExt) none 0 = some (.verdict (.underdetermined ⟨true, true, false⟩)) := by
  rw [runFamily_eq_semanticAnswerOver _ _ _ _ (admittedF _ rfl) (by decide) (by decide)
    (by intro V h; cases h), varying_semantic]

/-! ## An interval, and the reading by its extremes -/

/-- Nothing known; bearer 0 may be in whole 1, in whole 2, and may be a member of whole 2. -/
def Vmix : AtomInterval :=
  ⟨3, [], [(.constituent 1, 0), (.constituent 2, 0), (.member 2, 0)]⟩

/-- "Is the bearer of `d0` in whole 1 and not in whole 2?" — mixed polarity. -/
def qMix : Question := ⟨.tt, .and (.constituent 1 (.d 0)) (.not (.constituent 2 (.d 0)))⟩

theorem fsem_qMix (A : Atoms) {W : World} (hW : AdmissibleA A Ione W) :
    fsemA A Ione.nDesc W Ione.laws [] qMix.body ↔ A.constituent 1 0 ∧ ¬ A.constituent 2 0 := by
  simp only [qMix, fsemA, Tm.eval, ref_Ione hW, Option.some.injEq, exists_eq_left']

theorem qMix_possible (A : Atoms) (a : Ans) :
    PossibleAnsA A Ione qMix a ↔ a = if A.constituent 1 0 ∧ ¬ A.constituent 2 0 then .yes else .no := by
  have hadm : AdmissibleA A Ione (world [some 0]) := world_admissible rfl rfl _ rfl (by decide)
  constructor
  · rintro ⟨W, hW, rfl⟩
    rw [answer_tt rfl]
    by_cases h : A.constituent 1 0 ∧ ¬ A.constituent 2 0
    · rw [if_pos ((fsem_qMix A hW).2 h), if_pos h]
    · rw [if_neg (fun h' => h ((fsem_qMix A hW).1 h')), if_neg h]
  · rintro rfl
    refine ⟨_, hadm, ?_⟩
    rw [answer_tt rfl]
    by_cases h : A.constituent 1 0 ∧ ¬ A.constituent 2 0
    · rw [if_pos ((fsem_qMix A hadm).2 h), if_pos h]
    · rw [if_neg (fun h' => h ((fsem_qMix A hadm).1 h')), if_neg h]

/-- The lower and the upper extreme of the interval. -/
def Tlo : AtomTable := ⟨3, []⟩
def Thi : AtomTable := ⟨3, [(.constituent 1, 0), (.constituent 2, 0), (.member 2, 0)]⟩
def Tmid : AtomTable := ⟨3, [(.constituent 1, 0)]⟩

/-- **The interval leaves the question open, while both extremes answer `no`.**  Reading an interval
of suppliers by its extremes is wrong for a question of mixed polarity. -/
theorem interval_mixed :
    semanticAnswerOver (SupplierFamily.interval Vmix).denote Ione qMix =
        .underdetermined ⟨true, true, false⟩ ∧
      semanticAnswerOver {Tlo.toAtoms, Thi.toAtoms} Ione qMix = .determined .no := by
  constructor
  · rw [verdictOver_of ⟨true, true, false⟩]; · rfl
    intro a
    rw [possibleAnsOver_iff]
    have hmid : Tmid.toAtoms ∈ (SupplierFamily.interval Vmix).denote := by
      refine ⟨fun e he => (by cases he), fun k b h => ?_⟩
      simp only [Tmid, AtomTable.toAtoms, Atoms.holds_ofHolds, List.mem_singleton] at h
      rw [h]; simp [Vmix]
    have hlo : Tlo.toAtoms ∈ (SupplierFamily.interval Vmix).denote := by
      refine ⟨fun e he => (by cases he), fun k b h => ?_⟩
      simp [Tlo, AtomTable.toAtoms] at h
    cases a
    · simp only [Poss.has, true_iff]
      exact ⟨_, hmid, (qMix_possible _ _).2 (by rw [if_pos (by simp [table_constituent, Tmid])])⟩
    · simp only [Poss.has, true_iff]
      exact ⟨_, hlo, (qMix_possible _ _).2 (by rw [if_neg (by simp [table_constituent, Tlo])])⟩
    · simp only [Poss.has, Bool.false_eq_true, false_iff]
      rintro ⟨A, -, h⟩
      have := (qMix_possible A _).1 h
      split at this <;> cases this
  · rw [verdictOver_of ⟨false, true, false⟩]; · rfl
    intro a
    rw [possibleAnsOver_iff]
    have no : ∀ A ∈ ({Tlo.toAtoms, Thi.toAtoms} : Set Atoms), ¬ (A.constituent 1 0 ∧ ¬ A.constituent 2 0) := by
      intro A hA h
      rcases hA with rfl | rfl
      · simp [table_constituent, Tlo] at h
      · simp [table_constituent, Thi] at h
    cases a
    · simp only [Poss.has, Bool.false_eq_true, false_iff]
      rintro ⟨A, hA, h⟩
      have := (qMix_possible A _).1 h
      rw [if_neg (no A hA)] at this; cases this
    · simp only [Poss.has, true_iff]
      exact ⟨_, Or.inl rfl, (qMix_possible _ _).2 (by rw [if_neg (no _ (Or.inl rfl))])⟩
    · simp only [Poss.has, Bool.false_eq_true, false_iff]
      rintro ⟨A, -, h⟩
      have := (qMix_possible A _).1 h
      split at this <;> cases this

/-- Only two of the three open entries are relevant: `member 2` is read by nothing. -/
theorem Vmix_relevant : (Vmix.relevantOpen Ione qMix).length = 2 := by decide

/-- **The evaluator over the interval**: four member tables within an allowance of two relevant open
entries; a stop at an allowance of one. -/
theorem interval_run :
    runFamily Ione (.interval Vmix) (.polar qMix) none 2 =
        some (.verdict (.underdetermined ⟨true, true, false⟩)) ∧
      runFamily Ione (.interval Vmix) (.polar qMix) none 1 = none := by
  constructor
  · rw [runFamily_eq_semanticAnswerOver _ _ _ _ (admittedF _ rfl) (by decide) (by decide)
      (by intro V h; cases h; rw [Vmix_relevant]), interval_mixed.1]
  · have h1 : (SupplierFamily.interval Vmix).problems.isEmpty = true := by decide
    have h2 : checkWF Ione (SupplierFamily.interval Vmix).wholes = true := by decide
    have h3 : checkQ Ione (SupplierFamily.interval Vmix).wholes qMix = true := by decide
    simp only [runFamily, runAdmitted, h1, h2, h3, Vmix_relevant, ite_true]
    rfl

/-! ## A qualification over a nonparticipating bearer and an unassigned description -/

/-- `d0` denotes bearer 0, which is in room 0; `d1` denotes bearer 2, which exists and participates
in no structural relation; `d2` denotes nothing. -/
def Iqual : InputA := ⟨3, [[some 0], [some 2], [none]], [], [], [], []⟩
def Tqual : AtomTable := ⟨1, [(.constituent 0, 0)]⟩

/-- "Does every description in room 0 denote bearer 0?" -/
def qInRoom : Question := ⟨.tt, .allQ (.constituent 0 (.v 0)) (.refIs (.v 0) 0)⟩
/-- "Is every description that denotes something in room 0?" -/
def qDenoting : Question := ⟨.tt, .allQ (.denotes (.v 0)) (.constituent 0 (.v 0))⟩
/-- "Does every description outside room 0 denote nothing or bearer 2?" -/
def qOutside : Question :=
  ⟨.tt, .allQ (.not (.constituent 0 (.v 0))) (.or (.not (.denotes (.v 0))) (.refIs (.v 0) 2))⟩

theorem ref_Iqual {A : Atoms} {W : World} (hW : AdmissibleA A Iqual W) :
    W.ref 0 = some 0 ∧ W.ref 1 = some 2 ∧ W.ref 2 = none := by
  have h0 := hW.dom 0; have h1 := hW.dom 1; have h2 := hW.dom 2
  simp only [Iqual, InputA.candOf] at h0 h1 h2
  simp_all

theorem fsem_in0 {W : World} (x : Nat) :
    fsemA Tqual.toAtoms Iqual.nDesc W Iqual.laws [x] (.constituent 0 (.v 0)) ↔ W.ref x = some 0 := by
  have mem : ∀ b, Tqual.toAtoms.constituent 0 b ↔ b = 0 := by
    intro b; simp [table_constituent, Tqual]
  rw [fsemA]
  simp only [Tm.eval, List.getD_cons_zero, mem, exists_eq_right]

theorem fsem_den {W : World} (x : Nat) :
    fsemA Tqual.toAtoms Iqual.nDesc W Iqual.laws [x] (.denotes (.v 0)) ↔ W.ref x ≠ none := by
  rw [fsemA]; rfl

theorem fsem_ref {W : World} (x b : Nat) :
    fsemA Tqual.toAtoms Iqual.nDesc W Iqual.laws [x] (.refIs (.v 0) b) ↔ W.ref x = some b := by
  rw [fsemA]; rfl

/-- In every admissible interpretation the three questions have fixed answers. -/
theorem qual_body {W : World} (hW : AdmissibleA Tqual.toAtoms Iqual W) :
    fsemA Tqual.toAtoms Iqual.nDesc W Iqual.laws [] qInRoom.body ∧
      ¬ fsemA Tqual.toAtoms Iqual.nDesc W Iqual.laws [] qDenoting.body ∧
      fsemA Tqual.toAtoms Iqual.nDesc W Iqual.laws [] qOutside.body := by
  obtain ⟨r0, r1, r2⟩ := ref_Iqual hW
  have n3 : Iqual.nDesc = 3 := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [qInRoom]; rw [fsemA]
    intro x hx
    rw [fsem_in0, fsem_ref]
    rcases x with _ | _ | _ | x
    · intro _; exact r0
    · rw [r1]; intro h; cases h
    · rw [r2]; intro h; cases h
    · omega
  · simp only [qDenoting]; rw [fsemA]
    intro h
    have := h 1 (by rw [n3]; omega)
    rw [fsem_den, fsem_in0, r1] at this
    exact absurd (this (by simp)) (by simp)
  · simp only [qOutside]; rw [fsemA]
    intro x hx
    rw [fsemA, fsem_in0, fsemA, fsemA, fsem_den, fsem_ref]
    rcases x with _ | _ | _ | x
    · intro h; exact absurd r0 h
    · intro _; exact Or.inr r1
    · intro _; left; rw [r2]; simp
    · omega

theorem qual_semantic :
    semanticAnswerA Tqual.toAtoms Iqual qInRoom = .determined .yes ∧
      semanticAnswerA Tqual.toAtoms Iqual qDenoting = .determined .no ∧
      semanticAnswerA Tqual.toAtoms Iqual qOutside = .determined .yes := by
  have hadm : AdmissibleA Tqual.toAtoms Iqual (world [some 0, some 2, none]) :=
    world_admissible rfl rfl _ rfl (by decide)
  have det : ∀ (q : Question) (hq : q.presup = .tt) (a : Ans),
      (∀ W, AdmissibleA Tqual.toAtoms Iqual W →
        answerOfA Tqual.toAtoms Iqual q W = a) →
      semanticAnswerA Tqual.toAtoms Iqual q = .determined a := by
    intro q hq a h
    unfold semanticAnswerA
    rw [Verdict.ofPoss_determined_iff]
    intro b
    rw [possSemA_has]
    constructor
    · rintro ⟨W, hW, rfl⟩; exact h W hW
    · rintro rfl; exact ⟨_, hadm, h _ hadm⟩
  refine ⟨det _ rfl .yes fun W hW => ?_, det _ rfl .no fun W hW => ?_, det _ rfl .yes fun W hW => ?_⟩
  · rw [answer_tt rfl, if_pos (qual_body hW).1]
  · rw [answer_tt rfl, if_neg (qual_body hW).2.1]
  · rw [answer_tt rfl, if_pos (qual_body hW).2.2]

/-- **The evaluator decides the three qualified questions** exactly. -/
theorem qualification_run :
    runTable Iqual Tqual (.polar qInRoom) none = .verdict (.determined .yes) ∧
      runTable Iqual Tqual (.polar qDenoting) none = .verdict (.determined .no) ∧
      runTable Iqual Tqual (.polar qOutside) none = .verdict (.determined .yes) := by
  rw [runTable_eq_semanticAnswerA _ _ _ (admitted _ rfl) (by decide) (by decide),
    runTable_eq_semanticAnswerA _ _ _ (admitted _ rfl) (by decide) (by decide),
    runTable_eq_semanticAnswerA _ _ _ (admitted _ rfl) (by decide) (by decide),
    qual_semantic.1, qual_semantic.2.1, qual_semantic.2.2]
  exact ⟨rfl, rfl, rfl⟩

/-! ## Refusals and the answers they are kept apart from -/

/-- A table with an entry about an undeclared whole. -/
def Tbad : AtomTable := ⟨1, [(.constituent 0, 0), (.constituent 3, 0)]⟩

/-- An interval in which an entry is known to hold but is not possible. -/
def Vcontra : AtomInterval := ⟨1, [(.constituent 0, 0)], []⟩

/-- A listed family whose members declare different wholes. -/
def Fmismatch : SupplierFamily := .listed 2 [Told, ⟨1, [(.constituent 0, 0)]⟩]

/-- A question that calls law 0, which `Ione` does not supply. -/
def qLaw : Question := ⟨.tt, .law 0 [.d 0]⟩

/-- A question about whole 5, which no table here declares. -/
def qFar : Question := ⟨.tt, .constituent 5 (.d 0)⟩

/-- `Ione` with the constraint `ff`: no interpretation is admissible. -/
def Inone : InputA := ⟨1, [[some 0]], [], [], [.ff], []⟩

/-- **An empty listed family and an inconsistent constraint are answered**: *no admissible situation*
(a contradictory *interval*, by contrast, supplies no meaning and is refused at validation; see
`Cascade.Examples.SuppliedRoute.refusals`). -/
theorem empty_answered :
    ¬ Vcontra.family.Nonempty ∧
    runFamily Ione (.listed 2 []) (.polar qExt) none 0 = some (.verdict .noAdmissible) ∧
    runFamily Inone (.fixed Told) (.polar qExt) none 0 = some (.verdict .noAdmissible) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [AtomInterval.family_nonempty_iff]; unfold AtomInterval.Consistent; decide
  · rw [runFamily_eq_semanticAnswerOver _ _ _ _ (admittedF _ rfl) (by decide) (by decide)
      (by intro V h; cases h)]
    have : (SupplierFamily.listed 2 []).denote = ∅ := by
      ext A; simp [SupplierFamily.denote]
    rw [this, semanticAnswerOver_empty]
  · rw [runFamily_eq_semanticAnswerOver _ _ _ _ (admittedF _ rfl) (by decide) (by decide)
      (by intro V h; cases h), (semanticAnswerOver_noAdmissible_iff _ _ _).2]
    rintro A - W hW
    have := hW.cons .ff (by simp [Inone])
    rw [fsemA] at this; exact this

/-! ## Checks by evaluation -/

#guard runTable Iroom Troom (.polar qRoom) none == .verdict (.underdetermined ⟨true, true, false⟩)
#guard runFamily Ione Fpair (.polar qExt) none 0 == some (.verdict (.underdetermined ⟨true, true, false⟩))
#guard runFamily Ione (.interval Vmix) (.polar qMix) none 2 ==
  some (.verdict (.underdetermined ⟨true, true, false⟩))
#guard runFamily Ione (.interval Vmix) (.polar qMix) none 1 == none
#guard (Vmix.members Ione qMix).length == 4

end Cascade.Examples.Supplied

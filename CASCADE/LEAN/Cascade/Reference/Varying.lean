import Cascade.Reference.Supplier
import Cascade.Language.Reference
import Cascade.Language.Table
import Mathlib.Data.List.Dedup

/-!
# Cascade.Reference.Varying — reference questions over families of suppliers

In `Cascade.Reference` one supplier of the structural relations is fixed for the whole family of
admissible interpretations.  Here the structural relations may differ between members.

* **Semantics.**  Over a set `𝒜` of suppliers, the admissible situations are the pairs `(A, W)` with
  `A ∈ 𝒜` and `W` admissible under `A`; the possible answers (`PossibleAnsOver`) and the semantic
  verdict (`semanticAnswerOver`) are read over these pairs.  The possible answers are the union over
  the members (`possibleAnsOver_iff`); one supplier gives back the fixed semantics
  (`semanticAnswerOver_singleton`); an empty set of suppliers gives no admissible situation
  (`semanticAnswerOver_empty`).
* **The general language.**  Lifted pointwise, the translation of `Cascade.Language.Referential`
  makes the verdict over a family of suppliers the general language's verdict over the union of
  the reference interpretations of its members (`semanticAnswerOver_eq`): a family of
  interpretations of `refSig` in which the extents of the structural symbols vary.
* **Declared families** (`SupplierFamily`): one atom table, a **listed** family of atom tables, or an
  **interval** (`AtomInterval`) of known and possible (key, bearer) entries, every supplier between
  being admitted.  **Admission** (`SupplierFamily.problems`) reports every entry outside the declared
  wholes, every listed member that declares other wholes, and every entry known to hold but not
  possible; it is empty exactly when the family is admitted (`SupplierFamily.problems_eq_nil_iff`).
  An interval is empty exactly when some known entry is not possible
  (`AtomInterval.family_nonempty_iff`): admission refuses exactly the intervals that are
  contradictory, so *no admissible situation* is never the reading of a refused supply.
* **Relevance.**  For one question, an interval is replaced by the finite list of tables that add to
  the known entries a subset of the **relevant** open entries — those whose key the question,
  constraints or laws read and whose bearer is a candidate of a declared description
  (`AtomInterval.relevantOpen`, `AtomInterval.members`); the possible answers are unchanged
  (`SupplierFamily.members_spec`).  There are `2 ^ n` of them for `n` relevant open entries
  (`AtomInterval.length_members`).
-/

namespace Cascade

/-- The possible answers a verdict records (verdicts are lossless). -/
def Verdict.toPoss : Verdict → Poss
  | .noAdmissible => ⟨false, false, false⟩
  | .determined .yes => ⟨true, false, false⟩
  | .determined .no => ⟨false, true, false⟩
  | .determined .inapplicable => ⟨false, false, true⟩
  | .underdetermined p => p

theorem Verdict.toPoss_ofPoss (p : Poss) : (Verdict.ofPoss p).toPoss = p := by
  rcases p with ⟨_ | _, _ | _, _ | _⟩ <;> rfl

theorem Poss.has_join (p q : Poss) (a : Ans) : (Poss.join p q).has a = (p.has a || q.has a) := by
  cases a <;> rfl

namespace Reference

/-! ## The semantics over a family of suppliers -/

/-- `a` is a possible answer over the pairs (supplier in `𝒜`, admissible interpretation). -/
def PossibleAnsOver (𝒜 : Set Atoms) (I : InputA) (q : Question) (a : Ans) : Prop :=
  ∃ A ∈ 𝒜, ∃ W, AdmissibleA A I W ∧ answerOfA A I q W = a

open Classical in
noncomputable def possSemOver (𝒜 : Set Atoms) (I : InputA) (q : Question) : Poss :=
  ⟨decide (PossibleAnsOver 𝒜 I q .yes), decide (PossibleAnsOver 𝒜 I q .no),
   decide (PossibleAnsOver 𝒜 I q .inapplicable)⟩

/-- **The semantic verdict over a family of suppliers.** -/
noncomputable def semanticAnswerOver (𝒜 : Set Atoms) (I : InputA) (q : Question) : Verdict :=
  Verdict.ofPoss (possSemOver 𝒜 I q)

theorem possSemOver_has (𝒜 : Set Atoms) (I : InputA) (q : Question) (a : Ans) :
    (possSemOver 𝒜 I q).has a = true ↔ PossibleAnsOver 𝒜 I q a := by
  cases a <;> simp [possSemOver, Poss.has]

/-- The possible answers over a family of suppliers are the union of the members'. -/
theorem possibleAnsOver_iff (𝒜 : Set Atoms) (I : InputA) (q : Question) (a : Ans) :
    PossibleAnsOver 𝒜 I q a ↔ ∃ A ∈ 𝒜, PossibleAnsA A I q a := Iff.rfl

/-- A verdict is fixed by its possible answers. -/
theorem ofPoss_eq_of_has {p p' : Poss} (h : ∀ a, p.has a = true ↔ p'.has a = true) :
    Verdict.ofPoss p = Verdict.ofPoss p' := by
  have h1 := h .yes; have h2 := h .no; have h3 := h .inapplicable
  rcases p with ⟨y, n, i⟩; rcases p' with ⟨y', n', i'⟩
  simp only [Poss.has] at h1 h2 h3
  cases y <;> cases y' <;> cases n <;> cases n' <;> cases i <;> cases i' <;> simp_all

/-- Two families with the same possible answers have the same verdict. -/
theorem semanticAnswerOver_congr {𝒜 𝒜' : Set Atoms} {I : InputA} {q : Question}
    (h : ∀ a, PossibleAnsOver 𝒜 I q a ↔ PossibleAnsOver 𝒜' I q a) :
    semanticAnswerOver 𝒜 I q = semanticAnswerOver 𝒜' I q :=
  ofPoss_eq_of_has fun a => by rw [possSemOver_has, possSemOver_has]; exact h a

/-- **One supplier gives back the fixed semantics.** -/
theorem semanticAnswerOver_singleton (A : Atoms) (I : InputA) (q : Question) :
    semanticAnswerOver {A} I q = semanticAnswerA A I q := by
  unfold semanticAnswerA
  apply ofPoss_eq_of_has
  intro a
  rw [possSemOver_has, possSemA_has]
  simp [PossibleAnsOver, PossibleAnsA]

/-- **No supplier, no admissible situation.** -/
theorem semanticAnswerOver_empty (I : InputA) (q : Question) :
    semanticAnswerOver ∅ I q = .noAdmissible := by
  unfold semanticAnswerOver possSemOver
  simp [PossibleAnsOver, Verdict.ofPoss]

/-- *No admissible situation* over a family of suppliers: no member admits an interpretation. -/
theorem semanticAnswerOver_noAdmissible_iff (𝒜 : Set Atoms) (I : InputA) (q : Question) :
    semanticAnswerOver 𝒜 I q = .noAdmissible ↔ ∀ A ∈ 𝒜, ∀ W, ¬ AdmissibleA A I W := by
  unfold semanticAnswerOver
  rw [Verdict.ofPoss_noAdmissible_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩ A hA W hW
    have hp : PossibleAnsOver 𝒜 I q (answerOfA A I q W) := ⟨A, hA, W, hW, rfl⟩
    cases e : answerOfA A I q W <;> rw [e] at hp
    · simp [possSemOver, hp] at h1
    · simp [possSemOver, hp] at h2
    · simp [possSemOver, hp] at h3
  · intro hno
    have hn : ∀ a, ¬ PossibleAnsOver 𝒜 I q a := fun a ⟨A, hA, W, hW, _⟩ => hno A hA W hW
    simp [possSemOver, hn]

/-! ## The general language: the union of the reference interpretations -/

open Language Language.Referential in
/-- The reference interpretations of the admissible pairs: for each supplier of the family, the
reference interpretations of its admissible worlds. -/
def refFamilyOver (𝒜 : Set Atoms) (I : InputA) : Set (Interp refSig RefElem) :=
  {J | ∃ A ∈ 𝒜, J ∈ refFamily A I}

open Language Language.Referential in
/-- **The verdict over a family of suppliers is the general language's verdict of the
translation over the union of the reference interpretations.** -/
theorem semanticAnswerOver_eq (𝒜 : Set Atoms) (I : InputA) (q : Question) :
    semanticAnswerOver 𝒜 I q = (translateQ I.laws q).verdict (refFamilyOver 𝒜 I) := by
  symm
  apply Language.Question.verdict_eq_ofPoss
  intro a
  simp only [Language.Question.field, Cascade.Answer.Field.mem_iff, refFamilyOver, refFamily]
  rw [possSemOver_has]
  constructor
  · rintro ⟨A, hA, W, hW, rfl⟩
    exact ⟨_, ⟨A, hA, W, hW, rfl⟩, (answerOfA_eq A I q W).symm⟩
  · rintro ⟨_, ⟨A, hA, W, hW, rfl⟩, h⟩
    exact ⟨A, hA, W, hW, by rw [answerOfA_eq]; exact h⟩

/-! ## Declared families of suppliers -/

/-- **An interval of suppliers**: declared wholes, (key, bearer) entries known to hold, and entries
that may hold.  Every supplier that holds at the known entries and only at possible ones is
admitted. -/
structure AtomInterval where
  wholes : Nat
  known : List (Key × Nat)
  possible : List (Key × Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The suppliers of an interval. -/
def AtomInterval.family (V : AtomInterval) : Set Atoms :=
  {A | (∀ e ∈ V.known, A.holds e.1 e.2) ∧ ∀ k b, A.holds k b → (k, b) ∈ V.possible}

/-- No entry is known to hold and excluded. -/
def AtomInterval.Consistent (V : AtomInterval) : Prop := ∀ e ∈ V.known, e ∈ V.possible

/-- Every entry names a declared whole. -/
def AtomInterval.InVocabulary (V : AtomInterval) : Prop :=
  ∀ e ∈ V.known ++ V.possible, e.1.whole < V.wholes

/-- **An interval admits some supplier exactly when no known entry is excluded.** -/
theorem AtomInterval.family_nonempty_iff (V : AtomInterval) : V.family.Nonempty ↔ V.Consistent := by
  constructor
  · rintro ⟨A, hk, hp⟩ e he
    exact hp e.1 e.2 (hk e he)
  · intro hc
    refine ⟨(⟨V.wholes, V.known⟩ : AtomTable).toAtoms, fun e he => ?_, fun k b h => ?_⟩
    · simp only [AtomTable.toAtoms, Atoms.holds_ofHolds]; exact he
    · simp only [AtomTable.toAtoms, Atoms.holds_ofHolds] at h; exact hc _ h

/-- **A declared family of suppliers.** -/
inductive SupplierFamily where
  /-- one supplier, an atom table -/
  | fixed (T : AtomTable)
  /-- a listed family of atom tables over common declared wholes -/
  | listed (wholes : Nat) (members : List AtomTable)
  /-- every supplier of an interval -/
  | interval (V : AtomInterval)
  deriving Repr, Inhabited

/-- The declared wholes. -/
def SupplierFamily.wholes : SupplierFamily → Nat
  | .fixed T => T.wholes
  | .listed w _ => w
  | .interval V => V.wholes

/-- **The suppliers a declared family denotes.** -/
def SupplierFamily.denote : SupplierFamily → Set Atoms
  | .fixed T => {T.toAtoms}
  | .listed _ Ts => {A | ∃ T ∈ Ts, A = T.toAtoms}
  | .interval V => V.family

/-- What admission checks. -/
def SupplierFamily.Admitted : SupplierFamily → Prop
  | .fixed T => T.InVocabulary
  | .listed w Ts => ∀ T ∈ Ts, T.wholes = w ∧ T.InVocabulary
  | .interval V => V.InVocabulary ∧ V.Consistent

/-- A problem found at admission.  None of them is repaired. -/
inductive SupplierProblem where
  /-- an entry (of the member at the given position) names a whole outside the declared wholes -/
  | undeclaredWhole (member : Nat) (entry : Key × Nat)
  /-- the member at the given position declares other wholes than the family -/
  | wholesMismatch (member : Nat) (declared : Nat)
  /-- an interval entry is known to hold but is not possible -/
  | knownNotPossible (entry : Key × Nat)
  deriving DecidableEq, Repr

/-- The problems of the members of a listed family, from position `i`. -/
def listedProblems (w : Nat) : Nat → List AtomTable → List SupplierProblem
  | _, [] => []
  | i, T :: Ts => (if T.wholes = w then [] else [.wholesMismatch i T.wholes]) ++
      T.problems.map (.undeclaredWhole i) ++ listedProblems w (i + 1) Ts

/-- The problems of an interval. -/
def AtomInterval.problems (V : AtomInterval) : List SupplierProblem :=
  ((V.known ++ V.possible).filter (fun e => !decide (e.1.whole < V.wholes))).map
      (.undeclaredWhole 0) ++
    (V.known.filter (fun e => !V.possible.contains e)).map .knownNotPossible

/-- **Admission of a declared family**: every problem, reported. -/
def SupplierFamily.problems : SupplierFamily → List SupplierProblem
  | .fixed T => T.problems.map (.undeclaredWhole 0)
  | .listed w Ts => listedProblems w 0 Ts
  | .interval V => V.problems

theorem listedProblems_eq_nil_iff (w : Nat) :
    ∀ (i : Nat) (Ts : List AtomTable),
      listedProblems w i Ts = [] ↔ ∀ T ∈ Ts, T.wholes = w ∧ T.InVocabulary
  | i, [] => by simp [listedProblems]
  | i, T :: Ts => by
    rw [listedProblems, List.append_eq_nil_iff, List.append_eq_nil_iff,
      listedProblems_eq_nil_iff w (i + 1) Ts, List.map_eq_nil_iff, T.problems_eq_nil_iff]
    simp only [List.forall_mem_cons]
    by_cases h : T.wholes = w
    · simp [h]
    · simp [h]

/-- **Admission is exact.** -/
theorem SupplierFamily.problems_eq_nil_iff (F : SupplierFamily) : F.problems = [] ↔ F.Admitted := by
  cases F with
  | fixed T => simp [problems, Admitted, T.problems_eq_nil_iff]
  | listed w Ts => exact listedProblems_eq_nil_iff w 0 Ts
  | interval V =>
    simp only [problems, AtomInterval.problems, Admitted, List.append_eq_nil_iff,
      List.map_eq_nil_iff, List.filter_eq_nil_iff, AtomInterval.InVocabulary,
      AtomInterval.Consistent]
    simp

/-- An admitted family is empty exactly when it is listed with no member. -/
theorem SupplierFamily.denote_nonempty_iff {F : SupplierFamily} (hF : F.Admitted) :
    F.denote.Nonempty ↔ ∀ w, F ≠ .listed w [] := by
  cases F with
  | fixed T => simp [denote]
  | listed w Ts =>
    simp only [denote, ne_eq, SupplierFamily.listed.injEq, not_and]
    constructor
    · rintro ⟨A, T, hT, rfl⟩ w' _ hTs; subst hTs; cases hT
    · intro h
      cases Ts with
      | nil => exact absurd rfl (h w rfl)
      | cons T Ts => exact ⟨T.toAtoms, T, List.mem_cons_self .., rfl⟩
  | interval V =>
    simp only [denote, ne_eq, reduceCtorEq, not_false_eq_true, implies_true, iff_true]
    exact (V.family_nonempty_iff).2 hF.2

/-! ## Relevant open entries and the members of a family for one question -/

/-- Entries that may hold but are not known to. -/
def AtomInterval.openEntries (V : AtomInterval) : List (Key × Nat) :=
  V.possible.filter (fun e => !V.known.contains e)

/-- **The relevant open entries** for a question: open entries whose key the question, the
constraints or the laws read, at a candidate bearer of a declared description. -/
def AtomInterval.relevantOpen (V : AtomInterval) (I : InputA) (q : Question) : List (Key × Nat) :=
  (V.openEntries.filter (fun e => (relevantKeys I q).contains e.1 && I.candBearers.contains e.2)).dedup

/-- The tables that add to the known entries one subset of the relevant open entries. -/
def AtomInterval.members (V : AtomInterval) (I : InputA) (q : Question) : List AtomTable :=
  (Language.subsets (V.relevantOpen I q)).map (fun S => ⟨V.wholes, V.known ++ S⟩)

theorem AtomInterval.members_wholes (V : AtomInterval) (I : InputA) (q : Question) :
    ∀ T ∈ V.members I q, T.wholes = V.wholes := by
  intro T hT
  simp only [members, List.mem_map] at hT
  obtain ⟨S, -, rfl⟩ := hT; rfl

theorem AtomInterval.length_members (V : AtomInterval) (I : InputA) (q : Question) :
    (V.members I q).length = 2 ^ (V.relevantOpen I q).length := by
  simp [members, Language.length_subsets]

/-- The member tables of a family for one question, or `none` when an interval has more relevant
open entries than the allowance. -/
def SupplierFamily.members (F : SupplierFamily) (I : InputA) (q : Question) (allowance : Nat) :
    Option (List AtomTable) :=
  match F with
  | .fixed T => some [T]
  | .listed _ Ts => some Ts
  | .interval V => if (V.relevantOpen I q).length ≤ allowance then some (V.members I q) else none

theorem SupplierFamily.members_wholes {F : SupplierFamily} (hF : F.Admitted) {I : InputA}
    {q : Question} {allowance : Nat} {Ts : List AtomTable} (h : F.members I q allowance = some Ts) :
    ∀ T ∈ Ts, T.wholes = F.wholes := by
  cases F with
  | fixed T =>
    simp only [members, Option.some.injEq] at h; subst h
    intro T' hT'; simp only [List.mem_singleton] at hT'; subst hT'; rfl
  | listed w Ts' =>
    simp only [members, Option.some.injEq] at h; subst h
    exact fun T hT => (hF T hT).1
  | interval V =>
    simp only [members] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      intro T hT
      simp only [AtomInterval.members, List.mem_map] at hT
      obtain ⟨S, -, rfl⟩ := hT; rfl
    · cases h

/-- Within the allowance a family always has its members. -/
theorem SupplierFamily.members_isSome (F : SupplierFamily) (I : InputA) (q : Question)
    (allowance : Nat) (h : ∀ V, F = .interval V → (V.relevantOpen I q).length ≤ allowance) :
    ∃ Ts, F.members I q allowance = some Ts := by
  cases F with
  | fixed T => exact ⟨_, rfl⟩
  | listed w Ts => exact ⟨_, rfl⟩
  | interval V => exact ⟨V.members I q, by simp only [members, ite_eq_left (h V rfl)]⟩

/-- An interval stops at its allowance exactly when it has more relevant open entries. -/
theorem SupplierFamily.members_interval_none_iff (V : AtomInterval) (I : InputA) (q : Question)
    (allowance : Nat) :
    (SupplierFamily.interval V).members I q allowance = none ↔
      allowance < (V.relevantOpen I q).length := by
  simp only [members]
  split <;> simp_all

/-- **Relevance for an interval**: over a consistent interval the possible answers are those of
the tables adding a subset of the relevant open entries to the known ones. -/
theorem AtomInterval.possibleAnsOver_iff_members {V : AtomInterval} (hV : V.Consistent)
    (I : InputA) (q : Question) (a : Ans) :
    PossibleAnsOver V.family I q a ↔ ∃ T ∈ V.members I q, PossibleAnsA T.toAtoms I q a := by
  classical
  constructor
  · rintro ⟨A, ⟨hlo, hup⟩, hposs⟩
    let S := (V.relevantOpen I q).filter (fun e => decide (A.holds e.1 e.2))
    refine ⟨⟨V.wholes, V.known ++ S⟩, List.mem_map.2 ⟨S, Language.mem_subsets
      List.filter_sublist, rfl⟩, ?_⟩
    refine (possibleAnsA_congr (fun k hk b hb => ?_) a).1 hposs
    simp only [AtomTable.toAtoms, Atoms.holds_ofHolds, List.mem_append]
    constructor
    · intro hA
      by_cases hkn : (k, b) ∈ V.known
      · exact Or.inl hkn
      · right
        have h1 : (k, b) ∈ V.openEntries := by
          simp [AtomInterval.openEntries, hup k b hA, hkn]
        have h2 : (k, b) ∈ V.relevantOpen I q := by
          simp [AtomInterval.relevantOpen, h1, hk, hb]
        exact List.mem_filter.2 ⟨h2, decide_eq_true hA⟩
    · rintro (h | h)
      · exact hlo _ h
      · exact (List.mem_filter.1 h).2 |> of_decide_eq_true
  · rintro ⟨T, hT, hposs⟩
    simp only [AtomInterval.members, List.mem_map] at hT
    obtain ⟨S, hS, rfl⟩ := hT
    refine ⟨_, ⟨fun e he => ?_, fun k b h => ?_⟩, hposs⟩
    · simp only [AtomTable.toAtoms, Atoms.holds_ofHolds]; exact List.mem_append_left _ he
    · simp only [AtomTable.toAtoms, Atoms.holds_ofHolds, List.mem_append] at h
      rcases h with h | h
      · exact hV _ h
      · have h1 := (Language.sublist_of_mem_subsets hS).subset h
        have h2 : (k, b) ∈ V.openEntries := (List.mem_filter.1 (List.mem_dedup.1 h1)).1
        exact (List.mem_filter.1 h2).1

/-- **The members of an admitted family carry its possible answers.** -/
theorem SupplierFamily.members_spec {F : SupplierFamily} (hF : F.Admitted) {I : InputA}
    {q : Question} {allowance : Nat} {Ts : List AtomTable} (h : F.members I q allowance = some Ts)
    (a : Ans) : PossibleAnsOver F.denote I q a ↔ ∃ T ∈ Ts, PossibleAnsA T.toAtoms I q a := by
  cases F with
  | fixed T =>
    simp only [members, Option.some.injEq] at h; subst h
    simp [denote, PossibleAnsOver, PossibleAnsA]
  | listed w Ts' =>
    simp only [members, Option.some.injEq] at h; subst h
    simp only [denote, PossibleAnsOver, PossibleAnsA, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨A, ⟨T, hT, rfl⟩, h⟩; exact ⟨T, hT, h⟩
    · rintro ⟨T, hT, h⟩; exact ⟨_, ⟨T, hT, rfl⟩, h⟩
  | interval V =>
    simp only [members] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      exact V.possibleAnsOver_iff_members hF.2 I q a
    · cases h

end Reference
end Cascade

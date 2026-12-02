import Mathlib.Tactic

/-!
# Gen3Fixtures — the Gen3 fixtures `FX-16` (recording regime) and `U9C7` (semantic fidelity), ported

Draft for parent row `E-G3-fx`.  No `sorry`, no new axiom.
Sources (read in full, and re-run with `python3 -I`, both exit 0):
`history/collection_v2/earlier_generations/gen3_ledger_and_fixtures/06_BOOTSTRAP_fixtures_FX16_regime.py`
`history/collection_v2/earlier_generations/gen3_ledger_and_fixtures/06_BOOTSTRAP_fixtures_U9C7_fidelity.py`

AUTHOR-STATED STANDING, preserved: FX-16 — "FRONTIER FIXTURE. NOT THEORY. NOTHING ADMITTED."  U9C7 — "NO CHECK
ABOVE COUNTS AS DISCRIMINATING EVIDENCE UNTIL AN INDEPENDENT PASS HAS ATTACKED IT.  NOTHING HERE IS PROMOTED.
NO CONTRACT EXISTS."  The statements below are finite facts about the fixtures' own data, plus the general
theorems of which several guards are instances.  They do not promote anything the sources did not.

## U9C7 (all 14 checks, on the fixture's 64 histories, in the fixture's order)
`u9c7_Q1` … `u9c7_Q11`, `u9c7_witnesses`.

## FX-16
* A1 — `determines_iff_factors` (general), `fx16_A_counts` (8625 pairs, 7349 determinate).
* B1 — `powerset_adequacy_forces_discrete` (general: P3, the powerset collapse), `fx16_B_nondiscrete_witness`.
* C1 / E1 — `lawful_iff_meet_nonempty`, `lawful_determined_by_vocabulary` (general);
  `fx16_C_reason_counterexample` (the fixture's printed reason is not the invariant).
* D1 — `fx16_D_maximal`, `fx16_D_contains_empty`, `fx16_D_generable_without_empty` (the guard's "0 of 6" depends
  on the empty cover and on the regime-size cap of 3).
* F1 — `full_family_answers` (general: the derived-empty cell), `fx16_F_partial`, `fx16_F_full`.
* G1 — `fx16_G` (the purpose-filtered vocabulary is EMPTY; its adequacy is vacuous).
* H0 — `fx16_H0_counts` (5152 live, 3036 mutated).  H3, H4 — `reading_nil`, `reading_append_subset`.
* H1, H2 (Python object immutability) have no mathematical content to port.
-/

set_option autoImplicit false

namespace Cascade.Port.Gen3

/-! # Part I — U9C7: relativisation forces bivalence and does not determine meaning -/

/-- A history of the fixture: two possible occupants `p`, `q` of one stable location; each may exist, may be at
the location, may be leaking.  Field order is the fixture's bit order. -/
structure Hist where
  Ep : Bool
  Eq : Bool
  Atp : Bool
  Atq : Bool
  Lkp : Bool
  Lkq : Bool
  deriving DecidableEq

def bools : List Bool := [false, true]

/-- The 64 histories in the fixture's enumeration order (`itertools.product([0,1], repeat=6)`). -/
def allH : List Hist :=
  bools.flatMap fun a => bools.flatMap fun b => bools.flatMap fun c => bools.flatMap fun d =>
    bools.flatMap fun e => bools.map fun f => ⟨a, b, c, d, e, f⟩

inductive Bearer | p | q
  deriving DecidableEq

/-- A term: a constant, or the one bound variable. -/
inductive Tm | c (b : Bearer) | x
  deriving DecidableEq

inductive Fm
  | E (t : Tm)
  | Leaking (t : Tm)
  | At (t : Tm)
  | Conn (t u : Tm)
  | and (a b : Fm)
  | or (a b : Fm)
  | not (a : Fm)
  | ex (a : Fm)

def exB : Bearer → Hist → Bool
  | .p, h => h.Ep
  | .q, h => h.Eq

def atB : Bearer → Hist → Bool
  | .p, h => h.Atp
  | .q, h => h.Atq

def lkB : Bearer → Hist → Bool
  | .p, h => h.Lkp
  | .q, h => h.Lkq

/-- Denotation of a term under an assignment to the bound variable. -/
def den (g : Option Bearer) : Tm → Option Bearer
  | .c b => some b
  | .x => g

/-- Strong Kleene conjunction, as the fixture computes it (`T = T₁ ∩ T₂`, `F = F₁ ∪ F₂`). -/
def kand : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def kor : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- The actualist existential: true if some existing instance is true; false if every existing instance is
false, or nothing exists; otherwise a gap. -/
def kex (vs : List (Option Bool)) : Option Bool :=
  if vs.any (· == some true) then some true
  else if vs.all (· == some false) then some false
  else none

/-- The fixture's `val`, pointwise: `none` only where a term fails to denote an existing bearer. -/
def ev (g : Option Bearer) : Fm → Hist → Option Bool
  | .E t, h => (den g t).map fun b => exB b h
  | .Leaking t, h => (den g t).bind fun b => if exB b h then some (lkB b h) else none
  | .At t, h => (den g t).bind fun b => if exB b h then some (atB b h) else none
  | .Conn t u, h =>
      (den g t).bind fun b => (den g u).bind fun b' =>
        if exB b h && exB b' h then some (atB b h == atB b' h) else none
  | .and a b, h => kand (ev g a h) (ev g b h)
  | .or a b, h => kor (ev g a h) (ev g b h)
  | .not a, h => (ev g a h).map (!·)
  | .ex a, h =>
      kex (([Bearer.p, Bearer.q].filter fun d => exB d h).map fun d => ev (some d) a h)

/-- Whether the constants `p`, `q` occur. -/
def hasC (b : Bearer) : Fm → Bool
  | .E t | .Leaking t | .At t => t == .c b
  | .Conn t u => t == .c b || u == .c b
  | .and a c | .or a c => hasC b a || hasC b c
  | .not a | .ex a => hasC b a

/-- INTERNAL translation: guard the constant terms and put the ORIGINAL formula inside the conjunction. -/
def tauInt (f : Fm) : Fm :=
  match hasC .p f, hasC .q f with
  | false, false => f
  | true, false => .and (.E (.c .p)) f
  | false, true => .and (.E (.c .q)) f
  | true, true => .and (.and (.E (.c .p)) (.E (.c .q))) f

/-- EXTERNAL translation: recursive, so a negation ends up OUTSIDE its guard. -/
def tauExt : Fm → Fm
  | .and a b => .and (tauExt a) (tauExt b)
  | .or a b => .or (tauExt a) (tauExt b)
  | .not a => .not (tauExt a)
  | .ex a => .ex (tauExt a)
  | f => tauInt f

def nT (f : Fm) : ℕ := allH.countP fun h => ev none f h == some true
def nF (f : Fm) : ℕ := allH.countP fun h => ev none f h == some false
def nGap (f : Fm) : ℕ := allH.countP fun h => ev none f h == none

def negLeak : Fm := .not (.Leaking (.c .p))
def posLeak : Fm := .Leaking (.c .p)
def negConn : Fm := .not (.Conn (.c .p) (.c .q))
/-- Occupant-anchored: `E(p) ∧ Leaking(p)`. -/
def occ : Fm := tauInt posLeak
/-- Location-anchored: `∃x (At(x, L) ∧ Leaking(x))`. -/
def loc : Fm := .ex (.and (.At .x) (.Leaking .x))

def absentP (h : Hist) : Bool := !h.Ep
def mixed (h : Hist) : Bool := h.Ep != h.Eq
def repl (h : Hist) : Bool := h.Ep && h.Eq && !h.Atp && h.Atq
def isT (f : Fm) (h : Hist) : Bool := ev none f h == some true
def isF (f : Fm) (h : Hist) : Bool := ev none f h == some false

theorem allH_length : allH.length = 64 := by decide

/-- **Check 1 (Q1 fires)**: the two translations of `¬ Leaking(p)` differ — internal true at 16, false at 48;
external true at 48, false at 16. -/
theorem u9c7_Q1 :
    nT (tauInt negLeak) = 16 ∧ nF (tauInt negLeak) = 48 ∧ nT (tauExt negLeak) = 48 ∧
      nF (tauExt negLeak) = 16 := by decide

/-- **Check 2 (Q2 does not fire)**: on the positive predication they agree (true at 16). -/
theorem u9c7_Q2 :
    (allH.all fun h => ev none (tauInt posLeak) h == ev none (tauExt posLeak) h) = true ∧
      nT (tauInt posLeak) = 16 := by decide

/-- **Check 3**: both translations are bivalent (no gaps), so bivalence cannot choose between them. -/
theorem u9c7_bivalent : nGap (tauInt negLeak) = 0 ∧ nGap (tauExt negLeak) = 0 := by decide

/-- **Checks 4–6 (Q3 fires, Q4 does not)**: on the 32 histories where `p` is absent the EXTERNAL reading of
"p is not leaking" is true at all 32, the INTERNAL reading true at none and false at all 32. -/
theorem u9c7_Q3_Q4 :
    allH.countP absentP = 32 ∧
      (allH.countP fun h => absentP h && isT (tauExt negLeak) h) = 32 ∧
      (allH.countP fun h => absentP h && isT (tauInt negLeak) h) = 0 ∧
      (allH.countP fun h => absentP h && isF (tauInt negLeak) h) = 32 := by decide

/-- **Checks 7–8 (Q5 fires, Q6 does not)**: a record is a misreport where its content is false.  With zero
budget the internal reading keeps 16 histories and the external 48; they differ on 32 histories, and on none
where the bearer exists. -/
theorem u9c7_Q5_Q6 :
    (allH.countP fun h => !isF (tauInt negLeak) h) = 16 ∧
      (allH.countP fun h => !isF (tauExt negLeak) h) = 48 ∧
      (allH.countP fun h => isF (tauInt negLeak) h != isF (tauExt negLeak) h) = 32 ∧
      (allH.countP fun h => !absentP h && (isF (tauInt negLeak) h != isF (tauExt negLeak) h)) = 0 := by
  decide

/-- **Checks 9–11 (Q7 fires, Q8 does not)**: negative relational content `¬ Conn(p, q)` — internal true at 8,
external at 56; 32 histories have exactly one bearer; the external reading is true at all of them and the
internal at none. -/
theorem u9c7_Q7_Q8 :
    nT (tauInt negConn) = 8 ∧ nT (tauExt negConn) = 56 ∧ allH.countP mixed = 32 ∧
      (allH.countP fun h => mixed h && isT (tauExt negConn) h) = 32 ∧
      (allH.countP fun h => mixed h && isT (tauInt negConn) h) = 0 := by decide

/-- **Checks 12–13 (Q9, Q10 do not fire)**: occupant-anchored and location-anchored reference differ in both
directions (7 occupant-only, 6 location-only) and agree on 9 histories. -/
theorem u9c7_Q9_Q10 :
    (allH.countP fun h => isT occ h && !isT loc h) = 7 ∧
      (allH.countP fun h => isT loc h && !isT occ h) = 6 ∧
      (allH.countP fun h => isT occ h && isT loc h) = 9 := by decide

/-- **Check 14 (Q11 does not fire)**: on the 4 replacement histories (both exist, `p` not at the location, `q`
at it) the two anchorings disagree on 2. -/
theorem u9c7_Q11 :
    allH.countP repl = 4 ∧ (allH.countP fun h => repl h && (isT occ h != isT loc h)) = 2 := by decide

/-- The two printed witnesses: history 34 (occupant true, location false) and history 21 (the reverse). -/
theorem u9c7_witnesses :
    allH[34]? = some ⟨true, false, false, false, true, false⟩ ∧
      allH[21]? = some ⟨false, true, false, true, false, true⟩ ∧
      isT occ ⟨true, false, false, false, true, false⟩ = true ∧
      isT loc ⟨true, false, false, false, true, false⟩ = false ∧
      isT loc ⟨false, true, false, true, false, true⟩ = true ∧
      isT occ ⟨false, true, false, true, false, true⟩ = false := by decide

/-- The general fact behind checks 1–8, for any content and any history: where the bearer is absent, the
external reading of a negated guarded predication is true and the internal one false. -/
theorem absent_bearer_readings (h : Hist) (habs : h.Ep = false) :
    ev none (tauExt negLeak) h = some true ∧ ev none (tauInt negLeak) h = some false := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  simp only at habs
  subst habs
  cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-! # Part II — FX-16: is the record vocabulary chosen, or generated? -/

/-! ## General theorems of which the guards are instances -/

section General

variable {U ι V A : Type}

/-- **P2, determinacy** (the definition the fixture runs "directly"): histories that agree on every observable
of the regime agree on the inquiry. -/
def Determines (O : ι → U → V) (Q : U → A) : Prop := ∀ a b, (∀ i, O i a = O i b) → Q a = Q b

/-- **Guard A1, in general**: determinacy is factorization of the inquiry through the joint observation (the
"common refinement refines the answer partition").  The two things the fixture compares on 8625 pairs are one
statement. -/
theorem determines_iff_factors (O : ι → U → V) (Q : U → A) :
    Determines O Q ↔ ∀ a b, (fun i => O i a) = (fun i => O i b) → Q a = Q b :=
  ⟨fun h a b hab => h a b fun i => congrFun hab i, fun h a b hab => h a b (funext hab)⟩

/-- The concrete reading of the records taken at `h` from the observables in `S`. -/
def readAt (O : ι → U → V) (S : Set ι) (h : U) : Set U := {x | ∀ i ∈ S, O i x = O i h}

/-- A reading answers the inquiry: it is nonempty and lies in one answer class. -/
def Answered (Q : U → A) (C : Set U) : Prop := C.Nonempty ∧ ∃ a, ∀ x ∈ C, Q x = a

/-- **Guard F1, the derived-empty cell, in general**: if the regime determines the inquiry, the FULL record
family at any history answers it. -/
theorem full_family_answers (O : ι → U → V) (Q : U → A) (hdet : Determines O Q) (h : U) :
    Answered Q (readAt O Set.univ h) :=
  ⟨⟨h, fun _ _ => rfl⟩, Q h, fun x hx => hdet x h fun i => hx i (Set.mem_univ i)⟩

/-- The cover of the occurrence of observable `i` at history `h`. -/
def cover (O : ι → U → V) (i : ι) (h : U) : Set U := {x | O i x = O i h}

/-- The vocabulary a regime can emit: `V = Im(rec)`, a union of partitions. -/
def Voc (O : ι → U → V) : Set (Set U) := {C | ∃ i h, C = cover O i h}

/-- The lawful families `F_V`: what the regime can hand over at one history from a selection of observables. -/
def Lawful (O : ι → U → V) (R : Set (Set U)) : Prop := ∃ (S : Set ι) (h : U), R = (fun i => cover O i h) '' S

/-- **Guards C1 and E1, in general**: a family of covers from the vocabulary is lawful iff its meet is
nonempty.  (The fixture's printed reason, "exactly those containing two classes of one observable", is not
this invariant; see `fx16_C_reason_counterexample`.) -/
theorem lawful_iff_meet_nonempty (O : ι → U → V) (R : Set (Set U)) (hR : R ⊆ Voc O) :
    Lawful O R ↔ (⋂₀ R).Nonempty := by
  constructor
  · rintro ⟨S, h, rfl⟩
    refine ⟨h, ?_⟩
    rintro C ⟨i, _, rfl⟩
    show O i h = O i h
    rfl
  · rintro ⟨h, hh⟩
    refine ⟨{i | cover O i h ∈ R}, h, ?_⟩
    ext C
    constructor
    · intro hC
      obtain ⟨i, h', rfl⟩ := hR hC
      have hmem : h ∈ cover O i h' := hh _ hC
      have heq : cover O i h' = cover O i h := by
        ext x
        show O i x = O i h' ↔ O i x = O i h
        have : O i h = O i h' := hmem
        rw [this]
      exact ⟨i, by show cover O i h ∈ R; rw [← heq]; exact hC, heq.symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact hi

/-- **Guard E1, in general**: for total-function observables the vocabulary determines the lawful families —
two regimes with one vocabulary have the same lawful families. -/
theorem lawful_determined_by_vocabulary {ι' V' : Type} (O : ι → U → V) (O' : ι' → U → V')
    (hV : Voc O = Voc O') (R : Set (Set U)) (hR : R ⊆ Voc O) : Lawful O R ↔ Lawful O' R := by
  rw [lawful_iff_meet_nonempty O R hR, lawful_iff_meet_nonempty O' R (hV ▸ hR)]

/-- **Guard C1, the verdict half**: a family with empty meet answers nothing, so an adequacy implication with
that family as premise is vacuous. -/
theorem empty_meet_not_answered (Q : U → A) (R : Set (Set U)) (h : ¬ (⋂₀ R).Nonempty) :
    ¬ Answered Q (⋂₀ R) := fun ha => h ha.1

/-- **Guard B1, P3 in general — the powerset collapse.**  Let `cl` be an abstraction (extensive, monotone).  If
it is adequate over ALL pairs of subsets — whenever the concrete reading `C₁ ∩ C₂` answers the inquiry, so does
the abstract reading `cl C₁ ∩ cl C₂` — and the inquiry has at least two answers, then `cl` is the identity: only
the discrete abstraction is adequate for every regime at once. -/
theorem powerset_adequacy_forces_discrete (Q : U → A) (cl : Set U → Set U)
    (hext : ∀ S, S ⊆ cl S) (hmono : ∀ S T, S ⊆ T → cl S ⊆ cl T)
    (hadq : ∀ C₁ C₂ : Set U, Answered Q (C₁ ∩ C₂) → Answered Q (cl C₁ ∩ cl C₂))
    (hmulti : ∀ y, ∃ w, Q w ≠ Q y) : ∀ S, cl S = S := by
  intro S
  refine Set.Subset.antisymm (fun y hy => ?_) (hext S)
  by_contra hyS
  obtain ⟨w, hw⟩ := hmulti y
  have hyw : y ≠ w := fun h => hw (h ▸ rfl)
  have hinter : (S ∪ {w}) ∩ {y, w} = {w} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨hz1, hz2 | hz2⟩
      · subst hz2
        rcases hz1 with hz1 | hz1
        · exact absurd hz1 hyS
        · exact hz1
      · exact hz2
    · intro hz
      exact ⟨Or.inr hz, Or.inr hz⟩
  have hans : Answered Q ((S ∪ {w}) ∩ {y, w}) := by
    rw [hinter]
    exact ⟨⟨w, rfl⟩, Q w, fun x hx => by rw [Set.mem_singleton_iff.1 hx]⟩
  obtain ⟨_, a, ha⟩ := hadq _ _ hans
  have hy' : y ∈ cl (S ∪ {w}) ∩ cl {y, w} :=
    ⟨hmono S _ Set.subset_union_left hy, hext _ (Set.mem_insert y _)⟩
  have hw' : w ∈ cl (S ∪ {w}) ∩ cl {y, w} :=
    ⟨hext _ (Or.inr rfl), hext _ (Set.mem_insert_of_mem y rfl)⟩
  exact hw ((ha w hw').trans (ha y hy').symm)

/-! ### H3, H4: the live reader -/

/-- The fixture's `live_reader`: the histories every record in hand allows. -/
def reading (R : List (Set U)) : Set U := {h | ∀ C ∈ R, h ∈ C}

/-- **H3, silence is not clearance**: with no records the history set is entire. -/
theorem reading_nil : reading ([] : List (Set U)) = Set.univ := by
  ext h; simp [reading]

/-- **H4, extension narrows and never grows** — for records that only constrain (no withdrawal). -/
theorem reading_append_subset (R R' : List (Set U)) : reading (R ++ R') ⊆ reading R :=
  fun _ hh C hC => hh C (List.mem_append_left R' hC)

end General

/-! ## The fixture's finite data: four histories, partitions as label 4-tuples, subsets as bitmasks -/

/-- A partition of `{0,1,2,3}` as block labels (a restricted-growth string). -/
abbrev Part := ℕ × ℕ × ℕ × ℕ

def lab (P : Part) : ℕ → ℕ
  | 0 => P.1
  | 1 => P.2.1
  | 2 => P.2.2.1
  | _ => P.2.2.2

/-- The 15 partitions of a 4-element set. -/
def parts : List Part :=
  [(0,0,0,0), (0,0,0,1), (0,0,1,0), (0,0,1,1), (0,0,1,2), (0,1,0,0), (0,1,0,1), (0,1,0,2), (0,1,1,0),
   (0,1,1,1), (0,1,1,2), (0,1,2,0), (0,1,2,1), (0,1,2,2), (0,1,2,3)]

def four : List ℕ := [0, 1, 2, 3]

def same (P : Part) (a b : ℕ) : Bool := lab P a == lab P b

/-- Sublists of a given length, in `itertools.combinations` order. -/
def choose {α : Type} : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (choose k xs).map (x :: ·) ++ choose (k + 1) xs

/-- All sublists. -/
def subs {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (subs xs).map (x :: ·) ++ subs xs

/-- Determinacy by the raw definition, over all pairs of histories. -/
def det (O : List Part) (Q : Part) : Bool :=
  four.all fun a => four.all fun b => !(O.all fun P => same P a b) || same Q a b

def regimes13 : List (List Part) := choose 1 parts ++ choose 2 parts ++ choose 3 parts
def regimes12 : List (List Part) := choose 1 parts ++ choose 2 parts
/-- The multi-answer inquiries (the degenerate one-block stratum excluded). -/
def multiQ : List Part := parts.filter fun Q => Q != (0,0,0,0)

/-- **Guard A1, the fixture's counts**: 575 regimes of size 1–3, 8625 (regime, inquiry) pairs, 7349 of them
determinate. -/
theorem fx16_A_counts :
    regimes13.length = 575 ∧ regimes13.length * parts.length = 8625 ∧
      (regimes13.map fun O => parts.countP fun Q => det O Q).sum = 7349 := by
  decide +kernel

/-- The records from the observables `S` at history `h` answer `Q`: every history they allow has `h`'s answer.
(The reading always contains `h`, so it is nonempty.) -/
def instOK (S : List Part) (Q : Part) (h : ℕ) : Bool :=
  four.all fun x => !(S.all fun P => same P x h) || same Q x h

/-- The two-axis table over partial record families: the number of (regime, inquiry, history, family) with the
given pair (regime determines, records answer now). -/
def cellPartial (r i : Bool) : ℕ :=
  (regimes12.map fun O => (multiQ.map fun Q => (four.map fun h =>
    (subs O).countP fun S => (det O Q == r) && (instOK S Q h == i)).sum).sum).sum

def cellFull (r i : Bool) : ℕ :=
  (regimes12.map fun O => (multiQ.map fun Q =>
    four.countP fun h => (det O Q == r) && (instOK O Q h == i)).sum).sum

/-- **Guard F1, partial families**: all four cells are populated — 8412, 7292, 2172, 7324. -/
theorem fx16_F_partial :
    cellPartial true true = 8412 ∧ cellPartial true false = 7292 ∧ cellPartial false true = 2172 ∧
      cellPartial false false = 7324 := by
  decide +kernel

/-- **Guard F1, full families**: (determines, does not answer) is empty; the others are 4016, 1136, 1568. -/
theorem fx16_F_full :
    cellFull true false = 0 ∧ cellFull true true = 4016 ∧ cellFull false true = 1136 ∧
      cellFull false false = 1568 := by
  decide +kernel

/-- The mutated reader of guard H0: a record read as EXCLUDING its own class. -/
def mutOK (O : List Part) (Q : Part) (h : ℕ) : Bool :=
  let A := four.filter fun x => O.all fun P => !same P x h
  !A.isEmpty && A.all fun x => A.all fun y => same Q x y

/-- **Guard H0, the anchor**: 5152 (regime, inquiry, history) triples answerable under the live reading, 3036
under the mutated one.  (The fixture's "noise floor" is 0 for every relabelling of the four histories, because
the count ranges over all partitions; so the guard says only that 5152 ≠ 3036.) -/
theorem fx16_H0_counts :
    (regimes12.map fun O => (multiQ.map fun Q => four.countP fun h => instOK O Q h).sum).sum = 5152 ∧
      (regimes12.map fun O => (multiQ.map fun Q => four.countP fun h => mutOK O Q h).sum).sum = 3036 := by
  decide +kernel

/-! ### Adequacy of an abstraction, on bitmask subsets of `{0,1,2,3}` (bit `i` = history `i`) -/

/-- Meet of a family (the whole set for the empty family). -/
def meet (R : List ℕ) : ℕ := R.foldl (· &&& ·) 15

/-- Closure of `S` in the Moore family `M`: the meet of its members containing `S`. -/
def clM (M : List ℕ) (S : ℕ) : ℕ := meet (M.filter fun m => S &&& m == S)

/-- A reading answers the inquiry with blocks `Qb`: nonempty and inside one block. -/
def ans (Qb : List ℕ) (S : ℕ) : Bool := S != 0 && Qb.any fun B => S &&& B == S

/-- The fixture's `adequate_over`: for every family, if the concrete reading answers then the abstract one
does. -/
def adequateOver (M Qb : List ℕ) (fams : List (List ℕ)) : Bool :=
  fams.all fun R => !ans Qb (meet R) || ans Qb (meet (R.map (clM M)))

/-- Singles and pairs from a vocabulary, as the fixture forms them. -/
def famsOf (V : List ℕ) : List (List ℕ) := choose 1 V ++ choose 2 V

/-- The inquiry `{{0,1},{2,3}}` and the abstraction `{∅, {0,1}, {2,3}, U}` of parts D and G. -/
def Qb : List ℕ := [3, 12]
def Mab : List ℕ := [0, 3, 12, 15]

/-- **Guard G1.**  The regime `({{0,2},{1,3}}, {{0,3},{1,2}})` emits the covers `{0,2}, {0,3}, {1,2}, {1,3}`.
On that vocabulary the abstraction is not adequate.  Every one of the four covers has closure `U`, so the
fixture's "purpose-filtered" vocabulary (drop the covers whose closure is `U`) is EMPTY, and adequacy on it
holds vacuously.  The forbidden move exhibited is deleting every record. -/
theorem fx16_G :
    adequateOver Mab Qb (famsOf [5, 9, 6, 10]) = false ∧
      ([5, 9, 6, 10].map (clM Mab)) = [15, 15, 15, 15] ∧
      ([5, 9, 6, 10].filter fun C => clM Mab C != 15) = [] ∧
      adequateOver Mab Qb (famsOf []) = true := by
  decide

/-- The first of the six maximal adequate vocabularies the fixture finds:
`∅, {0}, {1}, {0,1}, {2}, {1,2}, {3}, {0,3}, {2,3}, U`. -/
def Vmax : List ℕ := [0, 1, 2, 3, 4, 6, 8, 9, 12, 15]

/-- **Guard D1, the vocabulary is adequate and maximal**: adding any of the six remaining subsets breaks
adequacy. -/
theorem fx16_D_maximal :
    adequateOver Mab Qb (famsOf Vmax) = true ∧
      ([5, 7, 10, 11, 13, 14].all fun s => !adequateOver Mab Qb (famsOf (s :: Vmax))) = true := by
  decide

/-- **Guard D1, why no regime emits it**: it contains the empty cover, and a partition has no empty block.
(The same holds for all six maximal vocabularies; checked by script, see the findings.) -/
theorem fx16_D_contains_empty : (0 ∈ Vmax) ∧ ∀ P ∈ parts, ∀ a ∈ four, ∃ x ∈ four, same P x a = true := by
  decide

/-- Blocks of a partition as bitmasks. -/
def blocks (P : Part) : List ℕ :=
  (four.map fun a => (four.filter fun x => same P x a).foldl (fun m x => m ||| 2 ^ x) 0).eraseDups

/-- The covers emitted by the regime of four observables `{U}`, `{{0,1},{2,3}}`, `{{0,3},{1,2}}`, discrete. -/
def emitted4 : List ℕ := ([(0,0,0,0), (0,0,1,1), (0,1,1,0), (0,1,2,3)] : List Part).flatMap blocks

/-- **Guard D1, without the empty cover and without the size cap**: the regime of FOUR observables
`{U}`, `{{0,1},{2,3}}`, `{{0,3},{1,2}}`, discrete emits exactly `Vmax` minus the empty cover, and the
abstraction is adequate over every lawful family of that regime (every sub-family with nonempty meet).  So
"a maximal adequate vocabulary is not something a regime can emit" holds on the fixture's ground only because
of the empty cover and the cap at regimes of size 3. -/
theorem fx16_D_generable_without_empty :
    (emitted4.all fun C => (Vmax.filter (· != 0)).contains C) = true ∧
      ((Vmax.filter (· != 0)).all fun C => emitted4.contains C) = true ∧
      adequateOver Mab Qb ((subs (Vmax.filter (· != 0))).filter fun R => meet R != 0) = true := by
  decide +kernel

/-- **Guard C1, the printed reason is not the invariant.**  Regime `({{0},{1,2,3}}, {{0,1},{2,3}})`; the family
`{{0}, {2,3}}` takes one cover from each observable (it does NOT contain two classes of one observable), its
meet is empty, and so it is not lawful.  (Of the fixture's 1811 unlawful families, 105 are of this kind.) -/
theorem fx16_C_reason_counterexample :
    blocks (0,1,1,1) = [1, 14] ∧ blocks (0,0,1,1) = [3, 12] ∧ meet [1, 12] = 0 ∧
      (1 ∈ blocks (0,1,1,1) ∧ 12 ∉ blocks (0,1,1,1)) ∧ (12 ∈ blocks (0,0,1,1) ∧ 1 ∉ blocks (0,0,1,1)) := by
  decide

/-- **Guard B1, a non-discrete abstraction adequate under a fixed regime**: regime `({{0},{1,2,3}})`, inquiry
`{{0,1},{2,3}}`, abstraction `{{0}, U}`.  Its lawful families are the empty family and the two single covers.
(Over the powerset this is impossible: `powerset_adequacy_forces_discrete`.) -/
theorem fx16_B_nondiscrete_witness :
    adequateOver [1, 15] Qb [[], [1], [14]] = true ∧ clM [1, 15] 2 = 15 := by decide

end Cascade.Port.Gen3

/-! ## Axiom audit -/
#print axioms Cascade.Port.Gen3.u9c7_Q1
#print axioms Cascade.Port.Gen3.u9c7_Q9_Q10
#print axioms Cascade.Port.Gen3.lawful_iff_meet_nonempty
#print axioms Cascade.Port.Gen3.powerset_adequacy_forces_discrete
#print axioms Cascade.Port.Gen3.fx16_A_counts
#print axioms Cascade.Port.Gen3.fx16_F_partial
#print axioms Cascade.Port.Gen3.fx16_D_generable_without_empty
#print axioms Cascade.Port.Gen3.fx16_G

import Form.Ops.Checks
import Form.Ops.Attach
import Form.Ops.AttachSource
import Form.Ops.Individuate

/-!
# Form.Ops.Alternatives — exact splitting into alternatives, under a node budget

`alts` resolves whole-level attachments by exact splitting (`alts_exact`); tallies over the alternatives say what they decide; `askAltsCore` is the budgeted procedure, exact where it completes (`askAltsCore_exact`), refusing above its node budget and reporting `unsupported` where splitting cannot help.

Part of the operations on presentations; `Form.Ops` imports all of them.
-/

namespace Form
namespace Pres

/-! ## Alternatives: resolving whole-level attachments by exact splitting, under a node budget -/

theorem struct_frame {P Q : Pres} (h : SameFrame P Q) : Q.struct = P.struct := h.tree.struct

/-- The declared parts of `w` (as computed through `parentOf`). -/
def children (P : Pres) (w : Nat) : List Nat := P.refs.filter (fun c => P.parentOf c == some w)

theorem mem_children {P : Pres} {w c : Nat} : c ∈ P.children w ↔ c ∈ P.refs ∧ P.parentOf c = some w := by
  simp [children]

/-- The first known connection whose **target** is a closed whole. -/
def unresolvedT (P : Pres) : Option Edge :=
  P.known.find? (fun e => !P.isHolder e.2)

/-- The first known connection whose **source** is a closed whole. -/
def unresolvedS (P : Pres) : Option Edge :=
  P.known.find? (fun e => !P.isHolder e.1)

/-- **One splitting step**: the exact alternatives for the first whole-level attachment to (then
from) a closed whole, or `none` when every known connection is attached to holders. -/
def splitStep (P : Pres) : Option (List Pres) :=
  match P.unresolvedT with
  | some e => some ((P.children e.2).map (fun c => P.attach e.1 e.2 c))
  | none => match P.unresolvedS with
    | some e => some ((P.children e.1).map (fun c => P.attachS e.1 e.2 c))
    | none => none

theorem splitStep_frame {P : Pres} {L : List Pres} (h : P.splitStep = some L) :
    ∀ A ∈ L, SameFrame P A := by
  intro A hA
  unfold splitStep at h
  split at h
  · simp only [Option.some.injEq] at h; subst h
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hA; exact frame_attach _ _ _ _
  · split at h
    · simp only [Option.some.injEq] at h; subst h
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hA; exact frame_attachS _ _ _ _
    · cases h

/-- **A splitting step is exact.** -/
theorem splitStep_exact {P : Pres} (hs : P.struct = true) {L : List Pres} (h : P.splitStep = some L)
    (G : Comp) : P.Completes G ↔ ∃ A ∈ L, A.Completes G := by
  unfold splitStep at h
  split at h
  · rename_i e hu
    simp only [Option.some.injEq] at h; subst h
    have hfind := List.find?_some hu
    have hmem := List.mem_of_find?_eq_some hu
    simp only [Bool.not_eq_true'] at hfind
    simp only [List.mem_map]
    constructor
    · intro hG
      obtain ⟨c, hcr, hpc, hG'⟩ := attach_split hs hmem hfind hG
      exact ⟨_, ⟨c, mem_children.2 ⟨hcr, hpc⟩, rfl⟩, hG'⟩
    · rintro ⟨A, ⟨c, hc, rfl⟩, hAG⟩
      obtain ⟨hcr, hpc⟩ := mem_children.1 hc
      exact attach_sub hs hcr hpc hmem hAG
  · split at h
    · rename_i e hv
      simp only [Option.some.injEq] at h; subst h
      have hfind := List.find?_some hv
      have hmem := List.mem_of_find?_eq_some hv
      simp only [Bool.not_eq_true'] at hfind
      simp only [List.mem_map]
      constructor
      · intro hG
        obtain ⟨c, hcr, hpc, hG'⟩ := attachS_split hs hmem hfind hG
        exact ⟨_, ⟨c, mem_children.2 ⟨hcr, hpc⟩, rfl⟩, hG'⟩
      · rintro ⟨A, ⟨c, hc, rfl⟩, hAG⟩
        obtain ⟨hcr, hpc⟩ := mem_children.1 hc
        exact attachS_sub hs hcr hpc hmem hAG
    · cases h

/-- The reference list of alternatives after at most `k` splitting rounds (unbounded; used to
state what the budgeted evaluation computes, never materialized by `askAlts`). -/
def alts : Nat → Pres → List Pres
  | 0, P => [P]
  | k + 1, P => match P.splitStep with
    | some L => L.flatMap (alts k)
    | none => [P]

/-- **The alternatives are exact**: a complete situation is admissible for `P` iff it is
admissible for one of the alternatives. -/
theorem alts_exact (P : Pres) (hs : P.struct = true) :
    ∀ k G, P.Completes G ↔ ∃ A ∈ alts k P, A.Completes G := by
  intro k
  induction k generalizing P with
  | zero => intro G; simp [alts]
  | succ k ih =>
    intro G
    simp only [alts]
    cases hL : P.splitStep with
    | none => simp
    | some L =>
      simp only [List.mem_flatMap]
      rw [splitStep_exact hs hL G]
      constructor
      · rintro ⟨A, hA, hAG⟩
        have hs' : A.struct = true := by rw [struct_frame (splitStep_frame hL A hA)]; exact hs
        obtain ⟨B, hB, hBG⟩ := (ih A hs' G).1 hAG
        exact ⟨B, ⟨A, hA, hB⟩, hBG⟩
      · rintro ⟨B, ⟨A, hA, hB⟩, hBG⟩
        have hs' : A.struct = true := by rw [struct_frame (splitStep_frame hL A hA)]; exact hs
        exact ⟨A, hA, (ih A hs' G).2 ⟨B, hB, hBG⟩⟩

/-- Every alternative has the same declared frame (hence the same referents and questions). -/
theorem alts_frame (P : Pres) : ∀ k, ∀ A ∈ alts k P, SameFrame P A := by
  intro k
  induction k generalizing P with
  | zero => intro A hA; simp [alts] at hA; subst hA; exact ⟨rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    intro A hA
    simp only [alts] at hA
    split at hA
    · rename_i L hL
      simp only [List.mem_flatMap] at hA
      obtain ⟨B, hB, hA⟩ := hA
      have h1 := splitStep_frame hL B hB
      have h2 := ih B A hA
      exact ⟨h2.refs.trans h1.refs, h2.parent.trans h1.parent, h2.openI.trans h1.openI,
        h2.unsettled.trans h1.unsettled⟩
    · simp at hA; subst hA; exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### What the alternatives say: tallies -/

/-- What a set of alternatives jointly says about a route question: whether some alternative
realizes `yes`, some realizes `no`, and whether some alternative is outside the supported class. -/
structure Tally where
  y : Bool
  n : Bool
  u : Bool
  deriving Repr, DecidableEq

def Tally.empty : Tally := ⟨false, false, false⟩

def Tally.join (a b : Tally) : Tally := ⟨a.y || b.y, a.n || b.n, a.u || b.u⟩

theorem Tally.join_empty (a : Tally) : a.join Tally.empty = a := by
  cases a; simp [Tally.join, Tally.empty]

theorem Tally.join_assoc (a b c : Tally) : (a.join b).join c = a.join (b.join c) := by
  cases a; cases b; cases c; simp [Tally.join, Bool.or_assoc]

theorem Tally.empty_join (a : Tally) : Tally.empty.join a = a := by
  cases a; simp [Tally.join, Tally.empty]

/-- The tally of one alternative's exact outcome. -/
def tallyOf : Out → Tally
  | .determined true => ⟨true, false, false⟩
  | .determined false => ⟨false, true, false⟩
  | .underdetermined => ⟨true, true, false⟩
  | .noAdmissible => Tally.empty
  | .unsupported _ => ⟨false, false, true⟩
  | .refused _ => ⟨false, false, true⟩

/-- The tally of a list of alternatives. -/
def tallyList (L : List Pres) (S T : List Nat) (ℓ : Nat) : Tally :=
  L.foldr (fun A t => (tallyOf (A.ask S T ℓ)).join t) Tally.empty

theorem tallyList_append (L₁ L₂ : List Pres) (S T : List Nat) (ℓ : Nat) :
    tallyList (L₁ ++ L₂) S T ℓ = (tallyList L₁ S T ℓ).join (tallyList L₂ S T ℓ) := by
  induction L₁ with
  | nil => rw [List.nil_append]; exact (Tally.empty_join _).symm
  | cons A L ih =>
    simp only [tallyList, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, Tally.join_assoc]

theorem tallyList_y (L : List Pres) (S T : List Nat) (ℓ : Nat) :
    (tallyList L S T ℓ).y = true ↔ ∃ A ∈ L, (tallyOf (A.ask S T ℓ)).y = true := by
  induction L with
  | nil => simp [tallyList, Tally.empty]
  | cons A L ih =>
    simp only [tallyList, List.foldr_cons, Tally.join, Bool.or_eq_true, List.mem_cons] at ih ⊢
    rw [ih]
    constructor
    · rintro (h | ⟨B, hB, h⟩); exact ⟨A, Or.inl rfl, h⟩; exact ⟨B, Or.inr hB, h⟩
    · rintro ⟨B, rfl | hB, h⟩; exact Or.inl h; exact Or.inr ⟨B, hB, h⟩

theorem tallyList_n (L : List Pres) (S T : List Nat) (ℓ : Nat) :
    (tallyList L S T ℓ).n = true ↔ ∃ A ∈ L, (tallyOf (A.ask S T ℓ)).n = true := by
  induction L with
  | nil => simp [tallyList, Tally.empty]
  | cons A L ih =>
    simp only [tallyList, List.foldr_cons, Tally.join, Bool.or_eq_true, List.mem_cons] at ih ⊢
    rw [ih]
    constructor
    · rintro (h | ⟨B, hB, h⟩); exact ⟨A, Or.inl rfl, h⟩; exact ⟨B, Or.inr hB, h⟩
    · rintro ⟨B, rfl | hB, h⟩; exact Or.inl h; exact Or.inr ⟨B, hB, h⟩

theorem tallyList_u (L : List Pres) (S T : List Nat) (ℓ : Nat) :
    (tallyList L S T ℓ).u = false ↔ ∀ A ∈ L, (tallyOf (A.ask S T ℓ)).u = false := by
  induction L with
  | nil => simp [tallyList, Tally.empty]
  | cons A L ih =>
    simp only [tallyList, List.foldr_cons, Tally.join, Bool.or_eq_false_iff, List.mem_cons] at ih ⊢
    rw [ih]
    constructor
    · rintro ⟨h1, h2⟩ B (rfl | hB); exact h1; exact h2 B hB
    · intro h; exact ⟨h A (Or.inl rfl), fun B hB => h B (Or.inr hB)⟩

-- REUSE whole-goal probe: Form.Pres.tallyOf_exact
set_option maxHeartbeats 80000 in
#time example {A : Pres} {S T : List Nat} {ℓ : Nat} (hu : (tallyOf (A.ask S T ℓ)).u = false) :
    ((tallyOf (A.ask S T ℓ)).y = true ↔ ∃ G, A.Completes G ∧ A.Ans G S T ℓ) ∧
    ((tallyOf (A.ask S T ℓ)).n = true ↔ ∃ G, A.Completes G ∧ ¬ A.Ans G S T ℓ) := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Form.Pres.tallyOf_exact
/-- One alternative's tally is exact when its own outcome is not `unsupported`. -/
theorem tallyOf_exact {A : Pres} {S T : List Nat} {ℓ : Nat} (hu : (tallyOf (A.ask S T ℓ)).u = false) :
    ((tallyOf (A.ask S T ℓ)).y = true ↔ ∃ G, A.Completes G ∧ A.Ans G S T ℓ) ∧
    ((tallyOf (A.ask S T ℓ)).n = true ↔ ∃ G, A.Completes G ∧ ¬ A.Ans G S T ℓ) := by
  cases ho : A.ask S T ℓ with
  | unsupported why => simp [ho, tallyOf] at hu
  | refused b => simp [ho, tallyOf] at hu
  | noAdmissible =>
    have hn := A.ask_noAdmissible ho
    simp only [tallyOf, Tally.empty, Bool.false_eq_true, false_iff]
    exact ⟨fun ⟨G, hG, _⟩ => hn ⟨G, hG⟩, fun ⟨G, hG, _⟩ => hn ⟨G, hG⟩⟩
  | underdetermined =>
    obtain ⟨h1, h2, h3, h4⟩ := A.ask_underdetermined ho
    simp only [tallyOf, true_iff]
    exact ⟨⟨_, h1, h2⟩, ⟨_, h3, h4⟩⟩
  | determined b =>
    obtain ⟨⟨G0, hG0⟩, hall⟩ := A.ask_determined ho
    cases b with
    | true =>
      simp only [tallyOf, true_iff, Bool.false_eq_true, false_iff, not_exists, not_and, not_not]
      exact ⟨⟨G0, hG0, (hall G0 hG0).2 rfl⟩, fun G hG => (hall G hG).2 rfl⟩
    | false =>
      simp only [tallyOf, Bool.false_eq_true, false_iff, not_exists, not_and, true_iff]
      refine ⟨fun G hG ha => by simpa using (hall G hG).1 ha, G0, hG0, fun ha => ?_⟩
      simpa using (hall G0 hG0).1 ha

/-- **The tally of an exact cover is the exact answer field** (when no alternative is
unsupported): `y` iff `yes` is possible, `n` iff `no` is possible. -/
theorem tally_exact {P : Pres} {L : List Pres}
    (hcov : ∀ G, P.Completes G ↔ ∃ A ∈ L, A.Completes G) (hfr : ∀ A ∈ L, SameFrame P A)
    {S T : List Nat} {ℓ : Nat} (hu : (tallyList L S T ℓ).u = false) :
    ((tallyList L S T ℓ).y = true ↔ ∃ G, P.Completes G ∧ P.Ans G S T ℓ) ∧
    ((tallyList L S T ℓ).n = true ↔ ∃ G, P.Completes G ∧ ¬ P.Ans G S T ℓ) := by
  have hu' := (tallyList_u L S T ℓ).1 hu
  have hAns : ∀ A ∈ L, ∀ G, (A.Ans G S T ℓ ↔ P.Ans G S T ℓ) := by
    intro A hA G; simp only [Ans, (hfr A hA).den]
  rw [tallyList_y, tallyList_n]
  constructor
  · constructor
    · rintro ⟨A, hA, h⟩
      obtain ⟨G, hG, ha⟩ := (tallyOf_exact (hu' A hA)).1.1 h
      exact ⟨G, (hcov G).2 ⟨A, hA, hG⟩, (hAns A hA G).1 ha⟩
    · rintro ⟨G, hG, ha⟩
      obtain ⟨A, hA, hAG⟩ := (hcov G).1 hG
      exact ⟨A, hA, (tallyOf_exact (hu' A hA)).1.2 ⟨G, hAG, (hAns A hA G).2 ha⟩⟩
  · constructor
    · rintro ⟨A, hA, h⟩
      obtain ⟨G, hG, ha⟩ := (tallyOf_exact (hu' A hA)).2.1 h
      exact ⟨G, (hcov G).2 ⟨A, hA, hG⟩, fun h' => ha ((hAns A hA G).2 h')⟩
    · rintro ⟨G, hG, ha⟩
      obtain ⟨A, hA, hAG⟩ := (hcov G).1 hG
      exact ⟨A, hA, (tallyOf_exact (hu' A hA)).2.2 ⟨G, hAG, fun h' => ha ((hAns A hA G).1 h')⟩⟩

def msgAltUnsup : String :=
  "an alternative is outside the supported class (a known connection to a referent of unsettled \
  existence, a closed whole whose parts are all of unsettled existence, or an undeclared endpoint)"

/-- The outcome reported by a tally. -/
def Tally.toOut (t : Tally) : Out :=
  if t.u then .unsupported msgAltUnsup
  else match t.y, t.n with
    | true, true => .underdetermined
    | true, false => .determined true
    | false, true => .determined false
    | false, false => .noAdmissible

theorem Tally.toOut_ne_refused (t : Tally) (b : Nat) : t.toOut ≠ .refused b := by
  unfold Tally.toOut; split
  · simp
  · split <;> simp

/-! ### Budgeted evaluation (the public procedure) -/

/-- One step of the budgeted fold over sibling alternatives: run the child with the remaining
budget and accumulate its tally; once a child is refused, nothing further is run. -/
def stepW (f : Nat → Pres → Option (Tally × Nat)) : Option (Tally × Nat) → Pres → Option (Tally × Nat)
  | none, _ => none
  | some (t, b), A => (f b A).map (fun p => (t.join p.1, p.2))

theorem foldl_stepW_none (f : Nat → Pres → Option (Tally × Nat)) :
    ∀ L : List Pres, L.foldl (stepW f) none = none
  | [] => rfl
  | _ :: L => foldl_stepW_none f L

/-- **Budgeted depth-first evaluation of the alternatives.**  Every visited node (one splitting
step, or one leaf `ask`) is guarded by and consumes one unit of `budget`; `fuel` bounds the
splitting depth.  Exhausting either returns `none` — a resource refusal — and nothing beyond the
current path and its sibling list is ever built.  The second component is the unused budget. -/
def walkB (S T : List Nat) (ℓ : Nat) : Nat → Nat → Pres → Option (Tally × Nat)
  | _, 0, _ => none
  | 0, b + 1, P => match P.splitStep with
    | none => some (tallyOf (P.ask S T ℓ), b)
    | some _ => none
  | k + 1, b + 1, P => match P.splitStep with
    | none => some (tallyOf (P.ask S T ℓ), b)
    | some L => L.foldl (stepW (walkB S T ℓ k)) (some (Tally.empty, b))

/-- Budget zero refuses before any splitting or evaluation. -/
theorem walkB_zero (S T : List Nat) (ℓ k : Nat) (P : Pres) : walkB S T ℓ k 0 P = none := by
  cases k <;> rfl

/-- **Completion parity**: a completed budgeted evaluation computes exactly the tally of the
reference alternatives. -/
theorem walkB_spec (S T : List Nat) (ℓ : Nat) :
    ∀ k b P t b', walkB S T ℓ k b P = some (t, b') → t = tallyList (alts k P) S T ℓ := by
  intro k
  induction k with
  | zero =>
    intro b P t b' h
    cases b with
    | zero => cases h
    | succ b =>
      simp only [walkB] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simp [alts, tallyList, Tally.join_empty]
      · cases h
  | succ k ih =>
    intro b P t b' h
    cases b with
    | zero => cases h
    | succ b =>
      simp only [walkB] at h
      split at h
      · rename_i hL
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simp [alts, hL, tallyList, Tally.join_empty]
      · rename_i L hL
        simp only [alts, hL]
        -- the fold accumulates the tallies of the children's alternatives, in order
        have key : ∀ (L : List Pres) (t0 : Tally) (b0 : Nat) t b',
            L.foldl (stepW (walkB S T ℓ k)) (some (t0, b0)) = some (t, b') →
            t = t0.join (tallyList (L.flatMap (alts k)) S T ℓ) := by
          intro L
          induction L with
          | nil =>
            intro t0 b0 t b' h
            simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            simp [tallyList, Tally.join_empty]
          | cons A L ihL =>
            intro t0 b0 t b' h
            simp only [List.foldl_cons] at h
            cases hA : walkB S T ℓ k b0 A with
            | none =>
              simp only [stepW, hA, Option.map_none] at h
              rw [foldl_stepW_none] at h; cases h
            | some p =>
              obtain ⟨tA, b1⟩ := p
              simp only [stepW, hA, Option.map_some] at h
              have h1 := ihL _ _ _ _ h
              have h2 := ih b0 A tA b1 hA
              rw [h1, h2, List.flatMap_cons, tallyList_append, Tally.join_assoc]
        rw [key L Tally.empty b t b' h, Tally.empty_join]

/-- **The budgeted evaluation core.**  The budget limits the number of search nodes *visited*
(splitting steps plus leaf evaluations) and is checked before each node; the sibling list of an
admitted split node is built in full (its length is the number of parts of the whole).
Exhaustion of budget or fuel is `refused budget`, never `noAdmissible`, a determined answer or a
mismatch. -/
def askAltsCore (P : Pres) (fuel budget : Nat) (S T : List Nat) (ℓ : Nat) : Out :=
  match walkB S T ℓ fuel budget P with
  | none => .refused budget
  | some (t, _) => t.toOut

/-- The two possibilities: a resource refusal, or the outcome of the reference alternatives. -/
theorem askAltsCore_cases (P : Pres) (fuel budget : Nat) (S T : List Nat) (ℓ : Nat) :
    P.askAltsCore fuel budget S T ℓ = .refused budget ∨
      P.askAltsCore fuel budget S T ℓ = (tallyList (alts fuel P) S T ℓ).toOut := by
  unfold askAltsCore
  cases h : walkB S T ℓ fuel budget P with
  | none => exact Or.inl rfl
  | some p => obtain ⟨t, b'⟩ := p; right; simp only; rw [walkB_spec S T ℓ fuel budget P t b' h]

theorem askAltsCore_zero (P : Pres) (fuel : Nat) (S T : List Nat) (ℓ : Nat) :
    P.askAltsCore fuel 0 S T ℓ = .refused 0 := by
  simp [askAltsCore, walkB_zero]

/-- An answer other than a refusal is the reference outcome. -/
theorem askAltsCore_ref {P : Pres} {fuel budget : Nat} {S T : List Nat} {ℓ : Nat} {o : Out}
    (h : P.askAltsCore fuel budget S T ℓ = o) (ho : ∀ b, o ≠ .refused b) :
    (tallyList (alts fuel P) S T ℓ).toOut = o := by
  rcases askAltsCore_cases P fuel budget S T ℓ with h' | h'
  · rw [h] at h'; exact absurd h' (ho budget)
  · rw [← h', h]

-- REUSE whole-goal probe: Form.Pres.toOut_u
set_option maxHeartbeats 80000 in
#time example {t : Tally} (h : ∀ why, t.toOut ≠ .unsupported why) : t.u = false := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Form.Pres.toOut_u
theorem toOut_u {t : Tally} (h : ∀ why, t.toOut ≠ .unsupported why) : t.u = false := by
  unfold Tally.toOut at h
  cases hu : t.u
  · rfl
  · simp [hu] at h

theorem askAltsCore_exact {P : Pres} (hs : P.struct = true) {fuel budget : Nat} {S T : List Nat}
    {ℓ : Nat} {o : Out} (h : P.askAltsCore fuel budget S T ℓ = o) (ho : ∀ b, o ≠ .refused b)
    (hu : ∀ why, o ≠ .unsupported why) :
    let t := tallyList (alts fuel P) S T ℓ
    (t.y = true ↔ ∃ G, P.Completes G ∧ P.Ans G S T ℓ) ∧
    (t.n = true ↔ ∃ G, P.Completes G ∧ ¬ P.Ans G S T ℓ) ∧ t.toOut = o := by
  have href := askAltsCore_ref h ho
  have htu : (tallyList (alts fuel P) S T ℓ).u = false := toOut_u (fun why e => hu why (href ▸ e))
  exact ⟨(tally_exact (alts_exact P hs fuel) (alts_frame P fuel) htu).1,
    (tally_exact (alts_exact P hs fuel) (alts_frame P fuel) htu).2, href⟩

theorem askAltsCore_determined {P : Pres} (hs : P.struct = true) {fuel budget : Nat} {S T : List Nat}
    {ℓ : Nat} {b : Bool} (h : P.askAltsCore fuel budget S T ℓ = .determined b) :
    (∃ G, P.Completes G) ∧ ∀ G, P.Completes G → (P.Ans G S T ℓ ↔ b = true) := by
  obtain ⟨hy, hn, ht⟩ := askAltsCore_exact hs h (fun _ => by simp) (fun _ => by simp)
  unfold Tally.toOut at ht
  split at ht
  · cases ht
  · split at ht <;> simp only [Out.determined.injEq, reduceCtorEq] at ht <;> subst ht
    · rename_i h1 h2
      obtain ⟨G0, hG0, _⟩ := hy.1 h1
      refine ⟨⟨G0, hG0⟩, fun G hG => ⟨fun _ => rfl, fun _ => ?_⟩⟩
      by_contra hna
      have := hn.2 ⟨G, hG, hna⟩; simp_all
    · rename_i h1 h2
      obtain ⟨G0, hG0, _⟩ := hn.1 h2
      refine ⟨⟨G0, hG0⟩, fun G hG => ⟨fun ha => ?_, fun h => by cases h⟩⟩
      have := hy.2 ⟨G, hG, ha⟩; simp_all

-- REUSE whole-goal probe: Form.Pres.askAltsCore_underdetermined
set_option maxHeartbeats 80000 in
#time example {P : Pres} (hs : P.struct = true) {fuel budget : Nat}
    {S T : List Nat} {ℓ : Nat} (h : P.askAltsCore fuel budget S T ℓ = .underdetermined) :
    (∃ G, P.Completes G ∧ P.Ans G S T ℓ) ∧ (∃ G, P.Completes G ∧ ¬ P.Ans G S T ℓ) := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Form.Pres.askAltsCore_underdetermined
theorem askAltsCore_underdetermined {P : Pres} (hs : P.struct = true) {fuel budget : Nat}
    {S T : List Nat} {ℓ : Nat} (h : P.askAltsCore fuel budget S T ℓ = .underdetermined) :
    (∃ G, P.Completes G ∧ P.Ans G S T ℓ) ∧ (∃ G, P.Completes G ∧ ¬ P.Ans G S T ℓ) := by
  obtain ⟨hy, hn, ht⟩ := askAltsCore_exact hs h (fun _ => by simp) (fun _ => by simp)
  unfold Tally.toOut at ht
  split at ht
  · cases ht
  · split at ht <;> simp only [reduceCtorEq] at ht
    rename_i h1 h2
    exact ⟨hy.1 h1, hn.1 h2⟩

theorem askAltsCore_noAdmissible {P : Pres} (hs : P.struct = true) {fuel budget : Nat}
    {S T : List Nat} {ℓ : Nat} (h : P.askAltsCore fuel budget S T ℓ = .noAdmissible) :
    ¬ ∃ G, P.Completes G := by
  obtain ⟨hy, hn, ht⟩ := askAltsCore_exact hs h (fun _ => by simp) (fun _ => by simp)
  unfold Tally.toOut at ht
  split at ht
  · cases ht
  · split at ht <;> simp only [reduceCtorEq] at ht
    rename_i h1 h2
    rintro ⟨G, hG⟩
    by_cases ha : P.Ans G S T ℓ
    · have := hy.2 ⟨G, hG, ha⟩; simp_all
    · have := hn.2 ⟨G, hG, ha⟩; simp_all

/-- **Exact procedure over alternatives, under a node budget**, with the same leading guards as
`ask`: undeclared or unsettled endpoints and malformed declarations are declined before any
splitting (malformed input is never reported as contradictory evidence). -/
def askAlts (P : Pres) (fuel budget : Nat) (S T : List Nat) (ℓ : Nat) : Out :=
  if !P.endpointsOK S T then .unsupported "an endpoint is not a declared referent known to exist"
  else if !P.wellDeclared then .unsupported msgMalformed
  else P.askAltsCore fuel budget S T ℓ

theorem askAlts_core {P : Pres} {fuel budget : Nat} {S T : List Nat} {ℓ : Nat} {o : Out}
    (h : P.askAlts fuel budget S T ℓ = o) (hu : ∀ why, o ≠ .unsupported why) :
    P.wellDeclared = true ∧ P.askAltsCore fuel budget S T ℓ = o := by
  unfold askAlts at h
  split at h
  · exact absurd h.symm (hu _)
  split at h
  · exact absurd h.symm (hu _)
  rename_i hw
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hw
  exact ⟨hw, h⟩

theorem askAlts_determined {P : Pres} {fuel budget : Nat} {S T : List Nat}
    {ℓ : Nat} {b : Bool} (h : P.askAlts fuel budget S T ℓ = .determined b) :
    (∃ G, P.Completes G) ∧ ∀ G, P.Completes G → (P.Ans G S T ℓ ↔ b = true) := by
  obtain ⟨hw, h'⟩ := askAlts_core h (fun _ => by simp)
  exact askAltsCore_determined (P.wellDeclared_struct hw) h'

theorem askAlts_underdetermined {P : Pres} {fuel budget : Nat}
    {S T : List Nat} {ℓ : Nat} (h : P.askAlts fuel budget S T ℓ = .underdetermined) :
    (∃ G, P.Completes G ∧ P.Ans G S T ℓ) ∧ (∃ G, P.Completes G ∧ ¬ P.Ans G S T ℓ) := by
  obtain ⟨hw, h'⟩ := askAlts_core h (fun _ => by simp)
  exact askAltsCore_underdetermined (P.wellDeclared_struct hw) h'

theorem askAlts_noAdmissible {P : Pres} {fuel budget : Nat}
    {S T : List Nat} {ℓ : Nat} (h : P.askAlts fuel budget S T ℓ = .noAdmissible) :
    ¬ ∃ G, P.Completes G := by
  obtain ⟨hw, h'⟩ := askAlts_core h (fun _ => by simp)
  exact askAltsCore_noAdmissible (P.wellDeclared_struct hw) h'

/-- On well-declared input with admissible endpoints, the result is a refusal or the reference
outcome. -/
theorem askAlts_cases (P : Pres) (fuel budget : Nat) (S T : List Nat) (ℓ : Nat)
    (he : P.endpointsOK S T = true) (hw : P.wellDeclared = true) :
    P.askAlts fuel budget S T ℓ = .refused budget ∨
      P.askAlts fuel budget S T ℓ = (tallyList (alts fuel P) S T ℓ).toOut := by
  unfold askAlts
  simp only [he, hw, Bool.not_true, Bool.false_eq_true, if_false]
  exact askAltsCore_cases P fuel budget S T ℓ

/-- Budget zero refuses before any splitting (on input that passes the guards). -/
theorem askAlts_zero (P : Pres) (fuel : Nat) (S T : List Nat) (ℓ : Nat)
    (he : P.endpointsOK S T = true) (hw : P.wellDeclared = true) :
    P.askAlts fuel 0 S T ℓ = .refused 0 := by
  unfold askAlts
  simp only [he, hw, Bool.not_true, Bool.false_eq_true, if_false]
  exact askAltsCore_zero P fuel S T ℓ

/-- **No splittable attachment: more fuel or budget changes nothing.**  When
no known connection is attached to a closed whole (`splitStep = none`), every positive budget, at
any fuel, evaluates the presentation itself as its only alternative: `askAlts` reports the tally of
`ask`.  (Budget zero is the separate resource refusal, `askAlts_zero`.) -/
theorem askAlts_noSplit {P : Pres} (hn : P.splitStep = none) (fuel b : Nat) (S T : List Nat) (ℓ : Nat)
    (he : P.endpointsOK S T = true) (hw : P.wellDeclared = true) :
    P.askAlts fuel (b + 1) S T ℓ = (tallyOf (P.ask S T ℓ)).toOut := by
  unfold askAlts askAltsCore
  simp only [he, hw, Bool.not_true, Bool.false_eq_true, if_false]
  cases fuel <;> simp [walkB, hn]

/-- **The unresolved-existence limit**: if `ask` declines a question and no
attachment can be split, then at every fuel and every positive budget `askAlts` declines it too,
with `msgAltUnsup`.  Splitting cannot answer such a question; existence evidence may. -/
theorem askAlts_noSplit_unsupported {P : Pres} (hn : P.splitStep = none) {S T : List Nat} {ℓ : Nat}
    {why : String} (hu : P.ask S T ℓ = .unsupported why) (fuel b : Nat)
    (he : P.endpointsOK S T = true) (hw : P.wellDeclared = true) :
    P.askAlts fuel (b + 1) S T ℓ = .unsupported msgAltUnsup := by
  rw [askAlts_noSplit hn fuel b S T ℓ he hw, hu]
  rfl

end Pres
end Form

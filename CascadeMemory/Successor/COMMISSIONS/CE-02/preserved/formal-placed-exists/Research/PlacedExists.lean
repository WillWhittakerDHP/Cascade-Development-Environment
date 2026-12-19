import Cascade.Reference.VaryingEvaluator

/-!
# Research.PlacedExists — does "placed ⇒ exists" change the existence verdict? (release 1.0.0)

In 1.0.0 the only place where a bearer's organizational position can be *uncertain* is the
varying-supplier semantics `Cascade.Reference.semanticAnswerOver` (a family of atom suppliers,
declared as a `SupplierFamily`, evaluated by `Cascade.Supplied.runFamily`).  The fixed-organization
semantics (`Cascade.semanticAnswer`) fixes `I.org.μ` for all worlds, so placement is never uncertain
there.

* **Placement** (`Placed A b`): the supplier `A` counts `b` as a member or a constituent of some
  whole.  This is the closest existing notion; the release has no separate "placed" predicate.
* **The added rule**: a situation `(A, W)` is kept only if `Placed A b → W.ex b = true`
  (`Rule b`).  It is an extra admissibility clause, not a release constraint.
* **Possible answers under an extra admissibility clause** (`PossibleAnsWhere R`,
  `semanticAnswerWhere R`): the release's `PossibleAnsOver` and `semanticAnswerOver` with only the
  situations satisfying `R A W` kept.  The clause is an argument, so the rule for one bearer
  studied here (`Rule b`) and the critic's rule for every member placement
  (`CriticPlacement.PlacedExists`) are two settings of one definition; the release's own notions
  are the setting with no clause, and stay the release's.
-/

namespace PlacedExists
open Cascade Reference Supplied

/-! ## Placement and the added rule -/

/-- `b` is placed by supplier `A`: a member or a constituent of some whole. -/
def Placed (A : Atoms) (b : Nat) : Prop := ∃ X, A.member X b ∨ A.constituent X b

/-- The added rule "placed ⇒ exists" for `b`, as a clause on a situation `(A, W)`. -/
def Rule (b : Nat) (A : Atoms) (W : World) : Prop := Placed A b → W.ex b = true

/-- Possible answers over a supplier family when only the situations `(A, W)` satisfying the
extra admissibility clause `R` are kept. -/
def PossibleAnsWhere (R : Atoms → World → Prop) (𝒜 : Set Atoms) (I : InputA) (q : Question)
    (a : Ans) : Prop :=
  ∃ A ∈ 𝒜, ∃ W, AdmissibleA A I W ∧ R A W ∧ answerOfA A I q W = a

/-- An extra clause only removes situations: every answer possible under it is possible in the
release. -/
theorem possibleAnsWhere_sub {R : Atoms → World → Prop} {𝒜 : Set Atoms} {I : InputA}
    {q : Question} {a : Ans} (h : PossibleAnsWhere R 𝒜 I q a) : PossibleAnsOver 𝒜 I q a := by
  obtain ⟨A, hA, W, hW, -, he⟩ := h
  exact ⟨A, hA, W, hW, he⟩

open Classical in
noncomputable def possWhere (R : Atoms → World → Prop) (𝒜 : Set Atoms) (I : InputA)
    (q : Question) : Poss :=
  ⟨decide (PossibleAnsWhere R 𝒜 I q .yes), decide (PossibleAnsWhere R 𝒜 I q .no),
   decide (PossibleAnsWhere R 𝒜 I q .inapplicable)⟩

/-- The verdict over a supplier family under an extra admissibility clause. -/
noncomputable def semanticAnswerWhere (R : Atoms → World → Prop) (𝒜 : Set Atoms) (I : InputA)
    (q : Question) : Verdict :=
  Verdict.ofPoss (possWhere R 𝒜 I q)

theorem possWhere_has (R : Atoms → World → Prop) (𝒜 : Set Atoms) (I : InputA) (q : Question)
    (a : Ans) : (possWhere R 𝒜 I q).has a = true ↔ PossibleAnsWhere R 𝒜 I q a := by
  cases a <;> simp [possWhere, Poss.has]

/-! ## The existence question and its answer in one situation -/

/-- "Does bearer 0 exist?" with a trivial presupposition. -/
def q0 : Question := ⟨.tt, .exists_ 0⟩

theorem answer_q0 (A : Atoms) (I : InputA) (W : World) :
    answerOfA A I q0 W = if W.ex 0 = true then .yes else .no := by
  unfold answerOfA
  simp only [q0, fsemA, if_true]

theorem answer_q0_ne_inap (A : Atoms) (I : InputA) (W : World) :
    answerOfA A I q0 W ≠ .inapplicable := by
  rw [answer_q0]; split <;> simp

/-- Three possibilities fix an underdetermined verdict over a family. -/
theorem over_yes_no {𝒜 : Set Atoms} {I : InputA} {q : Question}
    (hy : PossibleAnsOver 𝒜 I q .yes) (hn : PossibleAnsOver 𝒜 I q .no)
    (hi : ¬ PossibleAnsOver 𝒜 I q .inapplicable) :
    semanticAnswerOver 𝒜 I q = .underdetermined ⟨true, true, false⟩ := by
  unfold semanticAnswerOver possSemOver
  simp only [hy, hn, hi, decide_true, decide_false]
  rfl

/-! ## Example 1: placement uncertain between two blobs, never "nowhere" -/

/-- One description (0) that may refer to bearer 0 or to nothing; no reports, constraints, laws. -/
def I0 : InputA := ⟨1, [[some 0, none]], [], [], [], []⟩

def T_in0 : AtomTable := ⟨2, [(.member 0, 0)]⟩
def T_in1 : AtomTable := ⟨2, [(.member 1, 0)]⟩

/-- Bearer 0 is a member of whole 0 or of whole 1; no member leaves it unplaced. -/
def Fsome : SupplierFamily := .listed 2 [T_in0, T_in1]

/-- The same two placements as an interval: the empty placement is also admitted. -/
def Fopen : SupplierFamily := .interval ⟨2, [], [(.member 0, 0), (.member 1, 0)]⟩

-- The release's own evaluator (computed):
#eval runFamily I0 Fsome (.polar q0) none 10
#eval runFamily I0 Fopen (.polar q0) none 10

/-- The interpretation in which nothing refers. -/
def Wnone (e : Bool) : World := ⟨fun _ => none, fun _ => e, fun _ _ => false⟩

theorem adm_Wnone (A : Atoms) (e : Bool) : AdmissibleA A I0 (Wnone e) where
  dom d := by rcases d with _ | d <;> simp [InputA.candOf, I0, Wnone]
  exist := by intro d b _ h; simp [Wnone] at h
  cons := by simp [I0]
  rep := by simp [I0]

theorem in0_mem : T_in0.toAtoms ∈ Fsome.denote := ⟨T_in0, by simp [Fsome], rfl⟩

/-- **(1) The release's answer, proved**: "does bearer 0 exist?" is underdetermined (yes or no). -/
theorem release_Fsome :
    semanticAnswerOver Fsome.denote I0 q0 = .underdetermined ⟨true, true, false⟩ := by
  refine over_yes_no ⟨_, in0_mem, Wnone true, adm_Wnone _ _, by rw [answer_q0]; rfl⟩
    ⟨_, in0_mem, Wnone false, adm_Wnone _ _, by rw [answer_q0]; rfl⟩ ?_
  rintro ⟨A, -, W, -, h⟩; exact answer_q0_ne_inap A I0 W h

theorem placed_Fsome : ∀ A ∈ Fsome.denote, Placed A 0 := by
  rintro A ⟨T, hT, rfl⟩
  simp only [Fsome, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  · exact ⟨0, Or.inl (by simp [T_in0, AtomTable.toAtoms, Atoms.ofHolds])⟩
  · exact ⟨1, Or.inl (by simp [T_in1, AtomTable.toAtoms, Atoms.ofHolds])⟩

/-- **(2) The answer under the added rule, proved**: determined yes. -/
theorem rule_Fsome : semanticAnswerWhere (Rule 0) Fsome.denote I0 q0 = .determined .yes := by
  have hy : PossibleAnsWhere (Rule 0) Fsome.denote I0 q0 .yes :=
    ⟨_, in0_mem, Wnone true, adm_Wnone _ _, fun _ => rfl, by rw [answer_q0]; rfl⟩
  have hn : ¬ PossibleAnsWhere (Rule 0) Fsome.denote I0 q0 .no := by
    rintro ⟨A, hA, W, -, hr, h⟩
    rw [answer_q0, hr (placed_Fsome A hA)] at h; cases h
  have hi : ¬ PossibleAnsWhere (Rule 0) Fsome.denote I0 q0 .inapplicable := by
    rintro ⟨A, -, W, -, -, h⟩; exact answer_q0_ne_inap A I0 W h
  unfold semanticAnswerWhere possWhere
  simp only [hy, hn, hi, decide_true, decide_false]
  rfl

/-- **The rule changes the release's answer** on `Fsome`. -/
theorem rule_changes_Fsome :
    semanticAnswerWhere (Rule 0) Fsome.denote I0 q0 ≠ semanticAnswerOver Fsome.denote I0 q0 := by
  rw [rule_Fsome, release_Fsome]; simp

/-! ## The converse safety direction -/

/-- Remove `b`'s placements (member and constituent) from a supplier; nothing else changes. -/
def unplace (A : Atoms) (b : Nat) : Atoms where
  constituent X c := A.constituent X c ∧ c ≠ b
  member X c := A.member X c ∧ c ≠ b
  inComponent := A.inComponent
  reaches := A.reaches

theorem unplace_not_placed (A : Atoms) (b : Nat) : ¬ Placed (unplace A b) b := by
  rintro ⟨X, h | h⟩ <;> exact h.2 rfl

theorem unplace_holds_of_ne (A : Atoms) {b c : Nat} (hc : c ≠ b) (k : Key) :
    (unplace A b).holds k c ↔ A.holds k c := by
  cases k <;> simp [Atoms.holds, unplace, hc]

theorem unplace_holds_imp (A : Atoms) (b : Nat) (k : Key) (c : Nat) :
    (unplace A b).holds k c → A.holds k c := by
  cases k
  · exact fun h => h.1
  · exact fun h => h.1
  · exact id
  · exact id

/-- **Conservativity, proved**: if the family is closed under unplacing `b` (every situation's
"no place for `b`" variant is also admitted), the rule changes no possible answer of any question. -/
theorem rule_conservative {𝒜 : Set Atoms} {b : Nat} (hcl : ∀ A ∈ 𝒜, unplace A b ∈ 𝒜)
    (I : InputA) (q : Question) (a : Ans) :
    PossibleAnsWhere (Rule b) 𝒜 I q a ↔ PossibleAnsOver 𝒜 I q a := by
  refine ⟨possibleAnsWhere_sub, ?_⟩
  · rintro ⟨A, hA, W, hW, ha⟩
    by_cases hr : ∃ d, W.ref d = some b
    · obtain ⟨d, hd⟩ := hr
      have hlt : d < I.nDesc := by
        by_contra hn
        have := hW.dom d
        simp [InputA.candOf, hn, hd] at this
      exact ⟨A, hA, W, hW, fun _ => hW.exist d b hlt hd, ha⟩
    · push_neg at hr
      have hag : ∀ ks, AgreeAt A (unplace A b) W ks := by
        intro ks k _ d c hc
        have hcb : c ≠ b := by rintro rfl; exact hr d hc
        exact (unplace_holds_of_ne A hcb k).symm
      have e : ∀ φ, fsemA A I.nDesc W I.laws [] φ ↔ fsemA (unplace A b) I.nDesc W I.laws [] φ :=
        fun φ => fsemA_congr I.laws [] φ (hag _)
      refine ⟨unplace A b, hcl A hA, W,
        ⟨hW.dom, hW.exist, fun c hc => (e c).1 (hW.cons c hc), hW.rep⟩,
        fun h => absurd h (unplace_not_placed A b), ?_⟩
      rw [← ha]; unfold answerOfA; rw [propext (e q.presup), propext (e q.body)]

theorem semanticAnswerWhere_rule_eq {𝒜 : Set Atoms} {b : Nat} (hcl : ∀ A ∈ 𝒜, unplace A b ∈ 𝒜)
    (I : InputA) (q : Question) : semanticAnswerWhere (Rule b) 𝒜 I q = semanticAnswerOver 𝒜 I q :=
  ofPoss_eq_of_has fun a => by rw [possWhere_has, possSemOver_has, rule_conservative hcl]

/-- An interval with no *known* placement of `b` is closed under unplacing `b`. -/
theorem interval_closed (V : AtomInterval) (b : Nat)
    (hk : ∀ e ∈ V.known, e.2 = b → ∀ X, e.1 ≠ .member X ∧ e.1 ≠ .constituent X) :
    ∀ A ∈ V.family, unplace A b ∈ V.family := by
  rintro A ⟨hlo, hup⟩
  refine ⟨fun e he => ?_, fun k c h => hup k c (unplace_holds_imp A b k c h)⟩
  by_cases hc : e.2 = b
  · have hne := hk e he hc
    have h0 := hlo e he
    obtain ⟨k, c⟩ := e
    simp only at hc hne h0 ⊢
    subst hc
    cases k with
    | member X => exact absurd rfl (hne X).1
    | constituent X => exact absurd rfl (hne X).2
    | inComponent X c' => exact h0
    | reaches Y l => exact h0
  · exact (unplace_holds_of_ne A hc e.1).2 (hlo e he)

/-- **Converse on the interval example, proved**: where "no place" is open, the rule leaves the
existence answer as the release gives it (underdetermined). -/
theorem rule_Fopen :
    semanticAnswerWhere (Rule 0) Fopen.denote I0 q0 = semanticAnswerOver Fopen.denote I0 q0 ∧
      semanticAnswerOver Fopen.denote I0 q0 = .underdetermined ⟨true, true, false⟩ := by
  refine ⟨semanticAnswerWhere_rule_eq (interval_closed _ 0 (by simp)) I0 q0, ?_⟩
  have hmem : (⟨2, []⟩ : AtomTable).toAtoms ∈ Fopen.denote :=
    ⟨fun e he => by simp at he, fun k c h => by
      simp [AtomTable.toAtoms] at h⟩
  refine over_yes_no ⟨_, hmem, Wnone true, adm_Wnone _ _, by rw [answer_q0]; rfl⟩
    ⟨_, hmem, Wnone false, adm_Wnone _ _, by rw [answer_q0]; rfl⟩ ?_
  rintro ⟨A, -, W, -, h⟩; exact answer_q0_ne_inap A I0 W h

/-! ## Example 2: the naive converse is false

"The family admits a supplier placing `b` nowhere" is not enough: that supplier may admit no
interpretation at all (here a constraint kills it), so only placed suppliers contribute. -/

/-- Description 0 may refer to bearer 0 or nothing; description 1 refers to bearer 1; constraint:
description 1's bearer is a member of whole 0. -/
def I1 : InputA := ⟨2, [[some 0, none], [some 1]], [], [], [.member 0 (.d 1)], []⟩

def T_nowhere : AtomTable := ⟨2, []⟩
def T_both : AtomTable := ⟨2, [(.member 0, 0), (.member 0, 1)]⟩
def F1 : SupplierFamily := .listed 2 [T_nowhere, T_both]

#eval runFamily I1 F1 (.polar q0) none 10

/-- F1 does allow "no place" for bearer 0. -/
theorem F1_allows_nowhere : ∃ A ∈ F1.denote, ¬ Placed A 0 :=
  ⟨T_nowhere.toAtoms, ⟨T_nowhere, by simp [F1], rfl⟩, by
    rintro ⟨X, h | h⟩ <;> simp [T_nowhere, AtomTable.toAtoms, Atoms.ofHolds] at h⟩

def W1 (e : Bool) : World :=
  ⟨fun d => if d = 1 then some 1 else none, fun c => if c = 0 then e else true, fun _ _ => false⟩

theorem adm_W1 (e : Bool) : AdmissibleA T_both.toAtoms I1 (W1 e) where
  dom d := by rcases d with _ | _ | d <;> simp [InputA.candOf, I1, W1]
  exist := by
    intro d b _ h
    simp only [W1] at h ⊢
    split at h
    · cases h; simp
    · cases h
  cons := by
    intro c hc
    simp only [I1, List.mem_singleton] at hc
    subst hc
    rw [fsemA]
    exact ⟨1, by simp [W1, Tm.eval], by simp [T_both, AtomTable.toAtoms, Atoms.ofHolds]⟩
  rep := by simp [I1]

theorem both_mem : T_both.toAtoms ∈ F1.denote := ⟨T_both, by simp [F1], rfl⟩

theorem nowhere_inadmissible (W : World) : ¬ AdmissibleA T_nowhere.toAtoms I1 W := by
  intro hW
  have h := hW.cons (.member 0 (.d 1)) (by simp [I1])
  rw [fsemA] at h
  obtain ⟨c, -, hc⟩ := h
  simp [T_nowhere, AtomTable.toAtoms, Atoms.ofHolds] at hc

theorem release_F1 :
    semanticAnswerOver F1.denote I1 q0 = .underdetermined ⟨true, true, false⟩ := by
  refine over_yes_no ⟨_, both_mem, W1 true, adm_W1 _, by rw [answer_q0]; rfl⟩
    ⟨_, both_mem, W1 false, adm_W1 _, by rw [answer_q0]; rfl⟩ ?_
  rintro ⟨A, -, W, -, h⟩; exact answer_q0_ne_inap A I1 W h

theorem rule_F1 : semanticAnswerWhere (Rule 0) F1.denote I1 q0 = .determined .yes := by
  have hy : PossibleAnsWhere (Rule 0) F1.denote I1 q0 .yes :=
    ⟨_, both_mem, W1 true, adm_W1 _, fun _ => rfl, by rw [answer_q0]; rfl⟩
  have hn : ¬ PossibleAnsWhere (Rule 0) F1.denote I1 q0 .no := by
    rintro ⟨A, ⟨T, hT, rfl⟩, W, hW, hr, h⟩
    simp only [F1, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl
    · exact nowhere_inadmissible W hW
    · have hp : Placed T_both.toAtoms 0 :=
        ⟨0, Or.inl (by simp [T_both, AtomTable.toAtoms, Atoms.ofHolds])⟩
      rw [answer_q0, hr hp] at h; cases h
  have hi : ¬ PossibleAnsWhere (Rule 0) F1.denote I1 q0 .inapplicable := by
    rintro ⟨A, -, W, -, -, h⟩; exact answer_q0_ne_inap A I1 W h
  unfold semanticAnswerWhere possWhere
  simp only [hy, hn, hi, decide_true, decide_false]
  rfl

/-- **The naive converse fails, proved**: F1 allows "no place" for bearer 0, yet the rule changes
the existence answer. -/
theorem naive_converse_false :
    (∃ A ∈ F1.denote, ¬ Placed A 0) ∧
      semanticAnswerWhere (Rule 0) F1.denote I1 q0 ≠ semanticAnswerOver F1.denote I1 q0 :=
  ⟨F1_allows_nowhere, by rw [rule_F1, release_F1]; simp⟩

end PlacedExists

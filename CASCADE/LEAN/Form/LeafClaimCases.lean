import Form.LeafClaimWitness

/-!
# Form.LeafClaimCases — shared and independent witnesses, forced leaves, universal claims

Every theorem is decided by the exact procedure `Form.LeafClaim.Claim.ask` (or by evaluation in one
given structure) and transferred to the semantic verdict by its correctness theorem.  The presentations
are constructed for the purpose; the domain words are labels, not physical claims.

1. **Shared versus independent witnesses** (`Supply`): "some leaf of the supply run reaches the
   drain and the furnace" is underdetermined, while "some leaf reaches the drain and some leaf
   reaches the furnace" is determined yes, on one presentation.
2. **A forced leaf whose identity is open** (`Forced`): some leaf of a closed whole must reach
   the drain, and for each declared part it is open whether a leaf of that part does.
3. **Universal claims are decided by neither extreme** (`Idle`, `Absent`): both extremes say yes
   while no is possible (an idle leaf), and both say no while yes is possible (a holder present in
   the top may be absent).  The idle leaves and the restricted tops decide them.
4. **The bottom of a presentation that is not resolved misleads** (`Mislead`).
5. **Presupposition failure is not "no"** (`Idle.vacuous_yes_inapplicable`, `Idle.absent_no_inapplicable`).
-/

namespace Form.LeafClaimCases
open Form Form.LeafClaim

/-! ## 1. Shared versus independent witnesses -/

namespace Supply

/-- The supply run `1` (open interior), the drain `2` and the furnace `3` (points).  Evidence: some
leaf of the supply run connects to the drain, and some leaf connects to the furnace. -/
def P : Pres :=
  { refs := [1, 2, 3], parent := [], openI := [1], closedB := [], unsettled := [],
    known := [(1, 2), (1, 3)], possible := [], excluded := [] }

/-- "Some leaf of the supply run reaches the drain and the furnace" (one shared witness). -/
def shared : Claim := .ex 0 1 (.and (.reach (.var 0) (.names [2]) 1) (.reach (.var 0) (.names [3]) 1))

/-- "Some leaf reaches the drain and some leaf reaches the furnace" (independent witnesses). -/
def independent : Claim :=
  .and (.ex 0 1 (.reach (.var 0) (.names [2]) 1)) (.ex 1 1 (.reach (.var 1) (.names [3]) 1))

theorem shared_verdict :
    (PQ.std shared).verdict P = .underdetermined ⟨true, true, false⟩ :=
  (Claim.askStd_eq (by decide : Claim.askStd P shared = _)).symm

theorem independent_verdict : (PQ.std independent).verdict P = .determined .yes :=
  (Claim.askStd_eq (by decide : Claim.askStd P independent = _)).symm

/-- **Shared and independent witnesses have different answer fields on one presentation.** -/
theorem witnesses_separate : (PQ.std shared).verdict P ≠ (PQ.std independent).verdict P := by
  rw [shared_verdict, independent_verdict]; decide

/-- Both claims are positive existential: the separation is not a matter of polarity. -/
theorem both_posEx : shared.PosEx ∧ independent.PosEx := ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩

end Supply

/-! ## 2. A forced leaf whose identity is open -/

namespace Forced

/-- A closed whole `1` (the supply run) with two declared parts `2`, `3` (open interiors) and the
drain `4` (a point).  Evidence: some leaf of the whole connects to the drain. -/
def P : Pres :=
  { refs := [1, 2, 3, 4], parent := [(2, 1), (3, 1)], openI := [2, 3], closedB := [], unsettled := [],
    known := [(1, 4)], possible := [], excluded := [] }

def reaches (x : Nat) : Claim := .ex 0 x (.reach (.var 0) (.names [4]) 1)

/-- "Some leaf of the whole that reaches the drain is a leaf of the part `2`." -/
def reachesWithin : Claim := .ex 0 1 (.and (.reach (.var 0) (.names [4]) 1) (.within 0 2))

/-- **The leaf is forced**: in every completion some leaf of the whole reaches the drain. -/
theorem leaf_forced : (PQ.std (reaches 1)).verdict P = .determined .yes :=
  (Claim.askStd_eq (by decide : Claim.askStd P (reaches 1) = _)).symm

/-- **Its identity is open**: for each declared part, whether a leaf of it reaches the drain is
undetermined, and so is whether the reaching leaf lies in the part `2`. -/
theorem identity_open :
    (PQ.std (reaches 2)).verdict P = .underdetermined ⟨true, true, false⟩ ∧
      (PQ.std (reaches 3)).verdict P = .underdetermined ⟨true, true, false⟩ ∧
      (PQ.std reachesWithin).verdict P = .underdetermined ⟨true, true, false⟩ :=
  ⟨(Claim.askStd_eq (by decide : Claim.askStd P (reaches 2) = _)).symm,
   (Claim.askStd_eq (by decide : Claim.askStd P (reaches 3) = _)).symm,
   (Claim.askStd_eq (by decide : Claim.askStd P reachesWithin = _)).symm⟩

end Forced

/-! ## 3. Universal claims and the extremes -/

namespace Idle

/-- A holder `1` of unsettled existence with an open interior, and the drain `2` (a point); every
connection is in scope. -/
def P : Pres :=
  { refs := [1, 2], parent := [], openI := [1], closedB := [], unsettled := [1],
    known := [], possible := [], excluded := [] }

/-- "Every leaf of `1` reaches the drain." -/
def allReach : Claim := .all 0 1 (.reach (.var 0) (.names [2]) 1)

/-- "Some leaf of `1` reaches the drain." -/
def someReach : Claim := .ex 0 1 (.reach (.var 0) (.names [2]) 1)

theorem top_yes : Claim.holds P P.top Env.empty allReach :=
  (Claim.eval_iff P P.top P.top_edges allReach Env.empty).1 (by decide)

theorem bot_yes : Claim.holds P P.bot Env.empty allReach :=
  (Claim.eval_iff P P.bot P.bot_edges allReach Env.empty).1 (by decide)

theorem bare_verdict : (PQ.presupposing [] allReach).verdict P = .underdetermined ⟨true, true, false⟩ :=
  (Claim.ask_eq (by decide : Claim.ask P [] allReach = _)).symm

/-- **Both extremes say yes, and no is possible**: the claim is not decided by the top and the
bottom.  The completion that says no has an idle leaf of `1`. -/
theorem not_decided_by_extremes :
    Claim.holds P P.top Env.empty allReach ∧ Claim.holds P P.bot Env.empty allReach ∧
      ∃ G, P.Completes G ∧ ¬ Claim.holds P G Env.empty allReach := by
  refine ⟨top_yes, bot_yes, ?_⟩
  have h := ((PQ.verdict_underdetermined P bare_verdict).2.1).1 rfl
  obtain ⟨G, hG, -, hn⟩ := (PQ.possible_no_iff P _).1 h
  exact ⟨G, hG, hn⟩

/-- The idle leaf added to the bottom decides it. -/
theorem idle_decides : Claim.holds P P.bot Env.empty allReach ∧
    ¬ Claim.holds P (P.botWith 1) (idleEnv P 0 1) (.reach (.var 0) (.names [2]) 1) :=
  ⟨bot_yes, fun h => by
    have := (Claim.eval_iff P (P.botWith 1) (botWith_edges 1) _ _).2 h
    revert this; decide⟩

theorem std_verdict : (PQ.std allReach).verdict P = .underdetermined ⟨true, true, true⟩ :=
  (Claim.askStd_eq (by decide : Claim.askStd P allReach = _)).symm

/-- **A vacuous yes is an inapplicable answer.** In the bottom completion the holder `1` has no
leaf: the bare universal claim is true there, and its standard question is inapplicable. -/
theorem vacuous_yes_inapplicable :
    P.Completes P.bot ∧ (¬ ∃ a, leafOf P P.bot some 1 a) ∧
      (PQ.presupposing [] allReach).answer P P.bot some noBase = .yes ∧
      (PQ.std allReach).answer P P.bot some noBase = .inapplicable := by
  have hb : P.Completes P.bot := P.bot_completes (by decide)
  have hn : ¬ ∃ a, leafOf P P.bot some 1 a := by
    intro h
    have := (holds_has P P.bot some noBase 1 Env.empty).2 h
    have := (Claim.eval_iff P P.bot P.bot_edges (PF.has 1) Env.empty).2 this
    revert this; decide
  refine ⟨hb, hn, ?_, ?_⟩
  · rw [PQ.answer_yes_iff]
    exact ⟨trivial, bot_yes⟩
  · rw [PQ.std, presupposing_inapplicable_iff]
    exact ⟨1, by decide, hn⟩

/-- **Absence is not "no".** There, the bare existential claim answers no, and its standard question
is inapplicable. -/
theorem absent_no_inapplicable :
    (PQ.presupposing [] someReach).answer P P.bot some noBase = .no ∧
      (PQ.std someReach).answer P P.bot some noBase = .inapplicable := by
  have hn : ¬ ∃ a, leafOf P P.bot some 1 a := vacuous_yes_inapplicable.2.1
  refine ⟨?_, ?_⟩
  · rw [PQ.answer_no_iff]
    exact ⟨trivial, holds_ex_of_none P P.bot some noBase hn 0 _ Env.empty⟩
  · rw [PQ.std, presupposing_inapplicable_iff]
    exact ⟨1, by decide, hn⟩

end Idle

namespace OneAtATime

/-- Two holders with open interiors: `1` (settled) and `2` (of unsettled existence); the drain `3`. -/
def P : Pres :=
  { refs := [1, 2, 3], parent := [], openI := [1, 2], closedB := [], unsettled := [2],
    known := [], possible := [], excluded := [] }

/-- "Every leaf of `1` reaches the drain, or `2` has a leaf." -/
def claim : Claim := .all 0 1 (.or (.reach (.var 0) (.names [3]) 1) (.ex 1 2 .tt))

/-- **Idle leaves must be added one holder at a time**: the claim can fail, but only in a completion
in which `2` has no leaf — so no structure carrying an idle leaf of every holder witnesses the
failure, while the bottom with one idle leaf of `1` does. -/
theorem idle_one_at_a_time :
    (∃ G, P.Completes G ∧ ¬ Claim.holds P G Env.empty claim) ∧
      (∀ G, P.Completes G → (∃ a, leafOf P G some 2 a) → Claim.holds P G Env.empty claim) ∧
      ¬ Claim.holds P (P.botWith 1) (idleEnv P 0 1) (.or (.reach (.var 0) (.names [3]) 1) (.ex 1 2 .tt)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hv : (PQ.presupposing [] claim).verdict P = .underdetermined ⟨true, true, false⟩ :=
      (Claim.ask_eq (by decide : Claim.ask P [] claim = _)).symm
    obtain ⟨G, hG, -, hn⟩ := (PQ.possible_no_iff P _).1 (((PQ.verdict_underdetermined P hv).2.1).1 rfl)
    exact ⟨G, hG, hn⟩
  · rintro G - ⟨b, hb⟩ a -
    exact Or.inr ⟨b, hb, trivial⟩
  · intro h
    have := (Claim.eval_iff P (P.botWith 1) (botWith_edges 1) _ _).2 h
    revert this; decide

end OneAtATime

namespace Absent

/-- A closed whole `1` with two point parts: `2` (settled) and `3` (of unsettled existence, with a
closed boundary and no declaration authorizing a crossing); the drain `4` (a point). -/
def P : Pres :=
  { refs := [1, 2, 3, 4], parent := [(2, 1), (3, 1)], openI := [], closedB := [3], unsettled := [3],
    known := [], possible := [], excluded := [] }

/-- "Every leaf of the whole reaches the drain." -/
def allReach : Claim := .all 0 1 (.reach (.var 0) (.names [4]) 1)

theorem verdict : (PQ.std allReach).verdict P = .underdetermined ⟨true, true, false⟩ :=
  (Claim.askStd_eq (by decide : Claim.askStd P allReach = _)).symm

/-- **Both extremes say no, and yes is possible**: in the top the part `3` is present and cannot reach
the drain; in the bottom nothing reaches it; a completion without `3` in which `2` reaches the drain
says yes. -/
theorem not_decided_by_extremes :
    ¬ Claim.holds P P.top Env.empty allReach ∧ ¬ Claim.holds P P.bot Env.empty allReach ∧
      ∃ G, P.Completes G ∧ Claim.holds P G Env.empty allReach := by
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have := (Claim.eval_iff P P.top P.top_edges allReach Env.empty).2 h
    revert this; decide
  · have := (Claim.eval_iff P P.bot P.bot_edges allReach Env.empty).2 h
    revert this; decide
  · have h := ((PQ.verdict_underdetermined P verdict).1).1 rfl
    obtain ⟨G, hG, -, hy⟩ := (PQ.possible_yes_iff P _).1 h
    exact ⟨G, hG, hy⟩

/-- **The restricted tops decide it**: the top restricted to the holders `2` and `4` is a completion
in which the claim holds. -/
theorem restricted_top_decides :
    P.Completes (P.topOn [2, 4]) ∧ Claim.holds P (P.topOn [2, 4]) Env.empty allReach :=
  ⟨(P.completesB_iff _).1 (by decide),
   (Claim.eval_iff P _ (topOn_edges P [2, 4]) allReach Env.empty).1 (by decide)⟩

/-- The largest self-consistent set of holders drops the part `3`, which cannot reach the drain. -/
theorem largest_eq : largest P 0 1 (.reach (.var 0) (.names [4]) 1) = [2, 4] := by decide

end Absent

/-! ## 4. The bottom of a presentation that is not resolved -/

namespace Mislead

/-- A closed whole `1` whose only declared part is the point `2`; the drain `3` (a point).  Evidence:
some leaf of the whole connects to the drain — at whole level, so the presentation is not
resolved. -/
def P : Pres :=
  { refs := [1, 2, 3], parent := [(2, 1)], openI := [], closedB := [], unsettled := [],
    known := [(1, 3)], possible := [], excluded := [] }

/-- "Some leaf of the part `2` reaches the drain." -/
def partReaches : Claim := .ex 0 2 (.reach (.var 0) (.names [3]) 1)

/-- **The unresolved bottom misleads**: the claim fails in the bottom structure, yet it holds in every
completion — the known connection can only be realized from the part. -/
theorem bottom_misleads :
    P.resolved = false ∧ ¬ Claim.holds P P.bot Env.empty partReaches ∧
      ∀ G, P.Completes G → Claim.holds P G Env.empty partReaches := by
  have hv : (PQ.std partReaches).verdict P = .determined .yes :=
    (Claim.askStd_eq (by decide : Claim.askStd P partReaches = _)).symm
  obtain ⟨-, hall⟩ := (PQ.verdict_determined_iff P _ _).1 hv
  refine ⟨by decide, fun h => ?_, fun G hG => ?_⟩
  · have := (Claim.eval_iff P P.bot P.bot_edges partReaches Env.empty).2 h
    revert this; decide
  · have := hall G hG
    rw [PQ.answer_yes_iff] at this
    exact this.2

/-- A negated claim is outside the procedure's classes and is refused, not answered. -/
theorem negation_refused :
    Claim.askStd P (.not partReaches) = .unsupported (.unsupportedQuestion
      "the body is neither positive existential nor a universal claim over a positive existential matrix") := by
  decide

end Mislead

end Form.LeafClaimCases

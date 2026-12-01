import Cascade.Language.Table
import Cascade.Support

/-!
# Cascade.Language.Explain — what a verdict over a listed family rests on

The relational listed procedure (`Listed.verdict`) returns the verdict of a question over the listed
tables that satisfy every constraint.  `Listed.explain` returns, with no further semantic search, what
that verdict rests on, in the form `Cascade.Support` proves appropriate for each verdict:

* *no admissible situation* — a **conflict**: a set of constraints that no listed table satisfies, from
  which no constraint can be dropped;
* *determined `a`* — a **support**: a set of constraints under which every listed table answers `a`, from
  which no constraint can be dropped, together with a **witness**: a listed table satisfying every
  constraint and answering `a`.  The witness certifies that the support does not determine `a` through
  emptiness (`Cascade.Support.determined_of_support`);
* *underdetermined* — a **witness for every possible answer** (a listed table satisfying every
  constraint and giving it), and a **support of the exclusion of the other answers**: a set of
  constraints under which every listed table answers one of the witnessed answers, from which no
  constraint can be dropped.  Possibility rests on witnesses, never on premises; what is excluded rests
  on premises.  The witnessed answers are exactly the possible ones, so the explanation fixes the
  verdict.

`explain_sound` states and proves each clause.  A support is one minimal premise set among possibly
several (`Cascade.Support.Alternatives.alternatives`); a constraint outside it may lie in another.

*Cost* (by inspection of the procedure; there is no counted twin).  One pass over the tables to find
the admitted ones and the witnesses; for a support or a conflict, the deletion filter
(`Cascade.Support.shrink`) runs one exclusion test per constraint (`Cascade.Support.shrinkC_snd`), each
testing every table against the selected constraints.
-/

namespace Cascade.Language
open Cascade.Support

variable {σ : Signature}

namespace Listed

/-- Constraint `i` as a premise on tables; an index outside the list imposes nothing. -/
def premise (L : Listed σ) (i : ℕ) (T : Table σ) : Bool :=
  match L.constraints[i]? with
  | some c => c.eval T Assign.empty
  | none => true

/-- A table satisfies the constraints selected by the indices `S`. -/
def admitsAt (L : Listed σ) (S : List ℕ) (T : Table σ) : Bool := S.all fun i => L.premise i T

theorem admitsAt_range (L : Listed σ) (T : Table σ) :
    L.admitsAt (List.range L.constraints.length) T = T.admits L.constraints := by
  rw [Bool.eq_iff_iff, admitsAt, Table.admits, List.all_eq_true, List.all_eq_true]
  constructor
  · intro h c hc
    obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hc
    have := h i (List.mem_range.2 hi)
    simp only [premise, List.getElem?_eq_getElem hi] at this
    rw [← hci]; exact this
  · intro h i hi
    have hi' := List.mem_range.1 hi
    simp only [premise, List.getElem?_eq_getElem hi']
    exact h _ (List.getElem_mem hi')

/-- The exclusion test of `Cascade.Support` over the listed tables, with the constraints as premises. -/
def excludes (L : Listed σ) (q : Question σ) (X : Cascade.Ans → Bool) (S : List ℕ) : Bool :=
  excludesB L.tables L.premise (fun T => T.answer q) X S

theorem excludes_iff (L : Listed σ) (q : Question σ) (X : Cascade.Ans → Bool) (S : List ℕ) :
    L.excludes q X S = true ↔ ∀ T ∈ L.tables, L.admitsAt S T = true → X (T.answer q) = false := by
  simp only [excludes, excludesB, admitsAt, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h T hT hS
    rcases h T hT with h1 | h1
    · rw [List.all_eq_true.2 hS] at h1; exact absurd h1 (by decide)
    · exact h1
  · intro h T hT
    by_cases hS : (S.all fun i => L.premise i T) = true
    · exact Or.inr (h T hT (List.all_eq_true.1 hS))
    · exact Or.inl (by simpa using hS)

/-- What the verdict rests on. -/
inductive Explanation (σ : Signature) where
  /-- no listed table satisfies the constraints: a minimal conflicting set of constraint indices -/
  | noAdmissible (conflict : List ℕ)
  /-- determined: the answer, a minimal supporting set of constraint indices, and an admitted witness -/
  | determined (a : Cascade.Ans) (support : List ℕ) (witness : Table σ)
  /-- underdetermined: an admitted witness for each possible answer, and a minimal set of constraint
  indices excluding every other answer -/
  | underdetermined (witnesses : List (Cascade.Ans × Table σ)) (support : List ℕ)

/-- The first table of a list giving the answer `b`, if any, paired with `b`. -/
def witnessOf (adm : List (Table σ)) (q : Question σ) (b : Cascade.Ans) : List (Cascade.Ans × Table σ) :=
  match adm.find? (fun T => T.answer q == b) with
  | some W => [(b, W)]
  | none => []

/-- One witness for each answer some table of the list gives. -/
def witnesses (adm : List (Table σ)) (q : Question σ) : List (Cascade.Ans × Table σ) :=
  witnessOf adm q .yes ++ witnessOf adm q .no ++ witnessOf adm q .inapplicable

theorem mem_witnessOf {adm : List (Table σ)} {q : Question σ} {b b' : Cascade.Ans} {W : Table σ}
    (h : (b', W) ∈ witnessOf adm q b) : W ∈ adm ∧ W.answer q = b' := by
  unfold witnessOf at h
  split at h
  · rename_i W' hf
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
  · simp at h

theorem mem_witnesses {adm : List (Table σ)} {q : Question σ} {b : Cascade.Ans} {W : Table σ}
    (h : (b, W) ∈ witnesses adm q) : W ∈ adm ∧ W.answer q = b := by
  simp only [witnesses, List.mem_append] at h
  rcases h with (h | h) | h <;> exact mem_witnessOf h

theorem witnessOf_self {adm : List (Table σ)} {q : Question σ} {U : Table σ} (hU : U ∈ adm) :
    ∃ W, (U.answer q, W) ∈ witnessOf adm q (U.answer q) := by
  unfold witnessOf
  split
  · rename_i W _; exact ⟨W, List.mem_singleton_self _⟩
  · rename_i hn
    have := List.find?_eq_none.1 hn U hU
    simp at this

theorem witnessed {adm : List (Table σ)} {q : Question σ} {U : Table σ} (hU : U ∈ adm) :
    ∃ W, (U.answer q, W) ∈ witnesses adm q := by
  obtain ⟨W, hW⟩ := witnessOf_self (q := q) hU
  refine ⟨W, ?_⟩
  simp only [witnesses, List.mem_append]
  cases h : U.answer q <;> rw [h] at hW
  · exact Or.inl (Or.inl hW)
  · exact Or.inl (Or.inr hW)
  · exact Or.inr hW

theorem any_witness_iff (ws : List (Cascade.Ans × Table σ)) (b : Cascade.Ans) :
    (ws.any fun w => w.1 == b) = true ↔ ∃ W, (b, W) ∈ ws := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨b', W⟩, hm, he⟩
    simp only [beq_iff_eq] at he; subst he; exact ⟨W, hm⟩
  · rintro ⟨W, hm⟩; exact ⟨(b, W), hm, by simp⟩

/-- **Explain a listed verdict.** -/
def explain (L : Listed σ) (q : Question σ) : Explanation σ :=
  match L.tables.filter (fun T => T.admits L.constraints) with
  | [] => .noAdmissible (shrink (L.excludes q fun _ => true) [] (List.range L.constraints.length))
  | T :: rest =>
    match rest.find? (fun T' => T'.answer q != T.answer q) with
    | some _ =>
      .underdetermined (witnesses (T :: rest) q)
        (shrink (L.excludes q fun b => !((witnesses (T :: rest) q).any fun w => w.1 == b)) []
          (List.range L.constraints.length))
    | none => .determined (T.answer q)
        (shrink (L.excludes q fun b => b != T.answer q) [] (List.range L.constraints.length)) T

/-- What each explanation asserts. -/
def Explanation.Sound (L : Listed σ) (q : Question σ) : Explanation σ → Prop
  | .noAdmissible c =>
      L.verdict q = .noAdmissible ∧ (∀ i ∈ c, i < L.constraints.length) ∧
        (∀ T ∈ L.tables, L.admitsAt c T = false) ∧
        ∀ i ∈ c, ∃ T ∈ L.tables, L.admitsAt (c.filter (· ≠ i)) T = true
  | .determined a S W =>
      L.verdict q = .determined a ∧ W ∈ L.tables ∧ W.admits L.constraints = true ∧ W.answer q = a ∧
        (∀ i ∈ S, i < L.constraints.length) ∧
        (∀ T ∈ L.tables, L.admitsAt S T = true → T.answer q = a) ∧
        ∀ i ∈ S, ∃ T ∈ L.tables, L.admitsAt (S.filter (· ≠ i)) T = true ∧ T.answer q ≠ a
  | .underdetermined ws S =>
      (∃ p, L.verdict q = .underdetermined p) ∧
        (∀ b W, (b, W) ∈ ws → W ∈ L.tables ∧ W.admits L.constraints = true ∧ W.answer q = b) ∧
        (∀ T ∈ L.tables, T.admits L.constraints = true → ∃ W, (T.answer q, W) ∈ ws) ∧
        (∀ i ∈ S, i < L.constraints.length) ∧
        (∀ T ∈ L.tables, L.admitsAt S T = true → ∃ W, (T.answer q, W) ∈ ws) ∧
        ∀ i ∈ S, ∃ T ∈ L.tables, L.admitsAt (S.filter (· ≠ i)) T = true ∧ ∀ W, (T.answer q, W) ∉ ws

private theorem possOf_has' (ts : List (Table σ)) (cs : List (Formula σ)) (q : Question σ)
    (a : Cascade.Ans) :
    (possOf ts cs q).has a = true ↔ ∃ T ∈ ts, T.admits cs = true ∧ T.answer q = a := by
  have key : (possOf ts cs q).has a = ts.any (fun T => T.admits cs && T.answer q == a) := by
    cases a <;> rfl
  rw [key, List.any_eq_true]
  simp only [Bool.and_eq_true, beq_iff_eq]

theorem excludes_mono (L : Listed σ) (q : Question σ) (X : Cascade.Ans → Bool) :
    Mono (L.excludes q X) := excludesB_mono _ _ _ _

/-- **Every explanation is sound.** -/
theorem explain_sound (L : Listed σ) (q : Question σ) : (L.explain q).Sound L q := by
  have hrange : ∀ i ∈ List.range L.constraints.length, i < L.constraints.length :=
    fun i hi => List.mem_range.1 hi
  unfold explain
  split
  · -- no admitted table
    rename_i hnil
    have hno : ∀ T ∈ L.tables, T.admits L.constraints = false := by
      intro T hT
      by_contra h
      have : T ∈ L.tables.filter (fun T => T.admits L.constraints) :=
        List.mem_filter.2 ⟨hT, by simpa using h⟩
      rw [hnil] at this; exact absurd this List.not_mem_nil
    have hall : L.excludes q (fun _ => true) (List.range L.constraints.length) = true := by
      rw [excludes_iff]; intro T hT hS
      rw [admitsAt_range, hno T hT] at hS; exact absurd hS (by decide)
    obtain ⟨hs, hsub⟩ := shrink_sound (L.excludes_mono q _) hall
    refine ⟨?_, fun i hi => hrange i (hsub i hi), fun T hT => ?_, fun i hi => ?_⟩
    · have hnone : ∀ a, (possOf L.tables L.constraints q).has a = false := by
        intro a
        rw [← Bool.not_eq_true]; intro h
        obtain ⟨T, hT, ha, -⟩ := (possOf_has' _ _ _ _).1 h
        rw [hno T hT] at ha; exact absurd ha (by decide)
      unfold Listed.verdict
      rw [Cascade.Verdict.ofPoss_noAdmissible_iff]
      exact ⟨hnone .yes, hnone .no, hnone .inapplicable⟩
    · have := (excludes_iff L q _ _).1 hs T hT
      by_contra h; exact absurd (this (by simpa using h)) (by decide)
    · have hmin := shrink_minimal (L.excludes_mono q _) hall i hi
      rw [← Bool.not_eq_true, excludes_iff] at hmin
      by_contra hc
      apply hmin
      intro T hT hS
      exact absurd hS (by simpa using fun h => hc ⟨T, hT, h⟩)
  · rename_i T rest hcons
    have hTadm : T ∈ L.tables ∧ T.admits L.constraints = true := by
      have : T ∈ L.tables.filter (fun T => T.admits L.constraints) := by rw [hcons]; exact List.mem_cons_self ..
      exact ⟨(List.mem_filter.1 this).1, by simpa using (List.mem_filter.1 this).2⟩
    have hrest : ∀ T' ∈ rest, T' ∈ L.tables ∧ T'.admits L.constraints = true := by
      intro T' hT'
      have : T' ∈ L.tables.filter (fun T => T.admits L.constraints) := by
        rw [hcons]; exact List.mem_cons_of_mem _ hT'
      exact ⟨(List.mem_filter.1 this).1, by simpa using (List.mem_filter.1 this).2⟩
    have hadm : ∀ U ∈ L.tables, U.admits L.constraints = true → U = T ∨ U ∈ rest := by
      intro U hU ha
      have : U ∈ L.tables.filter (fun T => T.admits L.constraints) := List.mem_filter.2 ⟨hU, by simpa using ha⟩
      rw [hcons] at this; exact List.mem_cons.1 this
    split
    · -- a witness for each possible answer, and a support of the exclusion of the others
      rename_i T' hfind
      have hT'mem := List.mem_of_find?_eq_some hfind
      have hT'ne := List.find?_some hfind
      have hne : T.answer q ≠ T'.answer q := by
        intro h; rw [h] at hT'ne; simp at hT'ne
      have hconsAdm : ∀ U ∈ T :: rest, U ∈ L.tables ∧ U.admits L.constraints = true := by
        intro U hU
        rcases List.mem_cons.1 hU with rfl | hUr
        · exact hTadm
        · exact hrest U hUr
      have hwit : ∀ U ∈ L.tables, U.admits L.constraints = true →
          ∃ W, (U.answer q, W) ∈ witnesses (T :: rest) q := by
        intro U hU ha
        have : U ∈ T :: rest := by
          rcases hadm U hU ha with rfl | hUr
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ hUr
        exact witnessed this
      have hall : L.excludes q (fun b => !((witnesses (T :: rest) q).any fun w => w.1 == b))
          (List.range L.constraints.length) = true := by
        rw [excludes_iff]; intro U hU hS
        rw [admitsAt_range] at hS
        simpa using (any_witness_iff _ _).2 (hwit U hU hS)
      obtain ⟨hs, hsub⟩ := shrink_sound (L.excludes_mono q _) hall
      refine ⟨?_, fun b W hm => ?_, hwit, fun i hi => hrange i (hsub i hi), fun U hU hS => ?_,
        fun i hi => ?_⟩
      rotate_left
      · obtain ⟨h1, h2⟩ := mem_witnesses hm
        exact ⟨(hconsAdm W h1).1, (hconsAdm W h1).2, h2⟩
      · have := (excludes_iff L q _ _).1 hs U hU hS
        exact (any_witness_iff _ _).1 (by simpa using this)
      · have hmin := shrink_minimal (L.excludes_mono q _) hall i hi
        rw [← Bool.not_eq_true, excludes_iff] at hmin
        by_contra hc
        apply hmin
        intro U hU hS
        have : ∃ W, (U.answer q, W) ∈ witnesses (T :: rest) q := by
          by_contra hn
          exact hc ⟨U, hU, hS, fun W hW => hn ⟨W, hW⟩⟩
        simpa using (any_witness_iff _ _).2 this
      unfold Listed.verdict
      cases hv : Cascade.Verdict.ofPoss (possOf L.tables L.constraints q) with
      | noAdmissible =>
        rw [Cascade.Verdict.ofPoss_noAdmissible_iff] at hv
        have h1 : (possOf L.tables L.constraints q).has (T.answer q) = true :=
          (possOf_has' _ _ _ _).2 ⟨T, hTadm.1, hTadm.2, rfl⟩
        revert h1; cases T.answer q <;> simp [Cascade.Poss.has, hv.1, hv.2.1, hv.2.2]
      | determined a =>
        rw [Cascade.Verdict.ofPoss_determined_iff] at hv
        have h1 := (hv (T.answer q)).1 ((possOf_has' _ _ _ _).2 ⟨T, hTadm.1, hTadm.2, rfl⟩)
        have h2 := (hv (T'.answer q)).1
          ((possOf_has' _ _ _ _).2 ⟨T', (hrest T' hT'mem).1, (hrest T' hT'mem).2, rfl⟩)
        exact absurd (h1.trans h2.symm) hne
      | underdetermined p => exact ⟨p, rfl⟩
    · -- determined
      rename_i hfind
      have hsame : ∀ U ∈ L.tables, U.admits L.constraints = true → U.answer q = T.answer q := by
        intro U hU ha
        rcases hadm U hU ha with rfl | hUr
        · rfl
        · have := List.find?_eq_none.1 hfind U hUr
          simpa using this
      have hall : L.excludes q (fun b => b != T.answer q) (List.range L.constraints.length) = true := by
        rw [excludes_iff]; intro U hU hS
        rw [admitsAt_range] at hS
        simp [hsame U hU hS]
      obtain ⟨hs, hsub⟩ := shrink_sound (L.excludes_mono q _) hall
      refine ⟨?_, hTadm.1, hTadm.2, rfl, fun i hi => hrange i (hsub i hi), fun U hU hS => ?_,
        fun i hi => ?_⟩
      · unfold Listed.verdict
        rw [Cascade.Verdict.ofPoss_determined_iff]
        intro b
        rw [possOf_has']
        constructor
        · rintro ⟨U, hU, ha, rfl⟩; exact hsame U hU ha
        · rintro rfl; exact ⟨T, hTadm.1, hTadm.2, rfl⟩
      · have := (excludes_iff L q _ _).1 hs U hU hS
        simpa using this
      · have hmin := shrink_minimal (L.excludes_mono q _) hall i hi
        rw [← Bool.not_eq_true, excludes_iff] at hmin
        by_contra hc
        apply hmin
        intro U hU hS
        have : ¬ U.answer q ≠ T.answer q := fun h => hc ⟨U, hU, hS, h⟩
        simpa using this

end Listed

end Cascade.Language

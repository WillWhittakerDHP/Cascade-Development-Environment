import Cascade.Inquire
import Mathlib.Data.Set.Card

/-!
# The objective of the ranking of observations, and its optimality

`Inquiry.inspect` ranks the schemas of a catalogue whose slices were all computed and some outcome of which excludes a
possible answer.  Its objective is the greatest number of answers an outcome leaves possible (`worst_le_iff`, for a
sound solver on a `Ready` input), and the first schema ranked attains the least value among the ranked ones
(`ranking_optimal`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Schema.Ranking

open _root_.Inquiry

theorem ranking_optimal {I : Input} {q : Question} {cat : List Obs} {focus : List ℕ} {p : AskPolicy}
    {x : String × ℕ} {l : List (String × ℕ)} (h : (inquire I q cat focus p).ranking = x :: l) :
    (∃ r ∈ (inquire I q cat focus p).schemas, ∃ A, r.analysis = some A ∧ A.allComputed = true ∧ A.someSplit = true ∧
      x = (r.name, A.worst)) ∧
    ∀ r ∈ (inquire I q cat focus p).schemas, ∀ A, r.analysis = some A → A.allComputed = true → A.someSplit = true →
      x.2 ≤ A.worst := by
  have e : (inquire I q cat focus p).ranking = rank (inquire I q cat focus p).schemas := by
    unfold inquire inspect inspectPolar
    split <;> [split <;> simp [rank]; simp [rank]]
  rw [e] at h
  generalize (inquire I q cat focus p).schemas = rs at h ⊢
  have mem : ∀ y : String × ℕ, y ∈ x :: l ↔ ∃ r ∈ rs, ∃ A, r.analysis = some A ∧ A.allComputed = true ∧
      A.someSplit = true ∧ y = (r.name, A.worst) := by
    intro y
    rw [← h, rank, List.mem_mergeSort, List.mem_filterMap]
    refine exists_congr fun r => and_congr_right fun _ => ?_
    cases r.analysis with
    | none => simp
    | some A => simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, Option.some.injEq, exists_eq_left',
        and_assoc, eq_comm (a := y)]
  have hs : (x :: l).Pairwise fun a b => a.2 ≤ b.2 := by
    rw [← h]
    exact (List.pairwise_mergeSort (fun a b c => by simpa using le_trans)
      (fun a b => by simpa using le_total _ _) _).imp
      (by simp)
  refine ⟨(mem x).1 (by simp), fun r hr A h1 h2 h3 => ?_⟩
  rcases List.mem_cons.1 ((mem _).2 ⟨r, hr, A, h1, h2, h3, rfl⟩) with e | hl
  · exact (congrArg Prod.snd e).ge
  · exact (List.pairwise_cons.1 hs).1 _ hl

theorem card_eq_ncard (p : Poss) : p.card = {a | p.has a = true}.ncard := by
  have : {a | p.has a = true} = ↑(([Ans.yes, .no, .inapplicable].filter p.has).toFinset) := by
    ext a; cases a <;> simp
  rw [this, Set.ncard_coe_finset]
  rcases p with ⟨_ | _, _ | _, _ | _⟩ <;> rfl

theorem worst_le_iff {σ : Solver} (hσ : σ.Sound) {I : Input} {q : Question} {m : Obs} (hr : Ready I q m)
    {b : Option ℕ} {base : Poss} (hall : (analyzeObs σ I q m b base).allComputed = true) (k : ℕ) :
    (analyzeObs σ I q m b base).worst ≤ k ↔ ∀ o, {a | Field I q m a o}.ncard ≤ k := by
  have fold : ∀ (l : List ℕ) (i : ℕ), l.foldl max i ≤ k ↔ i ≤ k ∧ ∀ x ∈ l, x ≤ k := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => intro i; simp [ih, and_assoc]
  have key : ∀ o < m.outs.length, (outPoss (σ (cond I (m.out o)) q b)).card = {a | Field I q m a o}.ncard :=
      fun o ho => by
    rw [card_eq_ncard]; congr 1; ext a; exact slices_poss hσ hr hall ho a
  show ((slices σ I q m b).map _).foldl max 0 ≤ k ↔ _
  simp only [fold, zero_le, true_and, slices, List.map_map, List.forall_mem_map, List.mem_range, Function.comp_def]
  refine ⟨fun h o => ?_, fun h o ho => key o ho ▸ h o⟩
  by_cases ho : o < m.outs.length
  · exact key o ho ▸ h o ho
  · rw [show {a | Field I q m a o} = ∅ from Set.eq_empty_of_forall_notMem fun a ⟨_, _, _, h, _⟩ => ho h]
    simp

end Cascade.Inquiry.Schema.Ranking

import Inquiry.Revision

/-!
# Inquiry.Issue — a question as a finite family of alternatives

An `Issue` is a finite list of alternatives (formulas). Alternative `k` is *possible* if some
admissible interpretation satisfies it. Alternatives need **not** partition the family (they may
overlap or fail to cover). (This finite, syntactic notion is distinct from
`Inquiry.Resolution.Issue`, the set of information states that resolve a question.) A polar question
embeds as the three-cell partition `[presup ∧ body, presup ∧ ¬body, ¬presup]`: the cells are
exclusive and exhaustive in every interpretation (`polarIssue_partition`), and cell `k` is possible
exactly when the answer with code `k` is a possible answer (`polarIssue_possible_iff`), so the
verdict's possible-answer set is recovered exactly. A `which` question's per-description statuses
are an issue with `nDesc` overlapping alternatives.

No additional syntax is needed to compute an issue: alternative `k` is possible iff `yes` is a
possible answer of the polar question `⟨tt, alt_k⟩` (`issue_alt_possible_iff`), which the core
procedure computes. What the issue view adds over `Poss` is a *name* for answer classes beyond
three; what it does not represent is the joint co-occurrence of overlapping alternatives (see
`Inquiry.Examples.which_marginals_lose_joint`).
-/

namespace Inquiry
open Cascade

structure Issue where
  alts : List Fml
  deriving Repr, Inhabited

def Issue.Possible (I : Input) (iss : Issue) (k : Nat) : Prop :=
  ∃ W, Admissible I W ∧ k < iss.alts.length ∧ fsem I W I.laws [] (iss.alts.getD k .ff)

def polarIssue (q : Question) : Issue :=
  ⟨[.and q.presup q.body, .and q.presup (.not q.body), .not q.presup]⟩

theorem polarIssue_possible_iff (I : Input) (q : Question) (a : Ans) :
    (polarIssue q).Possible I a.code ↔ PossibleAns I q a := by
  unfold Issue.Possible PossibleAns
  refine exists_congr fun W => and_congr_right fun _ => ?_
  unfold answerOf
  cases a <;>
    simp only [polarIssue, Ans.code, List.length_cons, List.length_nil, List.getD_cons_zero,
      List.getD_cons_succ, Nat.zero_lt_succ, Nat.one_lt_succ_succ, Nat.lt_succ_self, true_and] <;>
    (rw [fsem]; try rw [fsem]) <;>
    by_cases h1 : fsem I W I.laws [] q.presup <;> by_cases h2 : fsem I W I.laws [] q.body <;>
    simp [h1, h2]

/-- The three polar cells are pairwise exclusive and exhaustive in every interpretation. -/
theorem polarIssue_partition (I : Input) (q : Question) (W : World) :
    ∃! k, k < 3 ∧ fsem I W I.laws [] ((polarIssue q).alts.getD k .ff) := by
  by_cases h1 : fsem I W I.laws [] q.presup <;> by_cases h2 : fsem I W I.laws [] q.body
  · refine ⟨0, ⟨by decide, ?_⟩, ?_⟩
    · show fsem I W I.laws [] (.and q.presup q.body); rw [fsem]; exact ⟨h1, h2⟩
    · rintro k ⟨hk, hs⟩
      interval_cases k <;> simp only [polarIssue, List.getD_cons_zero, List.getD_cons_succ] at hs <;>
        rw [fsem] at hs <;> (try rw [fsem] at hs) <;> tauto
  · refine ⟨1, ⟨by decide, ?_⟩, ?_⟩
    · show fsem I W I.laws [] (.and q.presup (.not q.body)); rw [fsem, fsem]; exact ⟨h1, h2⟩
    · rintro k ⟨hk, hs⟩
      interval_cases k <;> simp only [polarIssue, List.getD_cons_zero, List.getD_cons_succ] at hs <;>
        rw [fsem] at hs <;> (try rw [fsem] at hs) <;> tauto
  · refine ⟨2, ⟨by decide, ?_⟩, ?_⟩
    · show fsem I W I.laws [] (.not q.presup); rw [fsem]; exact h1
    · rintro k ⟨hk, hs⟩
      interval_cases k <;> simp only [polarIssue, List.getD_cons_zero, List.getD_cons_succ] at hs <;>
        rw [fsem] at hs <;> (try rw [fsem] at hs) <;> tauto
  · refine ⟨2, ⟨by decide, ?_⟩, ?_⟩
    · show fsem I W I.laws [] (.not q.presup); rw [fsem]; exact h1
    · rintro k ⟨hk, hs⟩
      interval_cases k <;> simp only [polarIssue, List.getD_cons_zero, List.getD_cons_succ] at hs <;>
        rw [fsem] at hs <;> (try rw [fsem] at hs) <;> tauto

/-- Each alternative's possibility is a polar question on the same input. -/
theorem issue_alt_possible_iff (I : Input) (iss : Issue) {k : Nat} (hk : k < iss.alts.length) :
    iss.Possible I k ↔ PossibleAns I ⟨.tt, iss.alts.getD k .ff⟩ .yes := by
  unfold Issue.Possible PossibleAns answerOf
  refine exists_congr fun W => and_congr_right fun _ => ?_
  have ht : fsem I W I.laws [] .tt := by rw [fsem]; trivial
  simp only [ht, if_true]
  constructor
  · rintro ⟨_, h⟩; simp only [List.getD_eq_getElem?_getD] at h; simp [h]
  · intro h; split at h
    · rename_i h'; exact ⟨hk, h'⟩
    · cases h

end Inquiry

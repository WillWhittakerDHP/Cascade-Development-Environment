import Cascade.DescriptionCount
import CascadeMemory.Answer.Setting.WhichScope
import Mathlib.Data.List.Sublists

/-!
# Counting with the relevance closure

"Exactly `k` descriptions satisfy `φ`" is a polar question about the input with one appended law (`exactlyQ`), so the
relevance closure answers it.  On an input whose containment is acyclic and whose constraints call only laws that it
has, a verdict allows *yes* exactly when `k` is a possible count (`closure_count_sound`).  Verdicts for every `k` up to
the number of descriptions together give the exact answer: the increasing list of the possible counts, or *no
admissible interpretation* (`closure_counts_exact`).
-/

set_option autoImplicit false

namespace Cascade.DescriptionCount

open Cascade _root_.Inquiry

/-- "Exactly `k` descriptions satisfy the appended law": some set of `k` descriptions is the answer set. -/
def exactlyQ (I : Input) (k : ℕ) : Question :=
  ⟨.tt, (((List.range I.nDesc).sublistsLen k).map (exactBody I)).foldr .or .ff⟩

theorem fsem_exactlyQ (I : Input) (φ : Fml) (k : ℕ) (W : World) :
    fsem (withWhich I .tt φ) W (withWhich I .tt φ).laws [] (exactlyQ I k).body ↔ countOf I φ W = k := by
  classical
  have hor (J : Input) (l : List Fml) : fsem J W J.laws [] (l.foldr .or .ff) ↔ ∃ ψ ∈ l, fsem J W J.laws [] ψ := by
    induction l with
    | nil => simp [fsem]
    | cons ψ l ih => simp [fsem, ih]
  simp only [exactlyQ, hor, List.mem_map, exists_exists_and_eq_and, fsem_exactBody, List.mem_sublistsLen]
  have e (x : ℕ) (hx : x < I.nDesc) : WhichHolds I .tt φ W x ↔ decide (fsem I W I.laws [x] φ) = true := by
    simp [whichHolds_tt_iff, hx]
  constructor
  · rintro ⟨S, ⟨hS, rfl⟩, h⟩
    exact (length_of_char hS _ fun x hx => (h x hx).trans (e x hx)).symm
  · rintro rfl
    exact ⟨_, ⟨List.filter_sublist, rfl⟩, fun x hx => by simp [e x hx, hx]⟩

theorem closure_count_sound {I : Input} (hac : I.org.H.acyclicCheck = true)
    (hc : ∀ c ∈ I.constraints, lawsBelow I.laws.length c = true) {φ : Fml} {k : ℕ} {b : Option ℕ} {v : Verdict}
    (h : closureRun (withWhich I .tt φ) (exactlyQ I k) b = .verdict v) :
    v.poss.has .yes = true ↔ PossibleCount I φ k := by
  rw [closureRun_sound (withWhich I .tt φ) _ b hac h, semanticAnswer_poss_has]
  refine exists_congr fun W => and_congr
    (Cascade.Inquiry.Revision.admissible_appendLaws_of_lawsBelow I [whichLaw .tt φ] hc W) ?_
  rw [← fsem_exactlyQ I φ k W, answerOf, if_pos (by simp [exactlyQ, fsem])]
  split <;> simp_all

theorem closure_counts_exact {I : Input} (hac : I.org.H.acyclicCheck = true)
    (hc : ∀ c ∈ I.constraints, lawsBelow I.laws.length c = true) {φ : Fml} {b : Option ℕ} {v : ℕ → Verdict}
    (h : ∀ k ≤ I.nDesc, closureRun (withWhich I .tt φ) (exactlyQ I k) b = .verdict (v k)) :
    let ks := canon I.nDesc fun k => (v k).poss.has .yes
    Exact ⟨I, φ⟩ (if ks.isEmpty then .noAdmissible else .possible ks) := by
  intro ks
  have hm (k : ℕ) : PossibleCount I φ k ↔ k ∈ ks := by
    simp only [ks, canon, List.mem_filter, List.mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨W, hW, rfl⟩
      exact ⟨countOf_le _ _ _, (closure_count_sound hac hc (h _ (countOf_le _ _ _))).2 ⟨W, hW, rfl⟩⟩
    · exact fun ⟨h1, h2⟩ => (closure_count_sound hac hc (h k h1)).1 h2
  split_ifs with he
  · rintro ⟨W, hW⟩
    simpa [List.isEmpty_iff.1 he] using (hm _).1 ⟨W, hW, rfl⟩
  · obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil ks (by simpa using he)
    obtain ⟨W, hW, -⟩ := (hm k).2 hk
    exact ⟨⟨W, hW⟩, hm, canon_pairwise _ _, fun _ hk => canon_le hk⟩

end Cascade.DescriptionCount

import CascadeMemory.Inquiry.Revision.Acts

/-!
# Future equivalence under edits, changes of reading and recorded answers

A conclusion depends on how the question is read and on which entries stand.  Entries may be withdrawn and added, the
question may be read differently, and answers are given and stay on record with their reading and their entries.  Two
states are future-equivalent, for additions from `B`, exactly when they agree on the standing entries `E`, the present
reading, the answers given, and the conclusion for every reading and every subset of `E ∪ B` (`fut_demands_iff`).

Two states can be future-equivalent for withdrawals alone and for changes of reading alone, and not for both together
(`edits_and_readings_not_joint`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.JointDemands

open Withdrawal.Ledgers.EntryLedger (runOps Fut le_fut)

variable {Tok J O : Type}

/-- `table j E` is the conclusion from the entries `E` when the question is read as `j`. -/
structure State (Tok J O : Type) where
  table : J → Set Tok → O
  entries : Set Tok
  reading : J
  given : List (J × Set Tok × O)

/-- Withdraw the entries `W` and add the entries `B`, read the question as `j`, or give the present answer.  A
correction withdraws one version of an entry and adds another; an objection that is not met withdraws its target. -/
inductive Act (Tok J : Type)
  | edit (W B : Set Tok)
  | read (j : J)
  | answer

def State.now (s : State Tok J O) : O := s.table s.reading s.entries

def act (s : State Tok J O) : Act Tok J → State Tok J O
  | .edit W B => { s with entries := s.entries \ W ∪ B }
  | .read j => { s with reading := j }
  | .answer => { s with given := (s.reading, s.entries, s.now) :: s.given }

/-- The present reading and conclusion, and the answers given, with the grounds each had when it was given. -/
def report (s : State Tok J O) : J × O × List (J × Set Tok × O) := (s.reading, s.now, s.given)

theorem fut_demands_iff (B : Set Tok) {s s' : State Tok J O} :
    Fut act report {a | ∀ W C, a = .edit W C → C ⊆ B} s s' ↔ s.entries = s'.entries ∧
      s.reading = s'.reading ∧ s.given = s'.given ∧ ∀ j, ∀ S ⊆ s.entries ∪ B, s.table j S = s'.table j S := by
  constructor
  · intro h
    have h0 := h [] (by simp)
    have hE : s.entries = s'.entries := by
      have := congrArg (·.2.2.head?) (h [.answer] (by simp))
      simp only [runOps, List.foldl_cons, List.foldl_nil, act, report, List.head?_cons, Option.some.injEq,
        Prod.mk.injEq] at this
      exact this.2.1
    refine ⟨hE, congrArg Prod.fst h0, congrArg (·.2.2) h0, fun j S hS => ?_⟩
    have := congrArg (·.2.1) (h [.read j, .edit Sᶜ (S ∩ B)] (by simp +contextual))
    have e : s.entries \ Sᶜ ∪ S ∩ B = S := by
      ext t; have := @hS t; simp only [Set.mem_union, Set.mem_diff, Set.mem_compl_iff, Set.mem_inter_iff] at *; tauto
    simpa only [runOps, List.foldl_cons, List.foldl_nil, act, report, State.now, ← hE, e] using this
  · rintro ⟨hE, h1, h2, h3⟩
    refine le_fut (fun x y => x.entries = y.entries ∧ x.reading = y.reading ∧ x.given = y.given ∧
      x.entries ⊆ s.entries ∪ B ∧ ∀ j, ∀ S ⊆ s.entries ∪ B, x.table j S = y.table j S) ?_ ?_
      ⟨hE, h1, h2, Set.subset_union_left, h3⟩
    · rintro ⟨f, E, j, g⟩ ⟨f', _, _, _⟩ ⟨rfl, rfl, rfl, hs, h⟩
      exact congrArg (fun o => (j, o, g)) (h j E hs)
    · rintro ⟨f, E, j, g⟩ ⟨f', _, _, _⟩ (⟨W, C⟩ | i | _) ha ⟨rfl, rfl, rfl, hs, h⟩
      · exact ⟨rfl, rfl, rfl, Set.union_subset (Set.diff_subset.trans hs)
        ((ha W C rfl).trans Set.subset_union_right), h⟩
      · exact ⟨rfl, rfl, rfl, hs, h⟩
      · exact ⟨rfl, rfl, congrArg (fun o => (j, E, o) :: g) (h j E hs), hs, h⟩

theorem edits_and_readings_not_joint :
    let s (p : Prop) : State Unit Bool Prop := ⟨fun j S => j = true ∧ S = ∅ ∧ p, .univ, false, []⟩
    Fut act report {a | ∃ W, a = .edit W ∅} (s True) (s False) ∧
      Fut act report (Set.range .read) (s True) (s False) ∧
      ¬ Fut act report ({a | ∃ W, a = .edit W ∅} ∪ Set.range .read) (s True) (s False) := by
  intro s
  refine ⟨?_, ?_, fun h => ?_⟩
  · refine le_fut (fun x y => ∃ E, x = { s True with entries := E } ∧ y = { s False with entries := E }) ?_ ?_
      ⟨_, rfl, rfl⟩
    · rintro _ _ ⟨E, rfl, rfl⟩; simp [report, State.now, s]
    · rintro _ _ _ ⟨W, rfl⟩ ⟨E, rfl, rfl⟩; exact ⟨_, rfl, rfl⟩
  · refine le_fut (fun x y => ∃ j, x = { s True with reading := j } ∧ y = { s False with reading := j }) ?_ ?_
      ⟨_, rfl, rfl⟩
    · rintro _ _ ⟨j, rfl, rfl⟩; simp [report, State.now, s]
    · rintro _ _ _ ⟨i, rfl⟩ ⟨j, rfl, rfl⟩; exact ⟨_, rfl, rfl⟩
  · have := congrArg (·.2.1) (h [.read true, .edit .univ ∅] (by simp))
    simp [runOps, act, report, State.now, s] at this

end Cascade.Inquiry.Revision.JointDemands

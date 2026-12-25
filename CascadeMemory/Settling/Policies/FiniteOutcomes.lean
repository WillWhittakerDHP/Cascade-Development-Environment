import CascadeMemory.Settling.Policies.KonigBridge

/-!
# A policy with infinitely many outcomes and no bound

With finitely many outcomes and some response, a policy that settles a family eventually and has no unended branch over
it gives a strategy with a bounded number of readings (`Closure.settleable_of_closed`).  With infinitely many outcomes
this fails:
`Examples.ListEntries.no_allowance` has a policy that answers every case correctly and has no unended branch, yet no
strategy with a bounded number of readings settles the family.
-/

set_option autoImplicit false

namespace Cascade.Settling.Policies.Outcomes

open _root_.Inquiry.Resolution Closure

namespace Examples.ListEntries

/-- The cases are lists of numbers.  One test shows the length, and test `i` shows entry `i`, or `0` past the end. -/
def entry : Option ℕ → List ℕ → ℕ
  | none, c => c.length
  | some i, c => c.getD i 0

/-- Read the length, then that many entries, and answer with the entries read. -/
def readAll : List ℕ → Option ℕ ⊕ List ℕ
  | [] => .inl none
  | n :: r => if r.length < n then .inl (some r.length) else .inr r

theorem run_eq {c : List ℕ} {k : ℕ} (h : k ≤ c.length) : run entry readAll c (k + 1) = c.length :: c.take k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : k < c.length := h
    have hl : (c.take k).length = k := List.length_take_of_le hk.le
    rw [run, ih hk.le, List.take_add_one, List.getElem?_eq_getElem hk]
    simp only [readAll, hl, if_pos hk, entry, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rfl

theorem not_warranted_of_unread {m : ℕ} {F : Finset ℕ} (h : F.card < m) {Γ : Set (List ℕ)}
    (hΓ : ∀ c : List ℕ, c.length = m → (∀ i ∈ F, c.getD i 0 = 0) → c ∈ Γ) :
    Γ ∉ mentionSome fun c y : List ℕ => c = y := by
  rintro ⟨y, hy⟩
  obtain ⟨i, hi, hiF⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := F) (t := Finset.range m) (by simpa)
  have hi := Finset.mem_range.1 hi
  have h0 := hy _ (hΓ (List.replicate m 0) (by simp) fun j _ => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl)
  have h1 := hy _ (hΓ ((List.replicate m 0).set i 1) (by simp) fun j hj => by
    have : i ≠ j := fun e => hiF (e ▸ hj)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne this, List.getElem?_replicate]
    split <;> rfl)
  simpa [hi] using congrArg (·[i]?) (h1.trans h0.symm)

theorem not_settleable_of_unread {m n : ℕ} {F : Finset ℕ} (h : F.card + n < m) {Γ : Set (List ℕ)}
    (hΓ : ∀ c : List ℕ, c.length = m → (∀ i ∈ F, c.getD i 0 = 0) → c ∈ Γ) :
    ¬ Settleable (fun c y => c = y) entry Set.univ n Γ := by
  induction n generalizing F Γ with
  | zero => rw [settleable_zero_iff]; exact not_warranted_of_unread h hΓ
  | succ n ih =>
    rw [settleable_succ_iff]
    rintro (h' | ⟨_ | i, -, hi⟩)
    · exact not_warranted_of_unread (by omega) hΓ h'
    · exact ih (F := F) (Γ := cell entry Γ none m) (by omega) (fun c hc hF => ⟨hΓ c hc hF, hc⟩) (hi m)
    · refine ih (F := insert i F) (by have := F.card_insert_le i; omega) (fun c hc hF => ?_) (hi 0)
      exact ⟨hΓ c hc fun j hj => hF j (Finset.mem_insert_of_mem hj), hF i (Finset.mem_insert_self i F)⟩

theorem no_allowance : (∀ c, readAll (run entry readAll c (c.length + 1)) = .inr c) ∧
    (¬ ∃ h, IsBranch entry readAll Set.univ h) ∧
    ∀ K, ¬ Settleable (fun c y => c = y) entry Set.univ K Set.univ := by
  have hs c : readAll (run entry readAll c (c.length + 1)) = .inr c := by rw [run_eq le_rfl]; simp [readAll]
  refine ⟨hs, fun ⟨h, hb⟩ => ?_, fun K => not_settleable_of_unread (m := K + 1) (F := ∅) (by simp) (by simp)⟩
  obtain ⟨-, c, -, hc⟩ := hb 1
  obtain ⟨hn, c', -, hc'⟩ := hb (c.length + 1)
  have h1 := (hc' 1 (by omega)).trans (hc 1 le_rfl).symm
  have h2 : c'.length = c.length := by simpa [run, readAll, entry] using h1
  exact hn c' (hc' _ le_rfl ▸ h2 ▸ hs c')

end Examples.ListEntries

end Cascade.Settling.Policies.Outcomes

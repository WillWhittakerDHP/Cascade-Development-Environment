import CascadeMemory.Histories.Edits.PremiseRecords
import CascadeMemory.Withdrawal.Ledgers.EntryLedgers

/-!
# Withdrawals and corrections commute but cannot be judged separately

Withdrawing an entry reads and writes its standing alone, and correcting it its content alone, so the two commute
(`step_comm`).  A report on the admitted set reads both coordinates.  Two states can therefore report alike after every
word of withdrawals and after every word of corrections, and differ after one of each: an entry asserted once and the
same entry asserted twice, when it is withdrawn once and then corrected to something false
(`withdraw_correct_not_joint`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Edits.Examples

open Withdrawal.Ledgers.EntryLedger (Fut le_fut runOps)

/-- One entry, asserted `n` times, with content `true`; it holds exactly when its content is `true`. -/
def asserted (n : ℕ) : St Unit Unit Bool := ⟨fun _ => n, fun _ => some true, fun _ c _ => c = true⟩

theorem withdraw_correct_not_joint :
    let S : Setup Unit Unit := ⟨Set.univ, fun _ => ∅⟩
    let act : St Unit Unit Bool → Ev Unit Unit Bool Unit → St Unit Unit Bool := step S fun _ _ c => c
    let consistent := fun s => (fam S s).Nonempty
    let withdrawals := {o | ∃ e, o = .withdraw e}
    let corrections := {o | ∃ e c, o = .correct e c}
    Fut act consistent withdrawals (asserted 1) (asserted 2) ∧
      Fut act consistent corrections (asserted 1) (asserted 2) ∧
      ¬ Fut act consistent (withdrawals ∪ corrections) (asserted 1) (asserted 2) := by
  intro S act consistent withdrawals corrections
  have key (s) (h : ∀ e c m, s.law e c m ↔ c = true) (hc : ∃ b, s.content () = some b) :
      consistent s ↔ (0 < s.cnt () → s.content () = some true) := by
    obtain ⟨b, hb⟩ := hc
    constructor
    · rintro ⟨_, hm⟩ h0
      rw [hb, (h () b ()).1 (hm.2 () (.asserted h0) b hb)]
    · refine fun h' => ⟨(), trivial, fun e he => ?_⟩
      cases he with
      | derived hB => exact hB.elim
      | asserted he => exact fun c hc => (h ..).2 (by simpa [hc] using h' he)
  refine ⟨?_, ?_, fun h => ?_⟩
  · refine le_fut (fun s t => (s.content () = some true ∧ s.law = fun _ c _ => c = true) ∧
      t.content () = some true ∧ t.law = fun _ c _ => c = true) ?_ ?_ (by simp [asserted])
    · rintro a b ⟨⟨h1, h2⟩, h3, h4⟩
      exact propext (by rw [key a (by simp [h2]) ⟨_, h1⟩, key b (by simp [h4]) ⟨_, h3⟩]; simp [h1, h3])
    · rintro a b _ ⟨e, rfl⟩ h; simpa [act, step] using h
  · refine le_fut (fun s t => (0 < s.cnt () ∧ 0 < t.cnt ()) ∧ (∃ b, s.content () = some b) ∧
      s.content () = t.content () ∧ (s.law = fun _ c _ => c = true) ∧ t.law = fun _ c _ => c = true)
      ?_ ?_ (by simp [asserted])
    · rintro a b ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩
      exact propext (by rw [key a (by simp [h5]) h3, key b (by simp [h6]) (h4 ▸ h3)]; simp [h1, h2, h4])
    · rintro a b _ ⟨e, c, rfl⟩ h; simpa [act, step] using ⟨h.1, h.2.2.2⟩
  · have h := h [.withdraw (), .correct () false] (by simp [withdrawals, corrections])
    have h : consistent _ = consistent _ := h
    have := propext_iff.1 h
    rw [key _ (by simp [runOps, act, step, asserted]) (by simp [runOps, act, step]),
      key _ (by simp [runOps, act, step, asserted]) (by simp [runOps, act, step])] at this
    simp [runOps, act, step, asserted] at this

end Cascade.Histories.Edits.Examples

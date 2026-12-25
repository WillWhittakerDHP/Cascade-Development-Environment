import CascadeMemory.Inquiry.Revision.SameStageCorrections

/-!
# Admission order and coupled dates in a bitemporal log

The value in force about a date is the last one listed.  When the log is in admission order, no entry held about the
date was admitted later than the last one (`stage_le_getLast`); otherwise the value in force can be the one admitted
earlier (`current_unsorted`).  Under the law that nothing changes between the two dates, a correction about one date
can reverse the settled answer about the other (`coupled_correction`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.Bitemporal

open Cascade.Answer

theorem stage_le_getLast {k : ℕ} {log : List Entry} {v : Fin 2} (h : log.Pairwise fun e e' => e.stage ≤ e'.stage)
    {x : Entry} (hx : x ∈ (held k log v).getLast?) {e : Entry} (he : e ∈ held k log v) : e.stage ≤ x.stage := by
  obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.1 hx
  have hp : (held k log v).Pairwise fun e e' => e.stage ≤ e'.stage := h.filter _
  rw [hl] at hp he
  rcases List.mem_append.1 he with he | he
  · exact (List.pairwise_append.1 hp).2.2 e he x (by simp)
  · rw [List.mem_singleton.1 he]

theorem current_unsorted : current 2 [⟨0, true, 2⟩, ⟨0, false, 1⟩] 0 = some false := by decide

theorem coupled_correction :
    let law : Set H := {h | h 0 = h 1}
    Field (fam 1 [⟨0, true, 1⟩, ⟨0, false, 2⟩] ∩ law) (fun h => h 1) = {true} ∧
      Field (fam 2 [⟨0, true, 1⟩, ⟨0, false, 2⟩] ∩ law) (fun h => h 1) = {false} := by
  have key (k : ℕ) (log : List Entry) (b : Bool) (h0 : current k log 0 = some b) (h1 : current k log 1 = none) :
      Field (fam k log ∩ {h | h 0 = h 1}) (fun h => h 1) = {b} := by
    ext c
    constructor
    · rintro ⟨h, ⟨hh, hl⟩, rfl⟩; exact hl.symm.trans (hh 0 b h0)
    · rintro rfl
      exact ⟨fun _ => c, ⟨fun v b' hb => by fin_cases v <;> simp_all, rfl⟩, rfl⟩
  exact ⟨key _ _ _ (by decide) (by decide), key _ _ _ (by decide) (by decide)⟩

end Cascade.Inquiry.Revision.Bitemporal

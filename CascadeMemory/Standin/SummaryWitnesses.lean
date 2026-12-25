import CascadeMemory.Standin.HiddenRoutes.GatedCap
import CascadeMemory.Standin.SummaryRounds

/-!
# A least walk behind each entry of a port summary

`Combined.lift` proves that a walk of the stored weight lies behind every entry of `Combined.summary`; `walkOf`
computes one.  It answers exactly when there is a walk of the given length whose intermediate slots are all hidden
(`isSome_walkOf`), and its answer lists the slots of such a walk (`walkOf_spec`).

For a gated interior, the summary of the edges open in one world is exact for the gated routes of that world
(`linkQ_iff_summary`), so its walks are witnesses in the same world.  Entries taken from the summaries of different
worlds need not combine (`Combined.gated_support_not_feasible`).
-/

set_option autoImplicit false

namespace Cascade.Standin.Summary
open Prep Reduce Combined

variable (n : ℕ) (es : List GEdge) (hid : ℕ → Bool) (q : ℕ)

/-- The slots, in order, of a walk of `k` steps from `p` to `q` whose intermediate slots are hidden.  Each
next slot is the first hidden successor whose layer at the remaining number of steps contains `q`. -/
def walkOf : ℕ → ℕ → Option (List ℕ)
  | 0, _ => none
  | 1, p => if q ∈ succs n es [p] then some [p, q] else none
  | k + 2, p => ((succs n es [p]).find? fun m => hid m && decide (q ∈ hlay n es hid m (k + 1))).bind fun m =>
      (walkOf (k + 1) m).map (p :: ·)

variable {n es hid q}

theorem isSome_walkOf : ∀ {k p : ℕ}, (walkOf n es hid q k p).isSome ↔ HW n es hid k p q
  | 0, p => by simpa [walkOf] using fun h => absurd (HW.pos h) (by omega)
  | 1, p => by rw [← mem_hlay n es hid p 1 q le_rfl]; simp [walkOf, hlay]
  | k + 2, p => by
    have ih m := isSome_walkOf (k := k + 1) (p := m)
    constructor
    · intro h
      obtain ⟨l, h⟩ := Option.isSome_iff_exists.1 h
      obtain ⟨m, hm, -⟩ := Option.bind_eq_some_iff.1 h
      have h1 := List.find?_some hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨_, ha, hr⟩ := (mem_succs n es _ _).1 (List.mem_of_find?_eq_some hm)
      exact .step (List.mem_singleton.1 ha ▸ hr) h1.1 ((mem_hlay n es hid m _ q (by omega)).1 h1.2)
    · intro h
      cases h with
      | @step _ _ m _ hr hm h =>
        have : ((succs n es [p]).find? fun m => hid m && decide (q ∈ hlay n es hid m (k + 1))).isSome :=
          List.find?_isSome.2 ⟨m, (mem_succs n es _ _).2 ⟨p, by simp, hr⟩, by
            simpa [hm] using (mem_hlay n es hid m _ q (by omega)).2 h⟩
        obtain ⟨m', h'⟩ := Option.isSome_iff_exists.1 this
        have h1 := List.find?_some h'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        simpa [walkOf, h'] using (ih m').2 ((mem_hlay n es hid m' _ q (by omega)).1 h1.2)

theorem walkOf_spec : ∀ {k p : ℕ} {l : List ℕ}, walkOf n es hid q k p = some l →
    l.length = k + 1 ∧ l.IsChain (ER n es) ∧ ∃ mid, l = p :: (mid ++ [q]) ∧ ∀ m ∈ mid, hid m = true
  | 1, p, l, h => by
    obtain ⟨h, h'⟩ := Option.ite_none_right_eq_some.1 h
    obtain ⟨_, ha, hr⟩ := (mem_succs n es _ _).1 h
    cases h'
    exact ⟨rfl, by simpa using List.mem_singleton.1 ha ▸ hr, [], rfl, by simp⟩
  | k + 2, p, l, h => by
    obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
    have h1 := List.find?_some hm
    simp only [Bool.and_eq_true] at h1
    obtain ⟨_, ha, hr⟩ := (mem_succs n es _ _).1 (List.mem_of_find?_eq_some hm)
    obtain ⟨h2, h3, mid, rfl, h4⟩ := walkOf_spec hl
    exact ⟨by simpa using h2, .cons_cons (List.mem_singleton.1 ha ▸ hr) h3, m :: mid, rfl, by simpa [h1.1] using h4⟩

open HiddenRoutes.ExactCap in
theorem linkQ_iff_summary {ℓ : ℕ} (W : World) {s t : Fin n} (hs : hid s = false) (ht : hid t = false) :
    Ops.LinkQ W n ℓ [s] [t] es ↔ ∃ w, 1 ≤ w ∧ w ≤ ℓ ∧ SW (summary n (openEdges W es) hid ℓ) w s t := by
  rw [linkQ_iff_openEdges, ← Combined.summary_exact ℓ s t s.2 hs ht]
  simp only [ULinkQ, List.mem_singleton, exists_eq_left]
  refine exists_congr fun k => and_congr_right fun h1 => and_congr_right fun h2 => ?_
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [uwalk_iff_hiddenWalk]
  refine ⟨HW.toCWalk, fun w => ?_⟩
  clear h1 h2
  generalize s.1 = a at w
  induction k generalizing a with
  | zero => cases w with | cons h w => cases w; exact .edge h
  | succ k ih => cases w with | cons h w => exact .step h rfl (ih _ w)

end Cascade.Standin.Summary

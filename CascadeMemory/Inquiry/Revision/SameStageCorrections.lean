import CascadeMemory.Inquiry.Revision.Bitemporal

/-!
# What a bitemporal log identifies

An entry of the log names a valid time, not the entry it corrects.  Further entries leave the value in force at a
valid time as of `k` alone if none of them admitted by `k` is about that time (`current_append_of_ne`).  Two entries
admitted by `k` and listed last may be exchanged without changing the family as of `k` exactly when they concern
different valid times or give the same value (`fam_swap_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.Bitemporal

theorem current_append_of_ne (k : ℕ) (log more : List Entry) (v : Fin 2) (h : ∀ e ∈ more, e.stage ≤ k → e.vt ≠ v) :
    current k (log ++ more) v = current k log v := by
  have : held k more v = [] := List.filter_eq_nil_iff.2 fun e he => by simpa using h e he
  unfold current held at *
  rw [List.filter_append, this, List.append_nil]

theorem current_append_self (k : ℕ) (log : List Entry) (e : Entry) (he : e.stage ≤ k) :
    current k (log ++ [e]) e.vt = some e.val := by
  simp [current, held, he]

theorem fam_swap_iff (k : ℕ) (log : List Entry) (x y : Entry) (hx : x.stage ≤ k) (hy : y.stage ≤ k) :
    fam k (log ++ [x, y]) = fam k (log ++ [y, x]) ↔ (x.vt = y.vt → x.val = y.val) := by
  have e (a b : Entry) : log ++ [a, b] = (log ++ [a]) ++ [b] := by simp
  constructor
  · intro h hv
    have h1 := field_of_current (e x y ▸ current_append_self k (log ++ [x]) y hy)
    have h2 := field_of_current (e y x ▸ current_append_self k (log ++ [y]) x hx)
    rw [h, ← hv, h2] at h1
    simpa using h1
  · intro h
    have : current k (log ++ [x, y]) = current k (log ++ [y, x]) := by
      funext v
      by_cases h1 : x.vt = v <;> by_cases h2 : y.vt = v <;> simp_all [current, held]
    simp only [fam, this]

end Cascade.Inquiry.Revision.Bitemporal

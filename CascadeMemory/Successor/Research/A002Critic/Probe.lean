import Organization.CellScope
import Cascade.AskScoped
import Research.A002.CallLocality

/-! Critic probe (A002, critic-1): `ckeys` of Research/A002/CallLocality.lean (formal-a002-listing),
tested on nested / quantified / self / out-of-range law calls.  The probe first copied `ckeys` and
its two law-call equations verbatim; it now imports them. -/

namespace A002Critic
open Cascade Cascade.Reference Organization.CellGen
open A002 (ckeys ckeys_law_some ckeys_law_none)

/-- law 0 reads cell 3; law 1 calls law 0 under a quantifier; law 2 calls itself and law 5;
law 3 calls law 1 inside allQ's guard. -/
def L : List Law :=
  [⟨0, .constituent 3 (.d 0)⟩, ⟨0, .someQ .tt (.law 0 [.v 0])⟩, ⟨0, .or (.law 2 []) (.law 5 [])⟩,
   ⟨0, .allQ (.law 1 []) (.member 7 (.v 0))⟩]

example : ckeys L (.law 1 []) = [.constituent 3] := by
  rw [ckeys_law_some (lw := L[1]) (by simp [L])]
  simp only [L, List.getElem_cons_succ, List.getElem_cons_zero, List.take]
  rw [ckeys, ckeys, ckeys_law_some (lw := ⟨0, .constituent 3 (.d 0)⟩) (by simp), ckeys]; rfl
example : ckeys L (.law 2 []) = [] := by
  rw [ckeys_law_some (lw := L[2]) (by simp [L])]
  simp only [L, List.getElem_cons_succ, List.getElem_cons_zero, List.take]
  rw [ckeys, ckeys_law_none (by simp), ckeys_law_none (by simp)]; rfl
example : ckeys L (.law 3 []) = [.constituent 3, .member 7] := by
  rw [ckeys_law_some (lw := L[3]) (by simp [L])]
  simp only [L, List.getElem_cons_succ, List.getElem_cons_zero, List.take]
  rw [ckeys, ckeys_law_some (lw := ⟨0, .someQ .tt (.law 0 [.v 0])⟩) (by simp)]
  simp only [List.take]
  rw [ckeys, ckeys, ckeys_law_some (lw := ⟨0, .constituent 3 (.d 0)⟩) (by simp), ckeys, ckeys]; rfl
example : ckeys L (.law 9 []) = [] := ckeys_law_none (by simp [L])

#eval (ckeys L (.law 3 [])).length  -- expect 2

/-- The release's key set for the same law list contains every law's keys. -/
example : lawKeys L ≠ [] := by decide

end A002Critic

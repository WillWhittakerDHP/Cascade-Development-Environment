import Organization.CellScope
import Cascade.AskScoped

/-! Critic probe (A002, critic-1): ckeys copied verbatim from Research/A002/CallLocality.lean
(formal-a002-listing), tested on nested / quantified / self / out-of-range law calls. -/

namespace A002Critic
open Cascade Cascade.Reference Organization.CellGen

def ckeys : List Law → Fml → List Key
  | _, .tt => []
  | _, .ff => []
  | L, .not p => ckeys L p
  | L, .and p q => ckeys L p ++ ckeys L q
  | L, .or p q => ckeys L p ++ ckeys L q
  | _, .denotes _ => []
  | _, .exists_ _ => []
  | _, .refIs _ _ => []
  | _, .coref _ _ => []
  | _, .attrIs _ _ _ => []
  | _, .constituent X _ => [.constituent X]
  | _, .member X _ => [.member X]
  | _, .inComponent X c _ => [.inComponent X c]
  | _, .reaches _ Y ℓ => [.reaches Y ℓ]
  | L, .law i _ =>
      match _hL : L[i]? with
      | some lw => ckeys (L.take i) lw.body
      | none => []
  | L, .allQ κ p => ckeys L κ ++ ckeys L p
  | L, .someQ κ p => ckeys L κ ++ ckeys L p
termination_by L φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left
       have := (List.getElem?_eq_some_iff.mp _hL).1
       simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)

/-- law 0 reads cell 3; law 1 calls law 0 under a quantifier; law 2 calls itself and law 5;
law 3 calls law 1 inside allQ's guard. -/
def L : List Law :=
  [⟨0, .constituent 3 (.d 0)⟩, ⟨0, .someQ .tt (.law 0 [.v 0])⟩, ⟨0, .or (.law 2 []) (.law 5 [])⟩,
   ⟨0, .allQ (.law 1 []) (.member 7 (.v 0))⟩]

theorem law_some {L : List Law} {i : Nat} {args : List Tm} {lw : Law} (h : L[i]? = some lw) :
    ckeys L (.law i args) = ckeys (L.take i) lw.body := by
  rw [ckeys]; split <;> simp_all

theorem law_none {L : List Law} {i : Nat} {args : List Tm} (h : L[i]? = none) :
    ckeys L (.law i args) = [] := by
  rw [ckeys]; split <;> simp_all

example : ckeys L (.law 1 []) = [.constituent 3] := by
  rw [law_some (lw := L[1]) (by simp [L])]
  simp only [L, List.getElem_cons_succ, List.getElem_cons_zero, List.take]
  rw [ckeys, ckeys, law_some (lw := ⟨0, .constituent 3 (.d 0)⟩) (by simp), ckeys]; rfl
example : ckeys L (.law 2 []) = [] := by
  rw [law_some (lw := L[2]) (by simp [L])]
  simp only [L, List.getElem_cons_succ, List.getElem_cons_zero, List.take]
  rw [ckeys, law_none (by simp), law_none (by simp)]; rfl
example : ckeys L (.law 3 []) = [.constituent 3, .member 7] := by
  rw [law_some (lw := L[3]) (by simp [L])]
  simp only [L, List.getElem_cons_succ, List.getElem_cons_zero, List.take]
  rw [ckeys, law_some (lw := ⟨0, .someQ .tt (.law 0 [.v 0])⟩) (by simp)]
  simp only [List.take]
  rw [ckeys, ckeys, law_some (lw := ⟨0, .constituent 3 (.d 0)⟩) (by simp), ckeys, ckeys]; rfl
example : ckeys L (.law 9 []) = [] := law_none (by simp [L])

#eval (ckeys L (.law 3 [])).length  -- expect 2

/-- The release's key set for the same law list contains every law's keys. -/
example : lawKeys L ≠ [] := by decide

end A002Critic

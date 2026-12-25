import CascadeMemory.Answer.Scope.Converse.PremiseFamilies

/-!
# Single removals and essential premises

In a premise-family catalogue, removing one numbered premise alone changes a correct answer exactly when that
premise is essential for the reply's exclusion, hence (`Cascade.Support.essential_iff_forall_support`)
exactly when it lies in every support of it.
-/

set_option autoImplicit false

namespace Cascade.Answer.Scope.Converse
open Cascade.Answer Cascade.Support

variable {S : Setting} [DecidableEq S.A] {C : Catalogue S}

theorem removal_ne_iff_essential (F : FamCat S C) {q : S.Q} {i : ℕ} {a b : S.A} (hi : i < C.size q)
    (ha : S.Correct q a) (hb : S.Correct (C.keep q (allBut i)) b) :
    b ≠ a ↔ Essential (F.base q) (F.prem q) (F.ask q) (F.fullField q)ᶜ ↑(Finset.range (C.size q)) i := by
  have hK : ({j | j < C.size q ∧ allBut i j = true} : Set ℕ) = ↑(Finset.range (C.size q)) \ {i} := by
    ext j; simp [allBut]
  have hx : Excludes (F.base q) (F.prem q) (F.ask q) (F.fullField q)ᶜ ↑(Finset.range (C.size q)) := by
    rw [Finset.coe_range]
    exact ((field_eq_iff_excludes F q fun _ => true).1 rfl).mono fun j hj => hj.1
  rw [Ne, run_eq_iff F ha hb, ← excludes_iff_suppIn, hK]
  exact ⟨fun h => ⟨by simpa using hi, hx, h⟩, fun h => h.2.2⟩

end Cascade.Answer.Scope.Converse

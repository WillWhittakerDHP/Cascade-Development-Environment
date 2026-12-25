import CascadeMemory.Withdrawal.Records.MinimalDescriptions

/-!
# The minimal retained descriptions

An identification `ι` is kept together with a retained description, here a setoid: larger setoids retain less.  Those
from which the answer `L` can still be corrected and that retain least are the partitions no class of which contains a
conflict, and every two classes of which do (`maximal_supports_iff`), where two states conflict when `ι` merges them and
`L` separates them.  With two crossed conflicts on four states, or one conflict and a third state, there are exactly two
(`maximal_supports_two_conflicts`, `maximal_supports_one_conflict`).  Retaining nothing suffices exactly when `ι`
already resolves `L` (`isGreatest_top_iff`); if `ι` merges everything the answers themselves are the least description
(`isGreatest_ker`).

If `ι` resolves `L` on a part `Γ'` of a family `Γ` and also resolves on `Γ` whether a state lies in `Γ'`, then `L` is
constant on each fibre of `ι` in `Γ` that meets `Γ'` (`eq_of_testable_assumption`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Records.Correction

open Cascade.Observation (Resolves)

variable {S T Y : Type} {ι : S → T} {L : S → Y} {s : Setoid S}

theorem isGreatest_top_iff : IsGreatest {s | Supports ι L s} ⊤ ↔ Resolves Set.univ ι L :=
  ⟨fun h x _ y _ hι => supports_iff.1 h.1 x y hι trivial,
    fun h => ⟨supports_iff.2 fun x y hι _ => h x trivial y trivial hι, fun _ _ => le_top⟩⟩

theorem isGreatest_ker (h : ∀ x y, ι x = ι y) : IsGreatest {s | Supports ι L s} (Setoid.ker L) :=
  ⟨supports_iff.2 fun _ _ _ hs => hs, fun _ hs x y => supports_iff.1 hs x y (h x y)⟩

theorem maximal_supports_iff :
    Maximal (Supports ι L) s ↔
      Supports ι L s ∧ ∀ x y, ¬ s x y → ∃ x' y', s x x' ∧ s y y' ∧ ι x' = ι y' ∧ L x' ≠ L y' := by
  rw [show Supports ι L = fun s => s ⊓ Setoid.ker ι ≤ Setoid.ker L from funext fun _ => propext supports_iff_inf_le]
  exact Family.Expansion.Refinement.maximal_completion_iff

theorem maximal_supports_two_conflicts (s : Setoid (Fin 4)) :
    Maximal (Supports ![0, 0, 1, 1] ![0, 1, 0, 1]) s ↔
      s = Setoid.ker ![0, 1, 0, 1] ∨ s = Setoid.ker ![0, 1, 1, 0] := by
  obtain ⟨f, rfl⟩ : ∃ f : Fin 4 → Fin 4, s = Setoid.ker f :=
    ⟨fun x => (Quotient.mk s x).out, Setoid.ext fun x y => by simp [Setoid.ker_def, Quotient.eq]⟩
  simp only [maximal_supports_iff, supports_iff, Setoid.ext_iff, Setoid.ker_def]
  revert f; decide +kernel

theorem maximal_supports_one_conflict (s : Setoid (Fin 3)) :
    Maximal (Supports ![0, 0, 1] ![0, 1, 0]) s ↔ s = Setoid.ker ![0, 1, 0] ∨ s = Setoid.ker ![0, 1, 1] := by
  obtain ⟨f, rfl⟩ : ∃ f : Fin 3 → Fin 3, s = Setoid.ker f :=
    ⟨fun x => (Quotient.mk s x).out, Setoid.ext fun x y => by simp [Setoid.ker_def, Quotient.eq]⟩
  simp only [maximal_supports_iff, supports_iff, Setoid.ext_iff, Setoid.ker_def]
  revert f; decide +kernel

theorem eq_of_testable_assumption {Γ Γ' : Set S} (h : Resolves Γ' ι L) (test : Resolves Γ ι (· ∈ Γ')) {x y : S}
    (hx : x ∈ Γ) (hx' : x ∈ Γ') (hy : y ∈ Γ) (hι : ι x = ι y) : L x = L y :=
  h x hx' y ((iff_of_eq (test x hx y hy hι)).1 hx') hι

end Cascade.Withdrawal.Records.Correction

import Cascade.Support
import Cascade.Substitution

/-!
# RR-14 critic-3 probes on RR-13 records (research, not adopted)

* `nonmono_*`: without monotonicity the deletion filter stays sound but its output can fail minimality
  (supports 2026-12-06-rr13-deletion-filter-qualified's "minimality needs monotonicity").
* `Cofinite.const_*`: in the cofinite grammar with `Γ = {0}`, no strongest entailed fact exists, yet a
  constant question is replaceable (supports "a strongest member is sufficient, not necessary" in
  2026-12-06-rr13-joint-vs-individual-qualified).
* `soundness_needs_true`: for a monotone test false on the catalogue, the filter returns the catalogue and
  the test fails on it.
-/

namespace RR14C3
open Cascade.Support Cascade.Substitution

/-- Non-monotone test on `Bool`-lists: true on `[]`, `[false]`, `[false, true]`; false on `[true]`. -/
def t : List Bool → Bool
  | [] => true
  | [false] => true
  | [false, true] => true
  | _ => false

theorem nonmono_not_mono : ¬ Mono t := by
  intro h
  have := h [] [true] (by simp) rfl
  exact absurd this (by decide)

theorem nonmono_out : shrink t [] [false, true] = [false] := by decide
theorem nonmono_sound : t (shrink t [] [false, true]) = true := by decide
/-- Minimality fails: dropping the only member leaves `[]`, which still passes. -/
theorem nonmono_not_minimal :
    t ((shrink t [] [false, true]).filter (· ≠ false)) = true := by decide

/-- Soundness needs the test true on the catalogue, even for a monotone test. -/
theorem soundness_needs_true :
    shrink (fun _ : List Bool => false) [] [true] = [true] ∧
      (fun _ : List Bool => false) (shrink (fun _ : List Bool => false) [] [true]) = false := by decide

namespace Cofinite
open Cascade.Substitution.Cofinite

theorem const_replaceable :
    Replaceable avoid zero Set.univ id (fun _ : ℕ => true) :=
  ⟨Set.subset_univ _, ⟨0, rfl⟩, fun _ => True, ⟨top_mem, fun _ _ => trivial⟩, true,
    ⟨⟨0, trivial, trivial⟩, fun _ _ => rfl⟩⟩

theorem no_strongest : ¬ ∃ φ₀, Strongest avoid zero id φ₀ := by
  rintro ⟨φ₀, ⟨⟨F, hF, rfl⟩, -⟩, hall⟩
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (insert 0 F)
  have hm0 : m ≠ 0 := fun h => hm (by simp [h])
  have hmF : m ∉ F := fun h => hm (Finset.mem_insert_of_mem h)
  have hent : (fun w => w ∉ ({m} : Finset ℕ)) ∈ Entailed avoid zero id :=
    ⟨⟨{m}, by simp [Ne.symm hm0], rfl⟩, fun u hu => by
      simp [show u = 0 from hu, Ne.symm hm0]⟩
  have := hall _ hent m hmF
  exact this (by simp)

end Cofinite
end RR14C3

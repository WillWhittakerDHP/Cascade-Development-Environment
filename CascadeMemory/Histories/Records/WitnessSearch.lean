import CascadeMemory.Histories.Records.Alignments
import Mathlib.Data.FinEnum

/-!
# Searching for the occurrences a record names

If a record has finitely many names and the occurrences they can denote are listed, as the positions of a finite log
are, trying every assignment finds one that serves all the clauses or shows that there is none (`findWitness`).  Times
and histories need not be listed: a clause has only to be decidable at the history examined.  If every assignment that
serves the clauses takes its values in the list, failure of the search means that the record is not satisfied
(`findWitness_none_iff_not_sat`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Records

variable {H N O : Type} [FinEnum N]

/-- The first assignment of the names to occurrences in `os` that serves every clause at `h`. -/
def findWitness (cs : List (Clause H N O)) (h : H) (os : List O) [DecidablePred fun w => ∀ c ∈ cs, c h w] :
    Option (N → O) :=
  (((FinEnum.toList N).pi fun _ => os).map fun f n => f n (FinEnum.mem_toList n)).find? fun w => ∀ c ∈ cs, c h w

variable {cs : List (Clause H N O)} {h : H} {os : List O} [DecidablePred fun w => ∀ c ∈ cs, c h w]

private theorem mem_assignments {w : N → O} :
    w ∈ ((FinEnum.toList N).pi fun _ => os).map (fun f n => f n (FinEnum.mem_toList n)) ↔ ∀ n, w n ∈ os := by
  simp only [List.mem_map, List.mem_pi]
  exact ⟨by rintro ⟨f, hf, rfl⟩ n; exact hf n _, fun hw => ⟨fun n _ => w n, fun n _ => hw n, rfl⟩⟩

theorem findWitness_some {w : N → O} (hw : findWitness cs h os = some w) :
    (∀ c ∈ cs, c h w) ∧ ∀ n, w n ∈ os :=
  ⟨by simpa using List.find?_some hw, mem_assignments.1 (List.mem_of_find?_eq_some hw)⟩

theorem findWitness_none_iff : findWitness cs h os = none ↔ ¬ ∃ w, (∀ n, w n ∈ os) ∧ ∀ c ∈ cs, c h w := by
  simp only [findWitness, List.find?_eq_none, mem_assignments, decide_eq_true_eq, not_exists, not_and]

theorem findWitness_none_iff_not_sat (hos : ∀ w, (∀ c ∈ cs, c h w) → ∀ n, w n ∈ os) :
    findWitness cs h os = none ↔ ¬ Sat cs h := by
  rw [findWitness_none_iff]
  exact not_congr (exists_congr fun w => ⟨And.right, fun hw => ⟨hos w hw, hw⟩⟩)

end Cascade.Histories.Records

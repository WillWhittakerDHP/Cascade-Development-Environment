import CascadeMemory.Organization.ElementField.FieldFormula

/-!
# The landing field under a choice of named portions and of laws

In the integrated example, `field_admissible` gives the landing field for any set `N` of named portions and any set `O`
of portions known to lie outside `S`, with the licence `x ≠ 3`, the outside record, the interior premise and the typed
relation each kept or withdrawn.  With the record, the portions excluded beside the licence are those of `O` and, if
interior premise and typed relation are both kept, the unnamed ones.  So the field of `A persp` is `{1}` when the
premise `Persp` holds, and withdrawing it adds the landing `0` (`persp_field`, `noPersp_field`).  With all premises kept
and `O = {0}`, naming one more than `0`, `1` and `3` leaves the landing undetermined.  Without the typed relation the
interior premise, though it constrains every unnamed portion, is idle: deleting it readmits values there but no landing.
In general deleting premises changes the field at most at bearers whose admissible set changes (`field_local`).
-/

set_option autoImplicit false

namespace Cascade.Organization.ElementField.Integrated
open Cascade.Answer Organization.Integrated

/-- The admissible (supply bit, class) pairs when `N` is the set of named portions and `O` is known to lie outside `S`,
with the interior premise if `interior` and the typed relation if `cross`. -/
def admissible (N O : Set ℕ) (interior cross : Prop) (x : ℕ) : Set (Bool × AClass) :=
  {a | (cross → Cross a.2 a.1) ∧ (interior → x ∉ N → a.2 = .liner) ∧ (x ∈ O → a.1 = false)}

theorem admissible_named (persp : Prop) :
    admissible {x | Named x} {x | persp ∧ x = 0} True True = A persp := by
  funext x; ext a; simp [admissible, A]

theorem mem_reachSet_admissible (N O : Set ℕ) (record interior cross : Prop) (x : ℕ) :
    x ∈ reachSet (admissible N O interior cross) (fun a => record → a.1 = true) ↔
      (record → x ∉ O ∧ (interior → cross → x ∈ N)) := by
  constructor
  · rintro ⟨⟨b, c⟩, ⟨hx, hi, ho⟩, hr⟩ k
    obtain rfl : b = true := hr k
    refine ⟨fun h => by simpa using ho h, fun i j => by_contra fun hn => ?_⟩
    simpa [show c = .liner from hi i hn, Cross] using hx j
  · intro h
    by_cases k : record
    · by_cases j : cross
      · exact ⟨(true, .body), ⟨fun _ => trivial, fun i hn => absurd ((h k).2 i j) hn,
          fun e => absurd e (h k).1⟩, fun _ => rfl⟩
      · exact ⟨(true, .liner), ⟨fun j' => absurd j' j, fun _ _ => rfl, fun e => absurd e (h k).1⟩, fun _ => rfl⟩
    · exact ⟨(false, .liner), by simp [admissible, Cross], fun k' => absurd k' k⟩

theorem field_admissible (N O : Set ℕ) (licence record interior cross : Prop) :
    Field (elementFamily (admissible N O interior cross) (fun x => licence → LicX x) (fun a => record → a.1 = true))
      Prod.fst = {x | (licence → x ≠ 3) ∧ (record → x ∉ O ∧ (interior → cross → x ∈ N))} := by
  rw [field_elementFamily _ _ _ fun x => ⟨(false, .liner), by simp [admissible, Cross]⟩]
  simp only [mem_reachSet_admissible, LicX]

theorem field_A (persp : Prop) :
    Field (elementFamily (A persp) LicX R) Prod.fst = {x | x ≠ 3 ∧ ¬ (persp ∧ x = 0) ∧ Named x} := by
  have h := field_admissible {x | Named x} {x | persp ∧ x = 0} True True True True
  rw [admissible_named] at h
  simp only [forall_const] at h
  exact h

theorem persp_field : Field (elementFamily (A True) LicX R) Prod.fst = {1} := by
  rw [field_A]; ext x; simp [Named]; omega

theorem noPersp_field : Field (elementFamily (A False) LicX R) Prod.fst = {0, 1} := by
  rw [field_A]; ext x; simp [Named]; omega

end Cascade.Organization.ElementField.Integrated

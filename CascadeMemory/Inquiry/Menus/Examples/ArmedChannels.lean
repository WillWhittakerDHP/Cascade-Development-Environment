import CascadeMemory.Inquiry.Menus.Preservation

/-!
# Arming some of many channels

One of the faults `F`, or none, has occurred; one detail reading is made after the first verdict, on an
armed channel.  With at least three faults, arming `k` channels, fewer than there are, preserves the menus of
at most `k` of the questions "was it `i`?" and loses one of `k + 1`.  With two faults one armed channel settles
every target.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Menus.Examples.ArmedChannels

open Preservation

variable {F : Type*} [Fintype F] [DecidableEq F]

/-- The record after reading channel `q`: whether there was a fault, then whether it was `q`.
For the three faults of the fault log this is `FaultLog.obs`. -/
def record (q : F) (s : Option F) : Bool × Bool := (s.isNone, decide (s = some q))

/-- The questions "was it `i`?" that a reading of some channel in `P` settles. -/
def settled (P : Finset F) : Set F :=
  {i | ∃ q ∈ P, (fun s : Option F => decide (s = some i)).FactorsThrough (record q)}

theorem settled_eq (h3 : 3 ≤ Fintype.card F) (P : Finset F) : settled P = P := by
  ext i
  refine ⟨fun ⟨q, hq, h⟩ => ?_, fun hi => ⟨i, hi, fun s t hst => (Prod.ext_iff.1 hst).2⟩⟩
  by_contra hi
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {i, q}) (t := Finset.univ)
    ((Finset.card_le_two.trans_lt h3).trans_eq Finset.card_univ.symm)
  have hiq : i ≠ q := fun h => hi (h ▸ hq)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  simpa [hj.1] using h (show record q (some i) = record q (some j) by simp [record, hiq, hj.2])

theorem size_hierarchy {k : ℕ} (h3 : 3 ≤ Fintype.card F) (hk : k + 1 ≤ Fintype.card F) :
    let orig : Unit → Set F := fun _ => settled Finset.univ
    let armed : {P : Finset F // P.card = k} → Set F := fun P => settled P.1
    Preserves {M | M.encard ≤ k} orig armed ∧ ¬ Preserves {M | M.encard ≤ (k + 1 : ℕ)} orig armed := by
  simp only [settled_eq h3]
  constructor
  · intro M hM _
    lift M to Finset F using Set.toFinite M
    obtain ⟨P, hP, hc⟩ := Finset.exists_superset_card_eq (s := M) (n := k)
      (by simpa using hM) (by omega)
    exact ⟨⟨P, hc⟩, by simpa using hP⟩
  · intro h
    obtain ⟨M, -, hM⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset F)) (n := k + 1)
      (by simpa using hk)
    obtain ⟨⟨P, hP⟩, hs⟩ := h M (by simp [hM]) ⟨(), by simp⟩
    exact absurd (Finset.card_le_card (Finset.coe_subset.1 hs)) (by simp [hM, hP])

theorem factorsThrough_record_of_card_two (h2 : Fintype.card F = 2) (q : F) {α : Type*}
    (g : Option F → α) : g.FactorsThrough (record q) := by
  refine Function.Injective.factorsThrough ?_ g
  rintro (_ | s) (_ | t) h <;> simp [record] at h ⊢
  by_contra hst
  have : ({s, t, q} : Finset F).card ≤ 2 := h2 ▸ Finset.card_le_univ _
  by_cases hs : s = q
  · exact hst (hs.trans (h.1 hs).symm)
  · rw [Finset.card_eq_three.2 ⟨s, t, q, hst, hs, fun ht => hs (h.2 ht), rfl⟩] at this
    omega

end Cascade.Inquiry.Menus.Examples.ArmedChannels

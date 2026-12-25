import CascadeMemory.Form.Splits.ProfileTrees

/-!
# The gate of a node from its children's response profiles

For a node with at least one and finitely many children, the verdict is a conjunction of one condition
per child iff every child has at most two response profiles, one of them constantly false
(`and_node_iff`); a disjunction iff one of them is constantly true (`or_node_iff`); an exclusive or iff
the two are complementary (`xor_node_iff`).  `GateProfiles` has the case of a single cut.
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.ProfileTrees

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J] {Y : J → Type*} (Q : (∀ j, Y j) → Bool)

/-- The profile of child `j` in state `a`, for a node without exterior. -/
abbrev rootProf (j : J) (a : Y j) (z : ∀ j, Y j) : Bool := childProf (fun y (_ : Unit) => Q y) j a z ()

theorem and_node_iff : (∃ f : ∀ j, Y j → Bool, ∀ y, Q y = true ↔ ∀ j, f j (y j) = true) ↔
    ∀ j, ∃ g, ∀ a, rootProf Q j a = (fun _ => false) ∨ rootProf Q j a = g := by
  constructor
  · rintro ⟨f, hf⟩ j
    refine ⟨fun z => decide (∀ i, i ≠ j → f i (z i) = true), fun a => ?_⟩
    have key z : Q (Function.update z j a) = true ↔ f j a = true ∧ ∀ i, i ≠ j → f i (z i) = true := by
      rw [hf, Function.forall_update_iff z fun i b => f i b = true]
    cases h : f j a
    · exact .inl (funext fun z => by simpa [h, childProf] using (key z).not)
    · exact .inr (funext fun z => Bool.eq_iff_iff.2 (by simpa [h, childProf] using key z))
  · intro h
    choose g hg using h
    classical
    refine ⟨fun j a => decide (rootProf Q j a ≠ fun _ => false), fun y => ⟨fun hy j => ?_, fun hy => ?_⟩⟩
    · exact decide_eq_true fun e => by simpa [childProf, hy] using congrFun e y
    · have hy' j : rootProf Q j (y j) = g j := (hg j _).resolve_left (of_decide_eq_true (hy j))
      obtain ⟨z, hz⟩ : ∃ z, Q z = true := by
        by_contra! hz
        have j := Classical.arbitrary J
        exact of_decide_eq_true (hy j) (funext fun z => by simpa [childProf] using hz _)
      have hz' j : rootProf Q j (z j) = g j := (hg j _).resolve_left fun e => by
        simpa [childProf, hz] using congrFun e z
      have := node_profile_congr (fun y (_ : Unit) => Q y) y z fun j =>
        funext fun w => funext fun _ => congrFun ((hy' j).trans (hz' j).symm) w
      exact (congrFun this ()).trans hz

theorem or_node_iff : (∃ f : ∀ j, Y j → Bool, ∀ y, Q y = true ↔ ∃ j, f j (y j) = true) ↔
    ∀ j, ∃ g, ∀ a, rootProf Q j a = (fun _ => true) ∨ rootProf Q j a = g := by
  have := and_node_iff fun y => !Q y
  constructor
  · rintro ⟨f, hf⟩ j
    obtain ⟨g, hg⟩ := this.1 ⟨fun j a => !f j a, fun y => by simpa using (hf y).not⟩ j
    exact ⟨fun z => !g z, fun a => (hg a).imp (fun h => funext fun z => by simpa [childProf] using congrFun h z)
      fun h => funext fun z => by simp [← h, childProf]⟩
  · intro h
    obtain ⟨f, hf⟩ := this.2 fun j => by
      obtain ⟨g, hg⟩ := h j
      exact ⟨fun z => !g z, fun a => (hg a).imp (fun h => funext fun z => by simpa [childProf] using congrFun h z)
        fun h => funext fun z => by simp [← h, childProf]⟩
    exact ⟨fun j a => !f j a, fun y => by simpa using (hf y).not⟩

theorem xor_node_iff :
    (∃ f : ∀ j, Y j → Bool, ∀ y, Q y = true ↔ Odd (∑ j, (f j (y j)).toNat)) ↔
      ∀ j, ∃ g, ∀ a, rootProf Q j a = g ∨ rootProf Q j a = fun z => !g z := by
  constructor
  · rintro ⟨f, hf⟩ j
    refine ⟨fun z => decide (Odd (∑ i ∈ Finset.univ.erase j, (f i (z i)).toNat)), fun a => ?_⟩
    have key z : Q (Function.update z j a) = true ↔
        Odd ((f j a).toNat + ∑ i ∈ Finset.univ.erase j, (f i (z i)).toNat) := by
      rw [hf, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
      rw [Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
    cases h : f j a
    · exact .inl (funext fun z => Bool.eq_iff_iff.2 (by simpa [h, childProf] using key z))
    · exact .inr (funext fun z => Bool.eq_iff_iff.2 (by
        simpa [h, childProf, Nat.odd_add, add_comm] using key z))
  · intro h
    choose g hg using h
    classical
    by_cases hQ : ∃ b, Q b = false
    swap
    · refine ⟨fun j _ => decide (j = Classical.arbitrary J), fun y => ?_⟩
      simp [Bool.toNat, not_exists.1 hQ y]
    obtain ⟨b, hb⟩ := hQ
    have step j a z : Q (Function.update z j a) =
        xor (decide (rootProf Q j a ≠ rootProf Q j (b j))) (Q (Function.update z j (b j))) := by
      by_cases e : rootProf Q j a = rootProf Q j (b j)
      · simpa [e, childProf] using congrFun e z
      · have : rootProf Q j a = fun z => !rootProf Q j (b j) z := by
          rcases hg j a with h | h <;> rcases hg j (b j) with h' | h' <;>
            first | exact absurd (h.trans h'.symm) e | (rw [h, h']; done) | (rw [h, h']; simp)
        simpa [e, childProf] using congrFun this z
    refine ⟨fun j a => decide (rootProf Q j a ≠ rootProf Q j (b j)), fun y => ?_⟩
    have key (s : Finset J) : Q (s.piecewise y b) = true ↔
        Odd (∑ j ∈ s, (decide (rootProf Q j (y j) ≠ rootProf Q j (b j))).toNat) := by
      induction s using Finset.induction_on with
      | empty => simp [hb]
      | insert j s hj ih =>
        have e : Function.update (s.piecewise y b) j (b j) = s.piecewise y b := by
          rw [← Finset.piecewise_eq_of_notMem s y b hj, Function.update_eq_self]
        rw [Finset.piecewise_insert, step, e, Finset.sum_insert hj, Nat.odd_add, ← Nat.not_odd_iff_even, ← ih]
        cases decide (rootProf Q j (y j) ≠ rootProf Q j (b j)) <;> cases Q (s.piecewise y b) <;> decide
    simpa using key Finset.univ

end Cascade.Form.Splits.ProfileTrees

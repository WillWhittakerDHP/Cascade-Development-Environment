import CascadeMemory.Form.Splits.Closure.GateTreeExistence
import CascadeMemory.Form.Splits.NodeGates

/-!
# Exclusive-or splittings of a criterion on a free product

With finitely many coordinates, at least one, the groupings along which a criterion is an exclusive or of
conditions on the groups have a finest member (`exists_finest_xor`), and the conditions are unique up to complement
(`XorPresents.unique`).  If every coordinate is essential, a proper exclusive or excludes a proper
conjunction and a proper disjunction (`eq_top_of_side_xor`).  So the gate at the root (AND, OR, XOR or
none), its finest grouping and, up to complementing the parts of an exclusive or, its parts are
determined.  The whole decomposition is the tree of `existsUnique_xorTree`; `existsUnique_gateTree` is the
one for AND and OR alone.  Parity is no conjunction or disjunction along a proper grouping (`parity_prime`) and is an
exclusive or across every cut (`parity_sum`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.Closure

open Cascade.DutyAssignment.Contribution (Equipped)

variable {ι : Type} {X : ι → Type}

/-- `f` presents `C` as an exclusive or of one condition on each group of `r`; meant for
finitely many groups. -/
def XorPresents (r : Setoid ι) (C : Set (∀ i, X i))
    (f : ∀ k : Quotient r, (∀ i : {i // Quotient.mk r i = k}, X i.1) → Bool) : Prop :=
  ∀ x, x ∈ C ↔ Odd (∑ᶠ k, (f k (onBlock k x)).toNat)

/-- `C` is an exclusive or of conditions on the groups of `r`. -/
def XorSplits (r : Setoid ι) (C : Set (∀ i, X i)) : Prop := ∃ f, XorPresents r C f

/-- Whether a change within one group changes the verdict does not depend on the other groups. -/
def UniformChange (r : Setoid ι) (C : Set (∀ i, X i)) : Prop :=
  ∀ (i : ι) (x x' z z' : ∀ i, X i), (∀ j, ¬ r i j → x j = x' j ∧ z j = z' j) →
    (∀ j, r i j → x j = z j ∧ x' j = z' j) → ((x ∈ C ↔ x' ∈ C) ↔ (z ∈ C ↔ z' ∈ C))

variable {r s : Setoid ι} {C : Set (∀ i, X i)}

theorem patch_onBlock (k : Quotient r) {x x' : ∀ i, X i} (h : ∀ i, Quotient.mk r i ≠ k → x i = x' i) :
    patch k (onBlock k x') x = x' := funext fun i => by
  by_cases hi : Quotient.mk r i = k
  · simp [patch, hi, onBlock]
  · rw [patch_of_ne _ _ hi, h i hi]

section Finite

variable [Finite ι]

theorem XorPresents.patch_mem {f} (hf : XorPresents r C f) (k : Quotient r) (c : ∀ i, X i) :
    ∃ b, ∀ e, patch k e c ∈ C ↔ f k e ≠ b := by
  classical
  have := Fintype.ofFinite (Quotient r)
  refine ⟨decide (Odd (∑ l ∈ Finset.univ.erase k, (f l (onBlock l c)).toNat)), fun e => ?_⟩
  rw [hf, finsum_eq_sum_of_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), patch_self,
    Finset.sum_congr rfl fun l hl => by rw [show onBlock l (patch k e c) = onBlock l c from
      funext fun i => patch_of_ne _ _ (by rw [i.2]; exact Finset.ne_of_mem_erase hl)], Nat.odd_add]
  cases f k e <;> simp [← Nat.not_odd_iff_even]

theorem XorPresents.unique {f f'} (hf : XorPresents r C f) (hf' : XorPresents r C f') (c : ∀ i, X i)
    (k : Quotient r) : f k = f' k ∨ f k = fun e => !f' k e := by
  obtain ⟨b, hb⟩ := hf.patch_mem k c
  obtain ⟨b', hb'⟩ := hf'.patch_mem k c
  have h e := (hb e).symm.trans (hb' e)
  cases b <;> cases b' <;>
    first
    | exact .inl (funext fun e => by simpa using h e)
    | exact .inr (funext fun e => by simpa using h e)

theorem XorPresents.equipped {f} (hf : XorPresents r C f) {k : Quotient r}
    (i : {i // Quotient.mk r i = k}) (hi : Equipped Set.univ C i.1) :
    Equipped Set.univ {e | f k e = true} i := by
  obtain ⟨x, -, hx, y, -, hxy, hy⟩ := hi
  obtain ⟨b, hb⟩ := hf.patch_mem k x
  have h1 := hb (onBlock k x)
  have h2 := hb (onBlock k y)
  rw [patch_onBlock k fun _ _ => rfl] at h1
  rw [patch_onBlock k fun j hj => hxy j fun e => hj (e ▸ i.2)] at h2
  have e1 : ∀ j, j ≠ i → onBlock k x j = onBlock k y j := fun j hj => hxy j.1 fun e => hj (Subtype.ext e)
  cases h : f k (onBlock k x)
  · exact ⟨_, trivial, by grind, onBlock k x, trivial, fun j hj => (e1 j hj).symm, by simp [h]⟩
  · exact ⟨_, trivial, h, onBlock k y, trivial, e1, by grind⟩

theorem xorSplits_iff [Nonempty ι] : XorSplits r C ↔ UniformChange r C := by
  classical
  constructor
  · rintro ⟨f, hf⟩ i x x' z z' h h'
    have hk j (hj : Quotient.mk r j ≠ Quotient.mk r i) : ¬ r i j := fun e => hj (Quotient.sound e).symm
    obtain ⟨b, hb⟩ := hf.patch_mem (Quotient.mk r i) x
    obtain ⟨b', hb'⟩ := hf.patch_mem (Quotient.mk r i) z
    have e1 := hb (onBlock _ x)
    have e2 := hb (onBlock _ x')
    have e3 := hb' (onBlock _ z)
    have e4 := hb' (onBlock _ z')
    rw [patch_onBlock _ fun _ _ => rfl] at e1 e3
    rw [patch_onBlock _ fun j hj => (h j (hk j hj)).1] at e2
    rw [patch_onBlock _ fun j hj => (h j (hk j hj)).2] at e4
    rw [show onBlock (Quotient.mk r i) z = onBlock _ x from
      funext fun j => (h' j (Quotient.exact j.2.symm)).1.symm] at e3
    rw [show onBlock (Quotient.mk r i) z' = onBlock _ x' from
      funext fun j => (h' j (Quotient.exact j.2.symm)).2.symm] at e4
    rw [e1, e2, e3, e4]
    generalize f _ (onBlock _ x) = p, f _ (onBlock _ x') = q
    cases b <;> cases b' <;> cases p <;> cases q <;> decide
  · intro h
    have := Fintype.ofFinite (Quotient r)
    let u (y : ∀ k : Quotient r, ∀ i : {i // Quotient.mk r i = k}, X i.1) : ∀ i, X i :=
      fun i => y _ ⟨i, rfl⟩
    have hu (y) (k : Quotient r) (a) (j : ι) (e : Quotient.mk r j = k) :
        u (Function.update y k a) j = a ⟨j, e⟩ := by subst e; simp [u]
    have : Nonempty (Quotient r) := ‹Nonempty ι›.map (Quotient.mk r)
    have hp (k : Quotient r) :
        ∃ g, ∀ a, ProfileTrees.rootProf (fun y => decide (u y ∈ C)) k a = g ∨
          ProfileTrees.rootProf (fun y => decide (u y ∈ C)) k a = fun z => !g z := by
      rcases isEmpty_or_nonempty (∀ i : {i // Quotient.mk r i = k}, X i.1) with hY | ⟨⟨a₀⟩⟩
      · exact ⟨fun _ => false, isEmptyElim⟩
      refine ⟨ProfileTrees.rootProf (fun y => decide (u y ∈ C)) k a₀, fun a => ?_⟩
      obtain ⟨i, rfl⟩ := Quotient.exists_rep k
      have key y z := h i (u (Function.update y _ a)) (u (Function.update y _ a₀))
        (u (Function.update z _ a)) (u (Function.update z _ a₀))
        (fun j hj => by
          have : Quotient.mk r j ≠ Quotient.mk r i := fun e => hj (Quotient.exact e.symm)
          simp [u, Function.update_of_ne this])
        fun j hj => by simp only [hu _ _ _ j (Quotient.sound hj).symm, and_self]
      by_cases hz : ∃ z, u (Function.update z _ a) ∈ C ↔ u (Function.update z _ a₀) ∈ C
      · obtain ⟨z, hz⟩ := hz
        exact .inl (funext fun y => decide_eq_decide.2 ((key y z).2 hz))
      · rw [not_exists] at hz
        refine .inr (funext fun y => ?_)
        have := hz y
        simp only [ProfileTrees.rootProf, ProfileTrees.childProf]
        by_cases h1 : u (Function.update y _ a) ∈ C <;> by_cases h2 : u (Function.update y _ a₀) ∈ C <;>
          simp_all
    obtain ⟨f, hf⟩ := (ProfileTrees.xor_node_iff fun y => decide (u y ∈ C)).2 hp
    refine ⟨f, fun x => ?_⟩
    have := hf fun k => onBlock k x
    rw [decide_eq_true_iff] at this
    rwa [finsum_eq_sum_of_fintype]

omit [Finite ι] in
theorem uniformChange_inf (hr : UniformChange r C) (hs : UniformChange s C) :
    UniformChange (r ⊓ s) C := by
  classical
  intro i x x' z z' h h'
  have h (j) (hj : ¬ (r i j ∧ s i j)) := h j hj
  have h' (j) (hj : r i j ∧ s i j) := h' j hj
  refine (hr i x x' (fun j => if r i j then x j else z j) (fun j => if r i j then x' j else z' j)
    ?_ ?_).trans (hs i _ _ z z' ?_ ?_) <;> intro j hj <;> by_cases hj' : r i j <;> grind

theorem exists_finest_xor [Nonempty ι] (C : Set (∀ i, X i)) :
    ∃ r, XorSplits r C ∧ ∀ s, XorSplits s C → r ≤ s := by
  simp only [xorSplits_iff]
  have top : UniformChange ⊤ C := fun i x x' z z' _ h => by
    rw [show x = z from funext fun j => (h j trivial).1, show x' = z' from funext fun j => (h j trivial).2]
  obtain ⟨r, -, hr⟩ := exists_minimal_le_of_wellFoundedLT (fun r : Setoid ι => UniformChange r C) ⊤ top
  exact ⟨r, hr.prop, fun s hs => hr.eq_of_le (uniformChange_inf hr.prop hs) inf_le_left ▸ inf_le_right⟩

theorem eq_top_of_side_xor (hC : ∀ i, Equipped Set.univ C i) {g : Bool} (hr : SplitsS r (side g C))
    (hs : XorSplits s C) : r = ⊤ ∨ s = ⊤ := by
  refine eq_top_or_eq_top fun i j => ?_
  have : Nonempty ι := ⟨i⟩
  by_contra! h
  obtain ⟨z, hz, u, hu, v, hv, w, hw, hzu, hzv, hwu, hwv⟩ := exists_square (Γ := Set.univ)
    (fun _ _ => trivial) ((relSplits_univ_iff _ _).2 hr) (equipped_side g (hC i)) (equipped_side g (hC j)) h.1
  have := xorSplits_iff.1 hs i z u v w
    (fun l hl => have : l ≠ i := fun e => hl (e ▸ s.refl _); ⟨(hzu l this).symm, (hwv l this).symm⟩)
    fun l hl => have : l ≠ j := fun e => h.2 (e ▸ hl); ⟨(hzv l this).symm, (hwu l this).symm⟩
  have hz := hz.2; have hu := hu.2; have hv := hv.2; have hw := hw.2
  cases g <;> simp_all [side]

end Finite

/-! ### Parity -/

section Parity

variable {A B : Type} [Fintype A] [Fintype B]

/-- An odd number of the bits hold. -/
def parity (x : A → Bool) : Bool := decide (Odd (∑ i, (x i).toNat))

theorem parity_sum (u : A → Bool) (v : B → Bool) : parity (Sum.elim u v) = xor (parity u) (parity v) := by
  simp only [parity, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Nat.odd_add,
    ← Nat.not_odd_iff_even]
  by_cases h : Odd (∑ i, (u i).toNat) <;> by_cases h' : Odd (∑ i, (v i).toNat) <;> simp [h, h']

theorem parity_update [DecidableEq A] (x : A → Bool) (i : A) :
    parity (Function.update x i (!x i)) = !parity x := by
  simp only [parity, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
  rw [Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  cases x i <;> simp [add_comm 1, Nat.odd_add_one, -Nat.not_odd_iff_even]

theorem parity_prime : Prime {x : A → Bool | parity x = true} := by
  classical
  intro g r hr
  have hC (i : A) : Equipped Set.univ {x : A → Bool | parity x = true} i := by
    let x : A → Bool := fun _ => false
    have h0 : parity x = false := by simp [parity, x]
    exact ⟨Function.update x i (!x i), trivial, by simp [parity_update, h0], x, trivial,
      fun j hj => Function.update_of_ne hj _ _, by simp [h0]⟩
  by_cases hA : Nonempty A
  swap
  · exact Setoid.ext fun i => (hA ⟨i⟩).elim
  have hx : XorSplits ⊥ {x : A → Bool | parity x = true} := xorSplits_iff.2 fun i x x' z z' h h' => by
    have key {x x' : A → Bool} (h : ∀ j, j ≠ i → x j = x' j) :
        (parity x = true ↔ parity x' = true) ↔ x i = x' i := by
      by_cases e : x i = x' i
      · rw [show x = x' from funext fun j => by by_cases hj : j = i <;> simp_all]; simp
      · rw [show x' = Function.update x i (!x i) from funext fun j => by
          by_cases hj : j = i
          · subst hj; cases h1 : x j <;> cases h2 : x' j <;> simp_all
          · simp [hj, h j hj], parity_update]
        cases parity x <;> simp
    simp only [Set.mem_setOf_eq]
    rw [key fun j hj => (h j fun e => hj e.symm).1, key fun j hj => (h j fun e => hj e.symm).2,
      (h' i rfl).1, (h' i rfl).2]
  refine (eq_top_of_side_xor hC hr hx).elim id fun h => Setoid.ext fun i j => ⟨fun _ => trivial, fun _ => ?_⟩
  obtain rfl : i = j := show (⊥ : Setoid A) i j from h ▸ trivial
  exact r.refl i

end Parity

end Cascade.Form.Splits.Closure

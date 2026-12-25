import CascadeMemory.Assembly.Ports.ContactReadings
import CascadeMemory.Assembly.Ports.ThresholdElement
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Members displaced together by one position, under a common load

A position `p` in a module displaces the member `i` by `A i p`, where `A i` is a linear form, and the law `S i` relates
that displacement to the force that the member takes.  The forces `R i` balance the load `w` when `∑ i, R i • A i = w`
(`balancedStates`).  For a rigid beam on supports at the sites `x i`, the position is a height and a slope, `A i` is
`v + x i * θ`, and the balance is that of forces and of moments.

If all laws are nondecreasing:
* in two states under one load each member has the same force or the same displacement
  (`force_eq_or_displacement_eq`);
* the positions and the force distributions of the states can be combined freely (`balancedStates_eq_prod`);
* a member whose law gives one force at each displacement has the same force in all states (`force_unique`), and
  one whose law gives one displacement at each force has the same displacement (`displacement_unique`).

A one-sided contact with gap `g` and flexibility `c ≥ 0` is nondecreasing (`nondecreasing_contact`).  For `c > 0` its
force at each displacement is that of a contact of stiffness `c⁻¹` (`contact_eq_contactLoad`), and for `c = 0` it is the
element `threshold g` (`contact_zero`). A contact loaded in one state has the same displacement in all
(`contact_displacement_unique`), and if `c > 0` for every member, the forces are determined by the load
(`contact_forces_unique`). So the position is determined if the contacts loaded in
some state distinguish positions (`contact_position_unique`). Neither hypothesis can be dropped: with three contacts
under a beam, a load over an end support leaves the position open (`position_open`), and rigid contacts leave the
forces open (`rigid_forces_open`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

section General

variable {K P ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup P] [Module K P] [Fintype ι]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The positions with forces that the laws `S i` permit at the displacements `A i p` and that balance the load `w`. -/
def balancedStates (S : ι → Set (K × K)) (A : ι → P →ₗ[K] K) (w : P →ₗ[K] K) : Set (P × (ι → K)) :=
  {m | ∑ i, m.2 i • A i = w ∧ ∀ i, (A i m.1, m.2 i) ∈ S i}

variable {S : ι → Set (K × K)} {A : ι → P →ₗ[K] K} {w : P →ₗ[K] K} {m m' : P × (ι → K)}

theorem force_eq_or_displacement_eq (hS : ∀ i, Nondecreasing (S i)) (hm : m ∈ balancedStates S A w)
    (hm' : m' ∈ balancedStates S A w) (i : ι) : m.2 i = m'.2 i ∨ A i m.1 = A i m'.1 := by
  have h0 : ∑ i, (m.2 i - m'.2 i) * (A i m.1 - A i m'.1) = 0 := by
    have h := LinearMap.congr_fun (hm.1.trans hm'.1.symm) (m.1 - m'.1)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_sub] at h
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    linear_combination h
  have hn : ∀ i ∈ Finset.univ, 0 ≤ (m.2 i - m'.2 i) * (A i m.1 - A i m'.1) := fun i _ => by
    rcases lt_trichotomy (A i m.1) (A i m'.1) with h | h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hS i _ (hm.2 i) _ (hm'.2 i) h)) (sub_nonpos.2 h.le)
    · rw [h, sub_self, mul_zero]
    · exact mul_nonneg (sub_nonneg.2 (hS i _ (hm'.2 i) _ (hm.2 i) h)) (sub_nonneg.2 h.le)
  exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hn).1 h0 i (Finset.mem_univ i))).imp
    sub_eq_zero.1 sub_eq_zero.1

theorem balancedStates_eq_prod (hS : ∀ i, Nondecreasing (S i)) :
    balancedStates S A w = (Prod.fst '' balancedStates S A w) ×ˢ (Prod.snd '' balancedStates S A w) := by
  refine Set.Subset.antisymm (fun m hm => ⟨⟨m, hm, rfl⟩, m, hm, rfl⟩) ?_
  rintro ⟨_, _⟩ ⟨⟨m, hm, rfl⟩, m', hm', rfl⟩
  refine ⟨hm'.1, fun i => ?_⟩
  rcases force_eq_or_displacement_eq hS hm hm' i with h | h
  · exact h ▸ hm.2 i
  · exact h ▸ hm'.2 i

theorem force_unique (hS : ∀ i, Nondecreasing (S i)) (hm : m ∈ balancedStates S A w)
    (hm' : m' ∈ balancedStates S A w) {i : ι} (hi : (S i).InjOn Prod.fst) : m.2 i = m'.2 i :=
  (force_eq_or_displacement_eq hS hm hm' i).elim id fun h => congrArg Prod.snd (hi (hm.2 i) (hm'.2 i) h)

theorem displacement_unique (hS : ∀ i, Nondecreasing (S i)) (hm : m ∈ balancedStates S A w)
    (hm' : m' ∈ balancedStates S A w) {i : ι} (hi : (S i).InjOn Prod.snd) : A i m.1 = A i m'.1 :=
  (force_eq_or_displacement_eq hS hm hm' i).elim (fun h => congrArg Prod.fst (hi (hm.2 i) (hm'.2 i) h)) id

/-! ## One-sided contacts -/

omit [IsStrictOrderedRing K] in
/-- Displacements and forces of a contact: no force up to the gap `g`, and a positive force `R` at the displacement
`g + c * R`. -/
def contact (g c : K) : Set (K × K) := {q | (q.2 = 0 ∧ q.1 ≤ g) ∨ (0 < q.2 ∧ q.1 = g + c * q.2)}

variable {g c : ι → K}

theorem nondecreasing_contact {g c : K} (hc : 0 ≤ c) : Nondecreasing (contact g c) := by
  intro q h q' h' hv
  rcases h with ⟨h0, -⟩ | ⟨hR, h⟩ <;> rcases h' with ⟨h0', h'⟩ | ⟨hR', h'⟩
  · rw [h0, h0']
  · exact h0.le.trans hR'.le
  · exact absurd (hv.trans_le h') (h ▸ (le_add_of_nonneg_right (mul_nonneg hc hR.le)).not_gt)
  · rw [h, h'] at hv
    exact (lt_of_mul_lt_mul_left (lt_of_add_lt_add_left hv) hc).le

omit [IsStrictOrderedRing K] in
theorem contact_zero (g : K) : contact g 0 = threshold g := by
  ext q
  simp [contact, threshold]

theorem contact_eq_contactLoad {g c : K} (hc : 0 < c) : contact g c = {q | q.2 = contactLoad c⁻¹ g q.1} := by
  ext ⟨s, R⟩
  simp only [contact, Set.mem_setOf_eq]
  rcases le_or_gt s g with h | h
  · rw [contactLoad_of_ge h]
    exact ⟨fun H => H.elim (·.1) fun H => by linarith [mul_pos hc H.1], fun H => .inl ⟨H, h⟩⟩
  · rw [contactLoad_of_le h.le, eq_inv_mul_iff_mul_eq₀ hc.ne']
    refine ⟨fun H => H.elim (fun H => absurd H.2 h.not_ge) fun H => by linarith, fun H => .inr ⟨?_, by linarith⟩⟩
    exact pos_of_mul_pos_right (H ▸ sub_pos.2 h) hc.le

theorem contact_injOn_fst {g c : K} (hc : 0 < c) : (contact g c).InjOn Prod.fst := by
  rw [contact_eq_contactLoad hc]
  intro q h q' h' e
  exact Prod.ext e (h.trans ((congrArg _ e).trans h'.symm))

theorem contact_forces_unique (hc : ∀ i, 0 < c i) (hm : m ∈ balancedStates (fun i => contact (g i) (c i)) A w)
    (hm' : m' ∈ balancedStates (fun i => contact (g i) (c i)) A w) : m.2 = m'.2 :=
  funext fun i => force_unique (fun i => nondecreasing_contact (hc i).le) hm hm' (contact_injOn_fst (hc i))

theorem contact_displacement_unique (hc : ∀ i, 0 ≤ c i)
    (hm : m ∈ balancedStates (fun i => contact (g i) (c i)) A w)
    (hm' : m' ∈ balancedStates (fun i => contact (g i) (c i)) A w) {i : ι} (hi : 0 < m.2 i) :
    A i m.1 = A i m'.1 := by
  refine (force_eq_or_displacement_eq (fun i => nondecreasing_contact (hc i)) hm hm' i).elim (fun h => ?_) id
  have e := ((hm.2 i).resolve_left fun h => hi.ne' h.1).2
  have e' := ((hm'.2 i).resolve_left fun h' => hi.ne' (h.trans h'.1)).2
  exact e.trans ((congrArg (fun R => g i + c i * R) h).trans e'.symm)

theorem contact_position_unique (hc : ∀ i, 0 ≤ c i) (hm : m ∈ balancedStates (fun i => contact (g i) (c i)) A w)
    (hm' : m' ∈ balancedStates (fun i => contact (g i) (c i)) A w)
    (hA : ∀ p, (∀ i, 0 < m.2 i → A i p = 0) → p = 0) : m.1 = m'.1 :=
  sub_eq_zero.1 (hA _ fun i hi => by rw [map_sub, contact_displacement_unique hc hm hm' hi, sub_self])

end General

/-! ## A beam on three contacts -/

namespace Examples.ThreeContacts

/-- The displacement at the site `x`, for the height and the slope of a beam. -/
def site (x : ℚ) : ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ + x • LinearMap.snd ℚ ℚ ℚ

/-- The sites `-1`, `0`, `1`. -/
def A (i : Fin 3) : ℚ × ℚ →ₗ[ℚ] ℚ := site (![-1, 0, 1] i)

theorem position_open :
    ((0, -1), ![1, 0, 0]) ∈ balancedStates (fun _ => contact 0 1) A (site (-1)) ∧
      ((-1, -2), ![1, 0, 0]) ∈ balancedStates (fun _ => contact 0 1) A (site (-1)) := by
  refine ⟨⟨?_, fun i => ?_⟩, ?_, fun i => ?_⟩
  · simp [Fin.sum_univ_three, A]
  · fin_cases i <;> norm_num [contact, A, site]
  · simp [Fin.sum_univ_three, A]
  · fin_cases i <;> norm_num [contact, A, site]

theorem rigid_forces_open :
    (0, ![0, 2, 0]) ∈ balancedStates (fun _ => contact 0 0) A ((2 : ℚ) • site 0) ∧
      (0, ![1, 0, 1]) ∈ balancedStates (fun _ => contact 0 0) A ((2 : ℚ) • site 0) := by
  refine ⟨⟨?_, fun i => ?_⟩, ?_, fun i => ?_⟩
  · simp [Fin.sum_univ_three, A]
  · fin_cases i <;> norm_num [contact, A, site]
  · ext <;> norm_num [Fin.sum_univ_three, A, site]
  · fin_cases i <;> norm_num [contact, A, site]

end Examples.ThreeContacts

end Cascade.Assembly.Ports

import Mathlib.Data.Set.Subsingleton

/-!
# Misreading the address of a report

A report is addressed to a role or to a constituent, and to one quantity there.  A claim is an address with the set of
values it allows there.  Two claims say the same, under every assignment of values, iff they allow the same values and,
unless they allow none or all, their addresses name one bearer and one quantity (`sameClaim_iff`).  So claims that allow
different values differ at every pair of addresses.

A report of one value allows only that value.  When there are at least two values, reading it at another address imposes
the same constraint, under every assignment of values, iff both addresses name one bearer and one quantity
(`sameConstraint_iff`).  When there are also at least two constituents, two addresses impose the same constraint under
every occupancy iff they are equal (`forall_sameConstraint_iff_eq`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.Misaddressing

variable {R K Q V : Type}

/-- The value found at an address: quantity `a.2` of the constituent `a.1` names, directly or as the
occupant of a role under `occ`. -/
def reading (occ : R → K) (c : K → Q → V) (a : (R ⊕ K) × Q) : V := c (Sum.elim occ id a.1) a.2

theorem sameClaim_iff (occ : R → K) (a b : (R ⊕ K) × Q) (P P' : Set V) :
    (∀ c, reading occ c a ∈ P ↔ reading occ c b ∈ P') ↔
      P = P' ∧ (P = ∅ ∨ P = Set.univ ∨ Sum.elim occ id a.1 = Sum.elim occ id b.1 ∧ a.2 = b.2) := by
  classical
  constructor
  · intro h
    obtain rfl : P = P' := Set.ext fun v => h fun _ _ => v
    refine ⟨rfl, or_iff_not_imp_left.2 fun h0 => or_iff_not_imp_left.2 fun h1 => ?_⟩
    obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.2 h0
    obtain ⟨w, hw⟩ := (Set.ne_univ_iff_exists_notMem P).1 h1
    by_contra hab
    have := h fun k q => if Sum.elim occ id a.1 = k ∧ a.2 = q then v else w
    simp [reading, hab, hv, hw] at this
  · rintro ⟨rfl, rfl | rfl | ⟨h1, h2⟩⟩ c
    · simp
    · simp
    · simp [reading, h1, h2]

theorem sameConstraint_iff [Nontrivial V] (occ : R → K) (a b : (R ⊕ K) × Q) (v : V) :
    (∀ c, reading occ c a = v ↔ reading occ c b = v) ↔
      Sum.elim occ id a.1 = Sum.elim occ id b.1 ∧ a.2 = b.2 := by
  simpa [Set.singleton_ne_univ] using sameClaim_iff occ a b {v} {v}

theorem forall_sameConstraint_iff_eq [Nontrivial K] [Nontrivial V] (a b : (R ⊕ K) × Q) (v : V) :
    (∀ (occ : R → K) (c : K → Q → V), reading occ c a = v ↔ reading occ c b = v) ↔ a = b := by
  classical
  refine ⟨fun h => ?_, fun h _ _ => by rw [h]⟩
  simp only [sameConstraint_iff] at h
  obtain ⟨k₀⟩ : Nonempty K := inferInstance
  refine Prod.ext ?_ (h fun _ => k₀).2
  replace h := fun occ => (h occ).1
  rcases a with ⟨r | k, _⟩ <;> rcases b with ⟨r' | k', _⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at h ⊢
  · by_contra hr
    obtain ⟨k₁, hk⟩ := exists_ne k₀
    exact hk (by simpa [show r' ≠ r from fun e => hr (e ▸ rfl)] using h (Function.update (fun _ => k₀) r k₁))
  · obtain ⟨k₁, hk⟩ := exists_ne k'
    exact absurd (h fun _ => k₁) hk
  · obtain ⟨k₁, hk⟩ := exists_ne k
    exact absurd (h fun _ => k₁).symm hk
  · rw [h fun _ => k₀]

end Cascade.Organization.Occupancy.Misaddressing

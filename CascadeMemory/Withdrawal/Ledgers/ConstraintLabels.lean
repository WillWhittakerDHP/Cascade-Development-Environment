import Cascade.Support

/-!
# What the answers at every set of sources keep of the constraints' labels

A premise `p` holds under the sets of sources in `ℓ p`, its label.  The sets of sources under which the answer `a` is
not possible are found by taking, for every case with answer `a`, the union of the labels of the premises that exclude
the case, and intersecting over these cases (`excluded_label`).  Two labelled systems of premises over one base leave
the same answers possible at every set of sources exactly when these intersections agree for every answer
(`profile_eq_iff_labels`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Ledgers

open Support (fam)

variable {P P' M A Src : Type} (base : Set M) (prem : P → M → Prop) (prem' : P' → M → Prop) (q : M → A)
  (ℓ : P → Set (Set Src)) (ℓ' : P' → Set (Set Src))

theorem excluded_label (a : A) :
    {B | a ∉ q '' fam base prem {p | B ∈ ℓ p}} = ⋂ m ∈ base ∩ q ⁻¹' {a}, ⋃ p ∈ {p | ¬ prem p m}, ℓ p := by
  ext B
  simp only [fam, Set.mem_image, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff,
    Set.mem_preimage, Set.mem_singleton_iff, not_exists, not_and, exists_prop]
  exact ⟨fun h m hm => by_contra fun hn => h m ⟨hm.1, fun p hp => by_contra fun hx => hn ⟨p, hx, hp⟩⟩ hm.2,
    fun h m hm ha => let ⟨p, hx, hp⟩ := h m ⟨hm.1, ha⟩; hx (hm.2 p hp)⟩

theorem profile_eq_iff_labels :
    (∀ B, q '' fam base prem {p | B ∈ ℓ p} = q '' fam base prem' {p | B ∈ ℓ' p}) ↔
      ∀ a, ⋂ m ∈ base ∩ q ⁻¹' {a}, ⋃ p ∈ {p | ¬ prem p m}, ℓ p =
        ⋂ m ∈ base ∩ q ⁻¹' {a}, ⋃ p ∈ {p | ¬ prem' p m}, ℓ' p := by
  simp only [← excluded_label base prem q ℓ, ← excluded_label base prem' q ℓ']
  refine ⟨fun h a => by simp only [h], fun h B => Set.ext fun a => ?_⟩
  exact not_iff_not.1 (Set.ext_iff.1 (h a) B)

end Cascade.Withdrawal.Ledgers

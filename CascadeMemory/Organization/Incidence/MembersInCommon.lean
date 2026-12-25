import CascadeMemory.Organization.Correspondence.PairLawForms

/-!
# When `k` participants lie together in at most one whole

For finite `k`, any `k` distinct participants lie together in at most one whole exactly when two distinct wholes always
have fewer than `k` participants in common.  So the condition holds exactly from `wholeBound` on, which is `⊤` when no
finite `k` serves; the pair law is the case `k = 2`.  When it holds
for `k`, the closure of a set of at least `k` participants is determined by the closures of the sets of exactly `k`
(`cl_eq_of_atMostOneWhole`, `cl_congr_of_atMostOneWhole`).  The closures of smaller sets are not
(`smaller_closures_free`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Incidence
open _root_.Organization.Incidence Correspondence.Wholes

variable {M W W' : Type}

/-- Any `k` distinct participants lie together in at most one whole. -/
def AtMostOneWhole (I : M → W → Prop) (k : ℕ) : Prop := ∀ K : Set M, K.encard = k → (up I K).Subsingleton

/-- The least `k` such that any `k` distinct participants lie together in at most one whole, and `⊤` if there is none:
one more than the most participants that two distinct wholes have in common, and `0` when there are
no two distinct wholes. -/
noncomputable def wholeBound (I : M → W → Prop) : ℕ∞ :=
  ⨆ (u : W) (v : W) (_ : u ≠ v), (fib I u ∩ fib I v).encard + 1

theorem atMostOneWhole_iff_encard (I : M → W → Prop) (k : ℕ) :
    AtMostOneWhole I k ↔ ∀ u v, u ≠ v → (fib I u ∩ fib I v).encard < k := by
  refine ⟨fun h u v hne => lt_of_not_ge fun hk => ?_, fun h K hK u hu v hv => by_contra fun hne => ?_⟩
  · obtain ⟨K, hK, e⟩ := Set.exists_subset_encard_eq hk
    exact hne (h K e (hK.trans Set.inter_subset_left) (hK.trans Set.inter_subset_right))
  · exact (h u v hne).not_ge (hK ▸ Set.encard_le_encard (Set.subset_inter hu hv))

theorem atMostOneWhole_iff (I : M → W → Prop) (k : ℕ) : AtMostOneWhole I k ↔ wholeBound I ≤ k := by
  simp only [atMostOneWhole_iff_encard, wholeBound, iSup_le_iff]
  exact forall₃_congr fun _ _ _ => (ENat.add_one_le_iff' (ENat.coe_ne_top k)).symm

theorem pairLaw_iff_atMostOneWhole (I : M → W → Prop) : PairLaw I ↔ AtMostOneWhole I 2 := by
  refine .trans ((pairLaw_tfae I).out 1 4) (.trans (forall₃_congr fun u v _ => ?_) (atMostOneWhole_iff_encard I 2).symm)
  rw [← Set.encard_le_one_iff_subsingleton, ← ENat.lt_add_one_iff ENat.one_ne_top]; norm_num

theorem cl_eq_of_atMostOneWhole {I : M → W → Prop} {k : ℕ} (h : AtMostOneWhole I k) {K U : Set M}
    (hK : K.encard = k) (hKU : K ⊆ U) :
    (U ⊆ cl I K → cl I U = cl I K) ∧ (¬ U ⊆ cl I K → cl I U = Set.univ) := by
  refine ⟨fun hU => ((cl_mono I hU).trans (cl_idem I K).le).antisymm (cl_mono I hKU), fun hU => ?_⟩
  refine Set.eq_univ_of_forall fun m w hw => (hU fun x hx v hv => ?_).elim
  exact h K hK (hKU.trans hw) hv ▸ hw hx

theorem cl_congr_of_atMostOneWhole {I : M → W → Prop} {J : M → W' → Prop} {k : ℕ} (hI : AtMostOneWhole I k)
    (hJ : AtMostOneWhole J k) (h : ∀ K : Set M, K.encard = k → cl I K = cl J K) {U : Set M} (hU : k ≤ U.encard) :
    cl I U = cl J U := by
  obtain ⟨K, hKU, hK⟩ := Set.exists_subset_encard_eq hU
  have i := cl_eq_of_atMostOneWhole hI hK hKU
  have j := cl_eq_of_atMostOneWhole hJ hK hKU
  rw [← h K hK] at j
  by_cases hc : U ⊆ cl I K
  · rw [i.1 hc, j.1 hc]
  · rw [i.2 hc, j.2 hc]

theorem smaller_closures_free : ∃ I J : Bool → Bool → Prop, wholeBound I = 2 ∧ wholeBound J = 2 ∧
    (∀ U : Set Bool, 2 ≤ U.encard → cl I U = cl J U) ∧ cl I {false} ≠ cl J {false} := by
  have bound (b : Bool) : wholeBound (fun m w : Bool => w = true ∨ m = b) = 2 := by
    have e : ∀ u v : Bool, u ≠ v → (fib (fun m w : Bool => w = true ∨ m = b) u ∩
        fib (fun m w : Bool => w = true ∨ m = b) v).encard = 1 := by
      intro u v h
      rw [Set.encard_eq_one]
      exact ⟨b, by cases u <;> cases v <;> simp_all [fib]⟩
    refine le_antisymm (iSup_le fun u => iSup_le fun v => iSup_le fun h => ?_)
      (le_iSup₂_of_le true false (le_iSup_of_le (by decide) ?_)) <;> rw [e _ _ (by decide +revert)] <;> norm_num
  refine ⟨_, _, bound false, bound true, fun U hU => ?_, fun h => ?_⟩
  · have : U = Set.univ := Set.eq_univ_of_forall fun x => by
      by_contra hx
      have : U ⊆ {!x} := fun y hy => by cases x <;> cases y <;> simp_all
      exact absurd (hU.trans (Set.encard_le_encard this)) (by simp)
    subst this
    exact (Set.univ_subset_iff.1 (cl_extensive _ _)).trans (Set.univ_subset_iff.1 (cl_extensive _ _)).symm
  · have : true ∈ cl (fun m w : Bool => w = true ∨ m = false) {false} := h ▸ fun _ _ => .inr rfl
    simpa using this false (by simp [up, fib])

end Cascade.Organization.Incidence

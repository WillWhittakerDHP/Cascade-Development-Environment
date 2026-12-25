import CascadeMemory.Agreement.ProfileTests.FiniteMatching
import CascadeMemory.Form.Splits.Hull.Reconstruction
import CascadeMemory.Form.Splits.Closure.Basic
import Mathlib.Topology.Separation.Basic
import Mathlib.Order.BooleanSubalgebra

/-!
# What finite joint observation determines is the closure

Let the answers to each question carry the discrete topology and families of answer vectors the product topology.
The vectors all of whose finite restrictions are realized by members of `F` form the closure of `F`
(`hull_finite_eq_closure`), which is also what the restrictions to finite sets of questions recover of `F`
(`recover_finite_eq_closure`).  So two families have the same finite joint restrictions iff they have the same closure
(`finite_restrictions_eq_iff`).

A family of Boolean profiles contains every family whose finite Boolean fields lie in its own iff it is closed
(`field_subset_forces_iff_isClosed`), as every finite family is; into a finite family, field inclusion is therefore
inclusion of the exact profiles (`field_subset_iff_of_finite`).  Equality of fields does not force equality of
families: two families have equal fields iff they have the same closure (`field_eq_iff_closure_eq`), so adding a profile
in the closure changes no field (`field_insert_eq_iff`, `allFeatures_mem_closure`).  A closed
family need not have a member that answers yes to every question some member answers yes (`possible_not_realized`).
A case added to a family changes some field of a Boolean algebra of questions iff one of the questions holds of it and
of no member (`field_insert_ne_iff`).
-/
set_option autoImplicit false

namespace Cascade.Agreement.ProfileTests
open Set Agreement.Rejoining.Reconstruction Form.Splits Form.Glue.Windows.JoinDependency

section Discrete
variable {I : Type} {A : I → Type} [∀ i, TopologicalSpace (A i)] [∀ i, DiscreteTopology (A i)]

theorem hull_finite_eq_closure (F : Set (∀ i, A i)) : LocalHull.H (fun s : Finset I => (s : Set I)) F = closure F := by
  ext a
  rw [mem_closure_iff]
  constructor
  · intro h U hU ha
    obtain ⟨s, u, hu, hs⟩ := isOpen_pi_iff.1 hU a ha
    obtain ⟨b, hb, e⟩ := h s
    exact ⟨b, hs fun i hi => e i hi ▸ (hu i hi).2, hb⟩
  · intro h s
    obtain ⟨b, hb, hF⟩ := h ((s : Set I).pi fun i => {a i})
      (isOpen_set_pi s.finite_toSet fun _ _ => isOpen_discrete _) fun _ _ => rfl
    exact ⟨b, hF, fun i hi => (hb i hi).symm⟩

theorem recover_finite_eq_closure (F : Set (∀ i, A i)) :
    R univ (fun s : Finset I => res (V := A) s) (E (fun s : Finset I => res (V := A) s) F) = closure F := by
  rw [← LocalHull.inter_hull_eq_R, univ_inter, hull_finite_eq_closure]

theorem finite_restrictions_eq_iff (F G : Set (∀ i, A i)) :
    (∀ s : Finset I, res (V := A) (s : Set I) '' F = res (V := A) (s : Set I) '' G) ↔ closure F = closure G := by
  rw [← recover_finite_eq_closure, ← recover_finite_eq_closure]
  refine ⟨fun h => congrArg _ (funext h), fun h s => ?_⟩
  have := congrArg (E fun s : Finset I => res (V := A) (s : Set I)) h
  rw [E_R_E (subset_univ _), E_R_E (subset_univ _)] at this
  exact congrFun this s

theorem finiteExclusion_iff_isClosed (F : Set (∀ i, A i)) : FiniteExclusion F ↔ IsClosed F := by
  rw [← closure_subset_iff_isClosed, ← hull_finite_eq_closure]
  refine forall_congr' fun x => not_imp_comm.trans (imp_congr_left ?_)
  simp [LocalHull.H, LocalHull.AgreeOn, eq_comm]

end Discrete

section Boolean
variable {I : Type}

theorem field_subset_iff_subset_closure (Γ Δ : Set (I → Bool)) :
    (∀ f g : Test I, field Γ f g ⊆ field Δ f g) ↔ Γ ⊆ closure Δ := by
  classical
  rw [field_subset_iff_finiteMatch, ← hull_finite_eq_closure]
  refine forall₂_congr fun p _ => ⟨fun h s => ?_, fun h is => ?_⟩
  · obtain ⟨q, hq, e⟩ := h s.toList
    exact ⟨q, hq, fun i hi => (e i (Finset.mem_toList.2 hi)).symm⟩
  · obtain ⟨q, hq, e⟩ := h is.toFinset
    exact ⟨q, hq, fun i hi => (e i (by simpa using hi)).symm⟩

theorem field_subset_forces_iff_isClosed (Δ : Set (I → Bool)) :
    (∀ Γ, (∀ f g : Test I, field Γ f g ⊆ field Δ f g) → Γ ⊆ Δ) ↔ IsClosed Δ := by
  simp only [field_subset_iff_subset_closure, ← closure_subset_iff_isClosed]
  exact ⟨fun h => h _ subset_rfl, fun h _ => (·.trans h)⟩

theorem field_subset_iff_of_finite {Γ Δ : Set (I → Bool)} (hΔ : Δ.Finite) :
    (∀ f g : Test I, field Γ f g ⊆ field Δ f g) ↔ Γ ⊆ Δ := by
  rw [field_subset_iff_subset_closure, hΔ.isClosed.closure_eq]

theorem field_eq_iff_closure_eq (Γ Δ : Set (I → Bool)) :
    (∀ f g : Test I, field Γ f g = field Δ f g) ↔ closure Γ = closure Δ := by
  simp only [subset_antisymm_iff, forall_and, field_subset_iff_subset_closure, isClosed_closure.closure_subset_iff]

theorem field_insert_eq_iff (p : I → Bool) (Δ : Set (I → Bool)) :
    (∀ f g : Test I, field (insert p Δ) f g = field Δ f g) ↔ p ∈ closure Δ := by
  simp only [subset_antisymm_iff, forall_and, field_subset_iff_subset_closure, insert_subset_iff, subset_closure,
    (subset_insert p Δ).trans subset_closure, and_true]

theorem allFeatures_mem_closure :
    let Δ := range fun n a : ℕ => decide (a < n)
    (fun _ => true) ∈ closure Δ ∧ (fun _ => true) ∉ Δ := by
  refine ⟨?_, ?_⟩
  · rw [← hull_finite_eq_closure]
    exact fun s => ⟨_, ⟨s.sup id + 1, rfl⟩, fun i hi => by simpa [Nat.lt_succ_iff] using Finset.le_sup (f := id) hi⟩
  · rintro ⟨n, h⟩
    simpa using congrFun h n

theorem possible_not_realized :
    ∃ Δ : Set (Bool → Bool), IsClosed Δ ∧ (∀ i, ∃ p ∈ Δ, p i = true) ∧ ¬ ∃ p ∈ Δ, ∀ i, p i = true :=
  ⟨{id, not}, (toFinite _).isClosed, by simp, by simp⟩

end Boolean

theorem field_insert_ne_iff {X : Type*} (L : BooleanSubalgebra (Set X)) (Δ : Set X) (p : X) :
    (∃ f ∈ L, ∃ g ∈ L, (· ∈ g) '' (insert p Δ ∩ f) ≠ (· ∈ g) '' (Δ ∩ f)) ↔ ∃ φ ∈ L, p ∈ φ ∧ Disjoint φ Δ := by
  constructor
  · rintro ⟨f, hf, g, hg, h⟩
    by_contra! hn
    refine h (Subset.antisymm ?_ (image_mono (inter_subset_inter_left _ (subset_insert _ _))))
    rintro _ ⟨x, ⟨rfl | hx, hxf⟩, rfl⟩
    · by_cases hxg : x ∈ g
      · obtain ⟨d, hd, hΔ⟩ := not_disjoint_iff.1 (hn _ (L.inf_mem hf hg) ⟨hxf, hxg⟩)
        exact ⟨d, ⟨hΔ, hd.1⟩, by simp [hd.2, hxg]⟩
      · obtain ⟨d, hd, hΔ⟩ := not_disjoint_iff.1 (hn _ (L.inf_mem hf (L.compl_mem hg)) ⟨hxf, hxg⟩)
        exact ⟨d, ⟨hΔ, hd.1⟩, by simpa [hxg] using hd.2⟩
    · exact ⟨x, ⟨hx, hxf⟩, rfl⟩
  · rintro ⟨φ, hφ, hp, hd⟩
    refine ⟨univ, L.top_mem, φ, hφ, fun h => ?_⟩
    obtain ⟨d, hdΔ, e⟩ := h.subset ⟨p, ⟨mem_insert _ _, trivial⟩, rfl⟩
    exact hd.le_bot ⟨(iff_of_eq e).2 hp, hdΔ.1⟩

end Cascade.Agreement.ProfileTests

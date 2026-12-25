import CascadeMemory.Support.Relevance.QuestionRelevance
import CascadeMemory.Withdrawal.FiniteReasons
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.Compact

/-!
# When there is a least determining set, and when a finite one

Any number of coordinates is allowed.

* On a graft-closed family of readings a least determining set exists iff the single flips determine the question, and
  then it is the set of flips (`isLeast_determines_iff`).
* On a compact set of readings, for the product of the discrete topologies, one finite set of coordinates determines
  the question iff at each reading some finite set of coordinates fixes the answer there
  (`exists_finite_determines_iff`).  With finitely many values at each coordinate this holds for all readings together
  (`exists_finite_determines_univ_iff`).
* Membership in a family `U` of sets is a question about which elements are present.  If `U` is closed upward and each
  member contains a minimal one, the least set that decides membership is the union of the minimal members
  (`isLeast_sUnion_grounds`).  The condition on `U` is not necessary: the sets that are infinite or contain a pair
  `{2n, 2n+1}` have a least deciding set (`isLeast_not_minComplete`).
* Membership and non-membership both have finite reasons iff membership does and there are finitely many minimal members
  (`compact_blocker_iff_finite_grounds`).
-/

set_option autoImplicit false

namespace Cascade.Support.Relevance

open Set Withdrawal Family.UpperSets.Boundary

section Least

variable {ι β γ : Type} [DecidableEq ι] {D : Set (ι → β)} {f : (ι → β) → γ}

theorem isLeast_determines_iff (hD : GraftClosed D) (F : Set ι) :
    IsLeast {F | Determines D f F} F ↔ Determines D f {i | Flip D f i} ∧ F = {i | Flip D f i} := by
  constructor
  · rintro ⟨hF, hl⟩
    have : F = {i | Flip D f i} := by
      refine Subset.antisymm (fun a ha => ?_) fun i hi => flip_mem_of_determines hF hi
      by_contra hn
      refine (hl (a := F \ {a}) (fun x hx y hy h => ?_) ha).2 rfl
      have hx' := hD x hx y hy a
      refine Eq.trans ?_ (hF _ hx' y hy fun i hi => ?_)
      · by_contra hne
        exact hn ⟨x, hx, _, hx', fun j hj => by simp [hj], hne⟩
      · by_cases e : i = a
        · subst e
          simp
        · simpa [e] using h i ⟨hi, e⟩
    exact ⟨this ▸ hF, this⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h, fun _ hE _ hi => flip_mem_of_determines hE hi⟩

end Least

section Compactness

variable {ι : Type} {V : ι → Type} {γ : Type}

theorem exists_finite_determines_iff [∀ i, TopologicalSpace (V i)] [∀ i, DiscreteTopology (V i)]
    {D : Set (∀ i, V i)} (hD : IsCompact D) (f : (∀ i, V i) → γ) :
    (∃ F : Set ι, F.Finite ∧ Determines D f F) ↔
      ∀ x ∈ D, ∃ T : Set ι, T.Finite ∧ ∀ y ∈ D, (∀ i ∈ T, y i = x i) → f y = f x := by
  refine ⟨fun ⟨F, hF, h⟩ x hx => ⟨F, hF, fun y hy => h y hy x hx⟩, fun h => ?_⟩
  choose! T hT h using h
  obtain ⟨t, ht, hc⟩ := hD.elim_nhds_subcover (fun x => {y | ∀ i ∈ T x, y i = x i}) fun x hx => by
    have : {y : ∀ i, V i | ∀ i ∈ T x, y i = x i} = (T x).pi fun i => {x i} := by ext; simp [Set.pi]
    rw [this]
    exact (isOpen_set_pi (hT x hx) fun _ _ => isOpen_discrete _).mem_nhds (by simp [Set.pi])
  refine ⟨⋃ x ∈ t, T x, t.finite_toSet.biUnion fun x hx => hT x (ht x hx), fun x hx y hy e => ?_⟩
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hc hx)
  exact (h z (ht z hz) x hx hxz).trans (h z (ht z hz) y hy fun i hi =>
    (e i (mem_iUnion₂.2 ⟨z, hz, hi⟩)).symm.trans (hxz i hi)).symm

theorem exists_finite_determines_univ_iff [∀ i, Finite (V i)] (f : (∀ i, V i) → γ) :
    (∃ F : Set ι, F.Finite ∧ Determines univ f F) ↔
      ∀ x, ∃ T : Set ι, T.Finite ∧ ∀ y, (∀ i ∈ T, y i = x i) → f y = f x := by
  let _ : ∀ i, TopologicalSpace (V i) := fun _ => ⊥
  have : ∀ i, DiscreteTopology (V i) := fun _ => ⟨rfl⟩
  simpa using exists_finite_determines_iff (D := univ) isCompact_univ f

end Compactness

section Grounds

variable {α : Type} {U : Set (Set α)}

theorem isLeast_sUnion_grounds (hU : IsUpperSet U) (hc : MinComplete U univ) :
    IsLeast {F | ∀ S, S ∈ U ↔ S ∩ F ∈ U} (⋃₀ {S | IsGround U S}) := by
  refine ⟨fun C => ⟨fun h => ?_, hU inter_subset_left⟩, fun F hF => sUnion_subset fun S hS => by_contra fun hn =>
    hS.2 (S ∩ F) ⟨inter_subset_left, fun h => hn fun x hx => (h hx).2⟩ ((hF S).1 hS.1)⟩
  obtain ⟨S, hSC, hS⟩ := hc C (subset_univ _) h
  exact hU (subset_inter hSC (subset_sUnion_of_mem hS)) hS.1

theorem isLeast_not_minComplete : ∃ U : Set (Set ℕ), IsUpperSet U ∧
    IsLeast {F | ∀ S, S ∈ U ↔ S ∩ F ∈ U} univ ∧ ¬ MinComplete U univ := by
  let U : Set (Set ℕ) := {S | S.Infinite ∨ ∃ n, 2 * n ∈ S ∧ 2 * n + 1 ∈ S}
  refine ⟨U, fun A B h hA => hA.imp (·.mono h) (.imp fun n => .imp (@h _) (@h _)),
    ⟨fun S => by simp, fun F hF a _ => ?_⟩, fun h => ?_⟩
  · by_contra ha
    let n := a / 2
    have hm : ({2 * n, 2 * n + 1} : Set ℕ) ∈ U := .inr ⟨n, by simp⟩
    rcases (hF _).1 hm with h | ⟨k, h1, h2⟩
    · exact h ((toFinite _).inter_of_left _)
    · have e1 := h1.1
      have e2 := h2.1
      simp only [mem_insert_iff, mem_singleton_iff] at e1 e2
      have hk : k = n := by omega
      subst hk
      rcases Nat.mod_two_eq_zero_or_one a with h | h
      · have : 2 * (a / 2) = a := by omega
        exact ha (this ▸ h1.2)
      · have : 2 * (a / 2) + 1 = a := by omega
        exact ha (this ▸ h2.2)
  · obtain ⟨S, hS, hSU, hmin⟩ := h {x | ∃ n, x = 2 * n} (subset_univ _)
      (.inl (infinite_of_injective_forall_mem (f := fun n => 2 * n) (fun a b h => by simpa using h) fun n => ⟨n, rfl⟩))
    have hinf : S.Infinite := hSU.resolve_right fun ⟨n, _, h2⟩ => by
      obtain ⟨m, hm⟩ := hS h2
      omega
    obtain ⟨a, ha⟩ := hinf.nonempty
    exact hmin (S \ {a}) (sdiff_singleton_ssubset.2 ha) (.inl (hinf.sdiff (finite_singleton a)))

theorem compact_blocker_iff_finite_grounds (hU : IsUpperSet U) (hc : Compact U) :
    Compact (blocker U) ↔ {S | IsGround U S}.Finite := by
  have hl := isLeast_sUnion_grounds hU (minComplete_of_compact hc univ)
  constructor
  · intro hb
    obtain ⟨F, hF, h⟩ := (FiniteReasons.compact_and_compact_blocker_iff hU).1 ⟨hc, hb⟩
    exact (hF.subset (hl.2 h)).finite_subsets.subset fun S hS => subset_sUnion_of_mem hS
  · intro hf
    refine ((FiniteReasons.compact_and_compact_blocker_iff hU).2 ⟨_, hf.sUnion fun S hS => ?_, hl.1⟩).2
    obtain ⟨T, hT, hf, hTU⟩ := hc S hS.1
    by_contra hn
    exact hS.2 T (hT.ssubset_of_ne fun e => hn (e ▸ hf)) hTU

end Grounds

end Cascade.Support.Relevance

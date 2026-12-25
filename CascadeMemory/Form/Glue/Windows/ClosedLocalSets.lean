import CascadeMemory.Form.Glue.Windows.LampRules
import CascadeMemory.Form.Glue.Windows.LampFamilies

/-!
# Closed local sets

Over compact Hausdorff values, the closures of the local sets of a compatible family are again compatible
(`closure_compatible`), so on a directed cover they are exactly realized (`ExactRealization.exact_of_closed`).  The
closure of the readings allowed on a lamp inspection keeps one rule, at most one lit lamp in each row
(`closure_allowed`).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.ClosedLocalSets

open Filter JoinDependency ExactRealization Cofinality

variable {P ι : Type} {V : P → Type} {U : ι → Set P} [∀ p, TopologicalSpace (V p)] {e : ∀ i, Set (∀ p : U i, V p)}

theorem closure_compatible [∀ p, CompactSpace (V p)] [∀ p, T2Space (V p)] (hc : PairwiseCompatible U e) :
    PairwiseCompatible U fun i => closure (e i) := fun i j => by
  have h : ∀ {A B : Set P} (h : A ⊆ B) (s : Set (∀ p : B, V p)), resSub h '' closure s = closure (resSub h '' s) :=
    fun h s => image_closure_of_isCompact isClosed_closure.isCompact
      (continuous_pi fun p => continuous_apply (Set.inclusion h p)).continuousOn
  exact (h _ _).trans ((congrArg closure (hc i j)).trans (h _ _).symm)

open CompatibleWithoutWhole in
theorem allowed_compatible : PairwiseCompatible (V := fun _ => Bool) window
    fun I => {x : window I → Bool | ∃ z, Allowed I z ∧ res (V := fun _ => Bool) _ z = x} := by
  refine (pairwise_iff_subCompatible directed_window _).2 fun I I' h => Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, allowed_restrict h hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h', hK⟩ := allowed_extend hz I'
    exact ⟨_, ⟨_, h', rfl⟩, funext fun p => hK p p.2⟩

open CompatibleWithoutWhole in
theorem closure_allowed (I : Inspection) :
    closure {x : window I → Bool | ∃ z, Allowed I z ∧ res (V := fun _ => Bool) _ z = x} =
      {x | ∀ r c c' h h', x ⟨(r, c), h⟩ = true → x ⟨(r, c'), h'⟩ = true → c = c'} := by
  classical
  refine Set.Subset.antisymm (closure_minimal ?_ ?_) fun x hx => ?_
  · rintro _ ⟨z, hz, rfl⟩ r c c' h h'
    exact hz.2.1 r c c' h h'
  · simp only [Set.setOf_forall]
    refine isClosed_iInter fun r => isClosed_iInter fun c => isClosed_iInter fun c' => isClosed_iInter fun h =>
      isClosed_iInter fun h' => ?_
    have hd : IsClosed {b : Bool × Bool | b.1 = true → b.2 = true → c = c'} := isClosed_discrete _
    exact hd.preimage (f := fun x : window I → Bool => (x ⟨(r, c), h⟩, x ⟨(r, c'), h'⟩)) (by fun_prop)
  · -- finitely many lamps of `x` are also seen in an allowed reading
    have h : ∀ A : Finset (window I), ∃ z, Allowed I z ∧ ∀ p ∈ A, z p = x p := fun A => by
      let y : ℕ × ℕ → Bool := fun p => if h : ∃ h, (⟨p, h⟩ : window I) ∈ A then x ⟨p, h.1⟩ else false
      have hy : ∀ p, y p = true → ∃ h, (⟨p, h⟩ : window I) ∈ A ∧ x ⟨p, h⟩ = true := fun p hp => by
        by_cases h : ∃ h, (⟨p, h⟩ : window I) ∈ A
        · exact ⟨h.1, h.2, by simpa [y, h] using hp⟩
        · simp [y, h] at hp
      obtain ⟨z, hz, h⟩ := (finite_projections_eq (I := I) (A.finite_toSet.image Subtype.val) (by
        rintro _ ⟨p, -, rfl⟩; exact p.2) y).2 ⟨y, ⟨(A.finite_toSet.image Subtype.val).subset fun p hp =>
          let ⟨h, hA, _⟩ := hy p hp.2; ⟨⟨p, h⟩, hA, rfl⟩, fun r c c' _ _ h h' =>
          let ⟨_, _, h⟩ := hy _ h; let ⟨_, _, h'⟩ := hy _ h'; hx r c c' _ _ h h'⟩, fun _ _ => rfl⟩
      exact ⟨z, hz, fun p hp => (h p ⟨p, hp, rfl⟩).trans (by simp [y, hp])⟩
    choose z hz hzx using h
    refine mem_closure_of_tendsto (f := fun A => res (window I) (z A)) (b := atTop) (tendsto_pi_nhds.2 fun p =>
      tendsto_const_nhds.congr' ?_) (Eventually.of_forall fun A => ⟨_, hz A, rfl⟩)
    filter_upwards [eventually_ge_atTop {p}] with A hA using (hzx A p (hA (by simp))).symm

end Cascade.Form.Glue.Windows.ClosedLocalSets

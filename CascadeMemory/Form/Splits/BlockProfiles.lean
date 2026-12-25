import CascadeMemory.Form.Splits.ProfileTrees
import Mathlib.Data.Set.Piecewise

/-!
# Least response profiles at every node of a tree

A tree of parts is given by the blocks into which each block divides (`kids`).  With finitely many disjoint children at
each node, the response profiles of all nodes together form a message scheme (`isScheme_blockProf`), and the
messages of any scheme for the same criterion refine them at every node of the tree
(`IsScheme.refines`).  So the least messages are realized at all cuts at once.  The outcome type is arbitrary;
inadmissibility may be one of its values.

A node with infinitely many children is no obstacle between states that differ in finitely many of them
(`blockProf_congr`); beyond that the step can fail (`InfiniteArity.not_node_profile_congr_nat`).

A reflexive and transitive relation between outcomes, such as an order, holds from the outcome at `y` to the outcome at
`y'` when `y` and `y'` differ only in finitely many disjoint blocks and the change of each block alone, whatever the
rest is, leads to a related outcome (`rel_of_blocks`).
-/

set_option autoImplicit false

open scoped Classical in
/-- The response profile of the block `S` in the state `y`: the outcome as a function of the assignment outside `S`. -/
noncomputable def Cascade.Form.Splits.ProfileTrees.blockProf {J O : Type*} {Y : J → Type*} (Q : (∀ j, Y j) → O)
    (S : Set J) (y : ∀ j, Y j) : (∀ j, Y j) → O := fun z => Q (S.piecewise y z)

namespace Cascade.Form.Splits.ProfileTrees

variable {J O : Type*} {Y : J → Type*} {Q : (∀ j, Y j) → O}

open scoped Classical in
theorem rel_of_blocks (R : O → O → Prop) (hr : ∀ o, R o o) (ht : ∀ a b c, R a b → R b c → R a c)
    (K : Finset (Set J)) (hd : (K : Set (Set J)).PairwiseDisjoint id) {y y' : ∀ j, Y j}
    (out : ∀ j, (∀ T ∈ K, j ∉ T) → y j = y' j)
    (h : ∀ T ∈ K, ∀ u : ∀ j, Y j, (∀ j ∈ T, u j = y j) → R (Q u) (Q (T.piecewise y' u))) :
    R (Q y) (Q y') := by
  have key : ∀ s ⊆ K, R (Q y) (Q ((⋃₀ (s : Set (Set J))).piecewise y' y)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; convert hr (Q y) using 2; ext j; simp [Set.piecewise]
    | insert T s hT ih =>
      intro sub
      have hTK := sub (Finset.mem_insert_self _ _)
      have sK : s ⊆ K := fun U hU => sub (Finset.mem_insert_of_mem hU)
      refine ht _ _ _ (ih sK) ?_
      have e : (⋃₀ ((insert T s : Finset (Set J)) : Set (Set J))).piecewise y' y =
          T.piecewise y' ((⋃₀ (s : Set (Set J))).piecewise y' y) := by
        ext j; by_cases hj : j ∈ T <;> simp [Set.piecewise, hj]
      rw [e]
      refine h T hTK _ fun j hj => Set.piecewise_eq_of_notMem _ _ _ ?_
      rintro ⟨U, hU, hjU⟩
      exact (hd hTK (sK hU) fun e => hT (e ▸ hU)).le_bot ⟨hj, hjU⟩
  convert key K subset_rfl using 2
  ext j
  by_cases hj : j ∈ ⋃₀ (K : Set (Set J))
  · rw [Set.piecewise_eq_of_mem _ _ _ hj]
  · rw [Set.piecewise_eq_of_notMem _ _ _ hj]
    exact (out j fun T hT h => hj ⟨T, hT, h⟩).symm

theorem blockProf_congr {K : Set (Set J)} (hd : K.PairwiseDisjoint id) {y y' : ∀ j, Y j}
    (hf : {T ∈ K | ¬ ∀ j ∈ T, y j = y' j}.Finite) (h : ∀ T ∈ K, blockProf Q T y = blockProf Q T y') :
    blockProf Q (⋃₀ K) y = blockProf Q (⋃₀ K) y' := by
  classical
  have key (s : Set (Set J)) (hs : s.Finite) : s ⊆ K → ∀ z, Q ((⋃₀ s).piecewise y z) = Q ((⋃₀ s).piecewise y' z) := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact fun _ z => congrArg Q (by ext j; simp [Set.piecewise])
    | @insert T s hT _ ih =>
      intro hK z
      have hdis {j} (hj : j ∈ T) : j ∉ ⋃₀ s := fun ⟨U, hU, hjU⟩ =>
        (hd (hK (.inl rfl)) (hK (.inr hU)) fun e => hT (e ▸ hU)).le_bot ⟨hj, hjU⟩
      have e₁ : (⋃₀ insert T s).piecewise y z = T.piecewise y ((⋃₀ s).piecewise y z) := by
        ext j; by_cases hj : j ∈ T <;> simp [Set.piecewise, hj]
      have e₂ : T.piecewise y' ((⋃₀ s).piecewise y z) = (⋃₀ s).piecewise y (T.piecewise y' z) := by
        ext j; by_cases hj : j ∈ T <;> simp [Set.piecewise, hj, hdis]
      have e₃ : (⋃₀ s).piecewise y' (T.piecewise y' z) = (⋃₀ insert T s).piecewise y' z := by
        ext j; by_cases hj : j ∈ T <;> simp [Set.piecewise, hj]
      rw [e₁, ← e₃, ← ih fun _ h => hK (.inr h), ← e₂]
      exact congrFun (h T (hK (.inl rfl))) _
  funext z
  have e (w : ∀ j, Y j) (hw : w = y ∨ w = y') : (⋃₀ K).piecewise w z =
      (⋃₀ {T ∈ K | ¬ ∀ j ∈ T, y j = y' j}).piecewise w ((⋃₀ K).piecewise y' z) := by
    ext j
    by_cases hj : j ∈ ⋃₀ {T ∈ K | ¬ ∀ j ∈ T, y j = y' j}
    · rw [Set.piecewise_eq_of_mem _ _ _ hj, Set.piecewise_eq_of_mem _ _ _ (Set.sUnion_mono (Set.sep_subset _ _) hj)]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hj]
      by_cases hK : j ∈ ⋃₀ K
      · obtain ⟨T, hT, hjT⟩ := hK
        have : y j = y' j := by_contra fun hne => hj ⟨T, ⟨hT, fun h => hne (h j hjT)⟩, hjT⟩
        have hK : j ∈ ⋃₀ K := ⟨T, hT, hjT⟩
        rw [Set.piecewise_eq_of_mem _ _ _ hK, Set.piecewise_eq_of_mem _ _ _ hK]
        rcases hw with rfl | rfl
        exacts [this, rfl]
      · simp [Set.piecewise, hK]
  exact (congrArg Q (e y (.inl rfl))).trans
    ((key _ hf (Set.sep_subset _ _) _).trans (congrArg Q (e y' (.inr rfl))).symm)

/-- `m S` is the message of the block `S`: it depends on the state of `S`, at a divided block only through the
messages of its children, and the message of the whole determines the outcome.  By `factor_iff_refines` the last two
conditions say that combining functions exist. -/
structure IsScheme (Q : (∀ j, Y j) → O) (kids : Set J → Set (Set J)) {M : Set J → Type*}
    (m : ∀ S, (∀ j, Y j) → M S) : Prop where
  reads {S y y'} : (∀ j ∈ S, y j = y' j) → m S y = m S y'
  combines {S y y'} : (kids S).Nonempty → (∀ T ∈ kids S, m T y = m T y') → m S y = m S y'
  recovers {y y'} : m Set.univ y = m Set.univ y' → Q y = Q y'

variable {kids : Set J → Set (Set J)} (hd : ∀ S, (kids S).PairwiseDisjoint id)
  (hu : ∀ S, (kids S).Nonempty → ⋃₀ kids S = S)
include hd hu

theorem isScheme_blockProf (hf : ∀ S, (kids S).Finite) : IsScheme Q kids (blockProf Q) where
  reads {S _ _} h := funext fun z => congrArg Q (funext fun j => by
    by_cases hj : j ∈ S <;> simp [hj, h])
  combines {S y y'} hS h := by
    simpa only [hu S hS] using blockProf_congr (hd S) ((hf S).subset (Set.sep_subset _ _)) h
  recovers {y y'} h := by simpa [blockProf] using congrFun h y

theorem IsScheme.refines {M : Set J → Type*} {m : ∀ S, (∀ j, Y j) → M S} (hm : IsScheme Q kids m) {S : Set J}
    (hS : Relation.ReflTransGen (fun S T => T ∈ kids S) Set.univ S) {y y' : ∀ j, Y j} (h : m S y = m S y') :
    blockProf Q S y = blockProf Q S y' := by
  classical
  suffices ∀ y y', m S y = m S y' → (∀ j ∉ S, y j = y' j) → Q y = Q y' from funext fun z => this _ _
    (by rwa [hm.reads fun j hj => Set.piecewise_eq_of_mem S y z hj,
      hm.reads fun j hj => Set.piecewise_eq_of_mem S y' z hj])
    fun j hj => by simp [hj]
  clear h y y'
  induction hS with
  | refl => exact fun y y' h _ => hm.recovers h
  | @tail S T _ hT ih =>
    refine fun y y' h e => ih y y' (hm.combines ⟨T, hT⟩ fun U hU => ?_) fun i hi => e i fun hiT => hi ?_
    · by_cases hUT : U = T
      · exact hUT ▸ h
      · exact hm.reads fun i hi => e i fun hiT => (hd S hU hT hUT).le_bot ⟨hi, hiT⟩
    · exact hu S ⟨T, hT⟩ ▸ ⟨T, hT, hiT⟩

end Cascade.Form.Splits.ProfileTrees

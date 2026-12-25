import CascadeMemory.Family.UpperSets.IdentificationCost

/-!
# Identifying an upper set from its boundary

On the subsets of an `n`-set, some strategy identifies every upper set `U` with at most `|Min U| + n * |Max Uᶜ|`
comparisons, and one more when `∅ ∉ U` (`exists_identifies`), hence with at most `n + 1` times as many as the
`|Min U| + |Max Uᶜ|` that every strategy needs (`identifiesWithin_succ`).  It asks a minimal set that the results so far
leave open.  One that passes is a minimal member; one that fails is grown, one element at a time, to a maximal
non-member (`grow`).  The one more cannot be dropped in general: on the subsets of one point every strategy exceeds
`|Min U| + n * |Max Uᶜ|` on some upper set (`exists_boundary_lt_cost`).

`Cascade.Family.UpperSets.exists_identifies` is a form of the algorithm Dualize and Advance of SRC-0136 (ACM
Transactions on Database Systems 28(2), 2003), Theorem 29 (p. 160) and Corollary 40 (p. 165), which bounds the
membership queries for a monotone function `f` of `n` variables by `|DNF(f)| + n|CNF(f)|`; the bound on running time
there is not stated here.  Read for all monotone functions, the constant ones included, the bound on queries is one
short when `n = 1` (`exists_boundary_lt_cost`).  `Cascade.Family.UpperSets.grow` is the order dual of the procedure of
Gainanov (1984) as reported by SRC-0135 (arXiv 2411.19833v2, p. 7), which shrinks a member to a minimal one.
-/

set_option autoImplicit false

namespace Cascade.Family.UpperSets

open Boundary Settling Settling.BlockSensitivity
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {α : Type}

/-- Add the elements of a list to `K` in turn, keeping each one that leaves a non-member, and go on from the result. -/
noncomputable def grow {Y : Type} : List α → Set α → (Set α → Tree (Set α) Prop Y) → Tree (Set α) Prop Y
  | [], K, k => k K
  | a :: l, K, k => .ask (insert a K) fun o => open Classical in if o then grow l K k else grow l (insert a K) k

theorem grow_spec {Y : Type} {U : Set (Set α)} (hU : IsUpperSet U) (k : Set α → Tree (Set α) Prop Y) :
    ∀ (l : List α) (K : Set α), K ∉ U → ∃ L, K ⊆ L ∧ L ∉ U ∧ (∀ a ∈ l, a ∉ L → insert a L ∈ U) ∧
      leaf (fun K U => K ∈ U) (grow l K k) U = leaf (fun K U => K ∈ U) (k L) U ∧
      (branch (fun K U => K ∈ U) (grow l K k) U).length = l.length + (branch (fun K U => K ∈ U) (k L) U).length
  | [], K, hK => ⟨K, subset_rfl, hK, by simp, rfl, by simp [grow]⟩
  | a :: l, K, hK => by
    by_cases h : insert a K ∈ U
    · obtain ⟨L, hKL, hL, hl, e, e'⟩ := grow_spec hU k l K hK
      refine ⟨L, hKL, hL, fun b hb hbL => ?_, by simpa [grow, leaf, Tree.run, h] using e,
        by simp [grow, branch, Tree.path, h, e']; omega⟩
      obtain rfl | hb := List.mem_cons.1 hb
      exacts [hU (Set.insert_subset_insert hKL) h, hl b hb hbL]
    · obtain ⟨L, hKL, hL, hl, e, e'⟩ := grow_spec hU k l _ h
      refine ⟨L, (Set.subset_insert _ _).trans hKL, hL, fun b hb hbL => ?_, by simpa [grow, leaf, Tree.run, h] using e,
        by simp [grow, branch, Tree.path, h, e']; omega⟩
      obtain rfl | hb := List.mem_cons.1 hb
      exacts [absurd (hKL (Set.mem_insert _ _)) hbL, hl b hb hbL]

open Classical in
private theorem exists_from [Fintype α] (m : ℕ) : ∀ P N : Set (Set α),
    ((upperClosure P : Set (Set α)) ∪ lowerClosure N)ᶜ.ncard ≤ m →
    ∃ σ : Tree (Set α) Prop (Set (Set α)), ∀ U, IsUpperSet U → P ⊆ minimals U → N ⊆ maximalsCompl U →
      leaf (fun K U => K ∈ U) σ U = U ∧
      (branch (fun K U => K ∈ U) σ U).length + P.ncard + Fintype.card α * N.ncard ≤
        (minimals U).ncard + Fintype.card α * (maximalsCompl U).ncard + if ∅ ∉ U ∧ N = ∅ then 1 else 0 := by
  have hdown {U N : Set (Set α)} (hU : IsUpperSet U) (hN : N ⊆ maximalsCompl U) {T : Set α} (hT : T ∈ U) :
      T ∉ (lowerClosure N : Set (Set α)) := fun ⟨n, hn, hle⟩ => (hN hn).1 (hU hle hT)
  have hstop (P N : Set (Set α)) (h : ((upperClosure P : Set (Set α)) ∪ lowerClosure N)ᶜ = ∅) :
      ∀ U, IsUpperSet U → P ⊆ minimals U → N ⊆ maximalsCompl U → (upperClosure P : Set (Set α)) = U := by
    refine fun U hU hP hN => Set.Subset.antisymm (fun T ⟨p, hp, hle⟩ => hU hle (hP hp).1) fun T hT => ?_
    exact ((Set.compl_empty_iff.1 h).symm.subset (Set.mem_univ T)).resolve_right (hdown hU hN hT)
  induction m with
  | zero =>
    exact fun P N h => ⟨.done (upperClosure P), fun U hU hP hN =>
      ⟨hstop P N ((Set.ncard_eq_zero (Set.toFinite _)).1 (Nat.le_zero.1 h)) U hU hP hN, by
        have := Set.ncard_le_ncard hP; have := Nat.mul_le_mul_left (Fintype.card α) (Set.ncard_le_ncard hN)
        simp only [branch, Tree.path, List.length_nil]; omega⟩⟩
  | succ m ih =>
    intro P N hm
    rcases (((upperClosure P : Set (Set α)) ∪ lowerClosure N)ᶜ).eq_empty_or_nonempty with h0 | h0
    · exact ih P N (by simp [h0])
    obtain ⟨K, hK, hmin⟩ := (Set.toFinite _).exists_minimal h0
    obtain ⟨hKP, hKN⟩ := not_or.1 hK
    have hlt {P' N' : Set (Set α)} (hP : P ⊆ P') (hN : N ⊆ N')
        (h : K ∈ (upperClosure P' : Set (Set α)) ∪ lowerClosure N') :
        ((upperClosure P' : Set (Set α)) ∪ lowerClosure N')ᶜ.ncard ≤ m := by
      refine Nat.le_of_lt_succ ((Set.ncard_lt_ncard ⟨Set.compl_subset_compl.2 (Set.union_subset_union ?_ ?_),
        fun h' => h' hK h⟩ (Set.toFinite _)).trans_le hm)
      exacts [fun T ⟨p, hp, hle⟩ => ⟨p, hP hp, hle⟩, fun T ⟨p, hp, hle⟩ => ⟨p, hN hp, hle⟩]
    obtain ⟨σ, hσ⟩ := ih (insert K P) N
      (hlt (Set.subset_insert _ _) subset_rfl (.inl ⟨K, Set.mem_insert _ _, le_rfl⟩))
    have hL (L : {L : Set α // K ⊆ L}) := ih P (insert L.1 N)
      (hlt subset_rfl (Set.subset_insert _ _) (.inr ⟨L, Set.mem_insert _ _, L.2⟩))
    choose τ hτ using hL
    refine ⟨.ask K fun o => if o then σ else
      grow (Kᶜ).toFinset.toList K fun L => if h : K ⊆ L then τ ⟨L, h⟩ else .done ∅, fun U hU hP hN => ?_⟩
    by_cases hKU : K ∈ U
    · have hK' : K ∈ minimals U := ⟨hKU, fun T hT hle => by
        by_cases hTP : T ∈ (upperClosure P : Set (Set α))
        · exact absurd ((upperClosure P).upper hle hTP) hKP
        · exact hmin (not_or.2 ⟨hTP, hdown hU hN hT⟩) hle⟩
      obtain ⟨h1, h2⟩ := hσ U hU (Set.insert_subset hK' hP) hN
      rw [Set.ncard_insert_of_notMem fun h => hKP ⟨K, h, le_rfl⟩] at h2
      simp only [branch] at h2
      exact ⟨by simpa [leaf, Tree.run, hKU] using h1, by
        simp only [branch, Tree.path, hKU, if_true, List.length_cons]; omega⟩
    · obtain ⟨L, hKL, hLU, hl, e, e'⟩ := grow_spec hU (fun L => if h : K ⊆ L then τ ⟨L, h⟩ else .done ∅)
        (Kᶜ).toFinset.toList K hKU
      have hL' : L ∈ maximalsCompl U := ⟨hLU, fun T hT hle a ha => by
        by_contra haL
        exact hT (hU (Set.insert_subset ha hle) (hl a (by simpa using fun h => haL (hKL h)) haL))⟩
      obtain ⟨h1, h2⟩ := hτ ⟨L, hKL⟩ U hU hP (Set.insert_subset hL' hN)
      rw [dif_pos hKL] at e e'
      rw [Set.ncard_insert_of_notMem fun h => hKN ⟨L, h, hKL⟩, mul_add,
        if_neg fun h => (Set.insert_nonempty _ _).ne_empty h.2] at h2
      simp only [branch] at h2 e'
      refine ⟨by simpa [leaf, Tree.run, hKU] using e.trans h1, ?_⟩
      simp only [branch, Tree.path, hKU, if_false, List.length_cons, e']
      have hc : (Kᶜ).toFinset.toList.length + K.toFinset.card = Fintype.card α := by
        rw [Finset.length_toList, Set.toFinset_compl, Finset.card_compl_add_card]
      rcases K.eq_empty_or_nonempty with rfl | hne
      · have hN0 : N = ∅ := Set.eq_empty_of_forall_notMem fun n hn => hKN ⟨n, hn, Set.empty_subset n⟩
        rw [if_pos ⟨hKU, hN0⟩]
        omega
      · have := Finset.card_pos.2 (Set.toFinset_nonempty.2 hne)
        omega

theorem exists_identifies (α : Type) [Fintype α] : ∃ σ : Tree (Set α) Prop (Set (Set α)),
    settles (fun U y => U = y) (fun K U => K ∈ U) σ {U | IsUpperSet U} ∧ ∀ U, IsUpperSet U →
      (branch (fun K U => K ∈ U) σ U).length ≤
        (minimals U).ncard + Fintype.card α * (maximalsCompl U).ncard + open Classical in if ∅ ∈ U then 0 else 1 := by
  obtain ⟨σ, h⟩ := exists_from (α := α) _ ∅ ∅ le_rfl
  refine ⟨σ, (settles_iff_run _ _ σ _).2 fun U hU => (h U hU (Set.empty_subset _) (Set.empty_subset _)).1.symm,
    fun U hU => ?_⟩
  have := (h U hU (Set.empty_subset _) (Set.empty_subset _)).2
  by_cases h0 : ∅ ∈ U <;> simpa [h0] using this

theorem identifiesWithin_succ : IdentifiesWithin (· + 1) := fun n => by
  obtain ⟨σ, hσ, h⟩ := exists_identifies (Fin n)
  refine ⟨σ, hσ, fun U hU => (h U hU).trans ?_⟩
  rw [Fintype.card_fin]
  split_ifs with h0
  · nlinarith
  · obtain ⟨L, hL, -⟩ := exists_le_maximal_of_not_mem h0
    have : 0 < (maximalsCompl U).ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨L, hL⟩
    nlinarith

end Cascade.Family.UpperSets

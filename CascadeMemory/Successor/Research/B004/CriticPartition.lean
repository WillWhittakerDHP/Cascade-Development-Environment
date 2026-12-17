import Research.B004.PartitionDecomposition
import Mathlib.Data.Set.Finite.Lattice

/-!
# B004 critic-2: checks on PartitionDecomposition (claims 5-7)

Research Lean (not adopted), commission B004, participant critic-2.
-/

namespace B004.CriticPartition

open Inquiry.Resolution Organization.Incidence B004.OverlapResolution B004.PartitionDecomposition

/-! ## Claim 5: PairTransitive is Mathlib's `Transitive` (if present) -/

-- Checked by critic-2: `#check @Transitive` fails with "Unknown identifier `Transitive`" on
-- 1.0.1+lean4.36.0, so `PairTransitive` restating its body is justified.

/-! ## Claim 6: `Nonempty A` in `resolves_iff_inqImp` is a real edge (W empty, O nonempty). -/

theorem resolves_iff_inqImp_needs_hyp :
    Cascade.Observation.Resolves (Set.univ : Set Empty) (fun e : Empty => (e.elim : Unit))
        (fun e : Empty => e) ∧
      (Set.univ : Set Empty) ∉
        inqImp (partIssue (fun e : Empty => (e.elim : Unit))) (partIssue (fun e : Empty => e)) := by
  refine ⟨fun m => m.elim, fun h => ?_⟩
  obtain ⟨a, -⟩ := h ∅ (Set.empty_subset _) ⟨(), fun w hw => hw.elim⟩
  exact a.elim

/-! ## Claim 7: Gilmore gives finite pairwise witnessing over ANY situation type. -/

/-- Pairwise witnessing restricted to finite states. -/
def FinPairwiseWitnessed {W : Type} (I : Issue W) : Prop :=
  ∀ Γ : Set W, Γ.Finite → (∀ x ∈ Γ, ∀ y ∈ Γ, ({x, y} : Set W) ∈ I) → Γ ∈ I

theorem finPairwiseWitnessed_of_gilmore {M A : Type} [Nonempty A] (R : M → A → Prop)
    (hg : Gilmore R) : FinPairwiseWitnessed (mentionSome R) := by
  suffices key : ∀ n, ∀ Γ : Set M, Γ.Finite → Γ.ncard = n →
      (∀ x ∈ Γ, ∀ y ∈ Γ, ({x, y} : Set M) ∈ mentionSome R) → Γ ∈ mentionSome R from
    fun Γ hf => key _ Γ hf rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Γ hf hn hp
  by_cases h3 : 2 < Γ.ncard
  · obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := (Set.two_lt_ncard_iff hf).1 h3
    have sub : ∀ u ∈ Γ, Γ \ {u} ∈ mentionSome R := fun u hu =>
      ih _ (hn ▸ Set.ncard_sdiff_singleton_lt_of_mem hu hf) _ (hf.subset Set.sdiff_subset) rfl
        (fun x hx y hy => hp x hx.1 y hy.1)
    obtain ⟨a, ha⟩ := sub x hx
    obtain ⟨b, hb⟩ := sub y hy
    obtain ⟨c, hc⟩ := sub z hz
    obtain ⟨d, hd⟩ := hg a b c
    refine ⟨d, fun w hw => hd w ?_⟩
    by_cases wx : w = x
    · subst wx
      exact Or.inl (Or.inr ⟨hb w ⟨hw, hxy⟩, hc w ⟨hw, hxz⟩⟩)
    · by_cases wy : w = y
      · subst wy
        exact Or.inr ⟨ha w ⟨hw, wx⟩, hc w ⟨hw, hyz⟩⟩
      · exact Or.inl (Or.inl ⟨ha w ⟨hw, wx⟩, hb w ⟨hw, wy⟩⟩)
  · rcases Γ.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · obtain ⟨a⟩ := ‹Nonempty A›; exact ⟨a, fun _ h => h.elim⟩
    · by_cases hsub : Γ ⊆ {x}
      · exact mentionSome_down R _ _ (hsub.trans (by simp)) (hp x hx x hx)
      · obtain ⟨y, hy, hyx⟩ := Set.not_subset.1 hsub
        have hyx' : y ≠ x := hyx
        have hcov : Γ ⊆ {x, y} := by
          intro z hz
          by_contra hz'
          have hzx : z ≠ x := fun e => hz' (Or.inl e)
          have hzy : z ≠ y := fun e => hz' (Or.inr e)
          exact h3 ((Set.two_lt_ncard_iff hf).2
            ⟨x, y, z, hx, hy, hz, hyx'.symm, hzx.symm, hzy.symm⟩)
        exact mentionSome_down R _ _ hcov (hp x hx y hy)

/-- On infinite `M` the converse fails: finite pairwise witnessing does not give Gilmore.
Situations `(g, n)` with `g : Fin 3`; responses `Sum (Fin 3) ℕ`.  Situation `(g, n)` accepts the
two letters other than `g` and every number `> n`.  Every finite state resolves (by a large
number); the three letters' union `(fib a ∩ fib b) ∪ ...` is everything and does not resolve. -/
def Gap (m : Fin 3 × ℕ) : Sum (Fin 3) ℕ → Prop
  | Sum.inl l => l ≠ m.1
  | Sum.inr k => m.2 < k

theorem gap_finPW : FinPairwiseWitnessed (mentionSome Gap) := by
  intro Γ hf _
  obtain ⟨N, hN⟩ := Set.Finite.bddAbove (hf.image (fun m : Fin 3 × ℕ => m.2))
  refine ⟨Sum.inr (N + 1), fun m hm => ?_⟩
  show m.2 < N + 1
  have h' : m.2 ≤ N := hN ⟨m, hm, rfl⟩
  omega

theorem gap_not_gilmore : ¬ Gilmore Gap := by
  intro h
  obtain ⟨d, hd⟩ := h (Sum.inl 0) (Sum.inl 1) (Sum.inl 2)
  have hall : ∀ m : Fin 3 × ℕ,
      m ∈ (fib Gap (Sum.inl 0) ∩ fib Gap (Sum.inl 1)) ∪ (fib Gap (Sum.inl 1) ∩ fib Gap (Sum.inl 2)) ∪
        (fib Gap (Sum.inl 0) ∩ fib Gap (Sum.inl 2)) := by
    rintro ⟨g, n⟩
    simp only [fib, Gap, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
    revert g; decide
  rcases d with l | k
  · have := hd (l, 0) (hall _)
    exact this rfl
  · have := hd (0, k) (hall _)
    exact lt_irrefl k this

end B004.CriticPartition

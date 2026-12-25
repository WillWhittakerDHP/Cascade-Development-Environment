import CascadeMemory.Inquiry.Wanted
import CascadeMemory.Matching.Pairs
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# When the remainder test stays exact under a further law

The remainder test, which Hall's condition decides on finite selections (`possible_iff_hall_remainder`), is exact under
a further law for every relation of allowed pairs only if the law admits every matching, given at least one source
(`remainder_exact_iff`).

In `Routed`, sources are carried to targets through middle points of bounded capacity.  For finitely many
middle points and equally many sources and targets, finite in number, such a matching exists unless some sources `X` and
targets `Y` have `|X| + |Y|` greater than the number of sources plus the capacity of the middle points joining `X` to
`Y` (`routed_nonempty_iff`).  A pair is
possible exactly when, for some middle point `m`, a matching remains after its source may only go to `m` and its target
only be reached from `m` (`possible_routed_iff`).

Given one permutation that uses allowed pairs only, one of the opposite sign exists exactly when the exchanges the first
allows contain a cycle of even length (`exists_opposite_sign_iff`).  `evenMatching_polytime` states that whether an even
permutation uses allowed pairs only is decided in polynomial time.
-/

set_option autoImplicit false

namespace Cascade.Matching

open _root_.Organization.Lift Equiv

theorem remainder_exact_iff {A B : Type} {U : Set A} {V : Set B} [Nonempty U] (L : Set (U ≃ V)) :
    (∀ (R : A → B → Prop) (a : U) (b : V), R a.1 b.1 ∧ Matching R (U \ {a.1}) (V \ {b.1}) →
      Possible (Allowed R U V ∩ L) a b) ↔ L = Set.univ := by
  constructor
  · refine fun h => Set.eq_univ_of_forall fun e => ?_
    let R : A → B → Prop := fun x y => ∃ u : U, u.1 = x ∧ (e u).1 = y
    have he : e ∈ Allowed R U V := fun u => ⟨u, rfl, rfl⟩
    obtain ⟨a⟩ := ‹Nonempty U›
    obtain ⟨e', ⟨h1, h2⟩, -⟩ := h R a (e a) ⟨he a, matching_remainder_of_mem he rfl⟩
    suffices e' = e from this ▸ h2
    ext u
    obtain ⟨u', hu, h'⟩ := h1 u
    rw [← h', Subtype.ext hu]
  · rintro rfl R a b h
    simpa using (possible_iff_remainder a b).2 h

/-- The matchings that can be carried through intermediates: every source `a` gets a middle point `r a` that it reaches
by `S` and that reaches its target by `T`, and at most `cap m` sources get the middle point `m`. -/
def Routed {A B M : Type} (S : A → M → Prop) (T : M → B → Prop) (cap : M → ℕ) : Set (A ≃ B) :=
  {e | ∃ r : A → M, (∀ a, S a (r a) ∧ T (r a) (e a)) ∧ ∀ m, Nat.card {a // r a = m} ≤ cap m}

open Classical in
theorem routed_nonempty_iff {A B M : Type} [Fintype A] [Fintype B] [Fintype M] (hAB : Fintype.card A = Fintype.card B)
    {S : A → M → Prop} {T : M → B → Prop} {cap : M → ℕ} : (Routed S T cap).Nonempty ↔
      ∀ (X : Finset A) (Y : Finset B), X.card + Y.card ≤
        Fintype.card A + ∑ m with (∃ a ∈ X, S a m) ∧ ∃ b ∈ Y, T m b, cap m := by
  constructor
  · rintro ⟨e, r, h, hc⟩ X Y
    have h1 : (X ∩ Y.map e.symm.toEmbedding).card ≤ ∑ m with (∃ a ∈ X, S a m) ∧ ∃ b ∈ Y, T m b, cap m := by
      rw [Finset.card_eq_sum_card_fiberwise (f := r)
        (t := Finset.univ.filter fun m => (∃ a ∈ X, S a m) ∧ ∃ b ∈ Y, T m b)]
      · refine Finset.sum_le_sum fun m _ => (Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.subset_univ _))).trans ?_
        simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using hc m
      · intro a ha
        obtain ⟨hX, hY⟩ := Finset.mem_inter.1 (Finset.mem_coe.1 ha)
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hY
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨_, hX, (h _).1⟩,
          ⟨b, hb, by simpa using (h (e.symm b)).2⟩⟩)
    have h2 := Finset.card_union_add_card_inter X (Y.map e.symm.toEmbedding)
    have h3 := Finset.card_le_univ (X ∪ Y.map e.symm.toEmbedding)
    rw [Finset.card_map] at h2
    omega
  · intro h
    -- `cap m` copies of `m`; a copy is matched to itself when it is not used
    let C := Σ m, Fin (cap m)
    let t : A ⊕ C → Finset (B ⊕ C) := Sum.elim (fun a => Finset.univ.filter fun z => ∃ c : C, z = .inr c ∧ S a c.1)
      fun c => Finset.univ.filter fun z => z = .inr c ∨ ∃ b, z = .inl b ∧ T c.1 b
    have ht : ∀ s : Finset (A ⊕ C), s.card ≤ (s.biUnion t).card := by
      intro s
      let X := s.toLeft
      let D := s.toRight
      let Y : Finset B := Finset.univ.filter fun b => ¬ ∃ c ∈ D, T c.1 b
      let E : Finset C := Finset.univ.filter fun c => (∃ a ∈ X, S a c.1) ∧ ∃ b ∈ Y, T c.1 b
      have hE : E.card = ∑ m with (∃ a ∈ X, S a m) ∧ ∃ b ∈ Y, T m b, cap m := by
        have : E = (Finset.univ.filter fun m => (∃ a ∈ X, S a m) ∧ ∃ b ∈ Y, T m b).sigma fun _ => Finset.univ := by
          ext c; exact Iff.trans (by simp [E]) Finset.mem_sigma.symm
        rw [this, Finset.card_sigma]; simp
      have hd : Disjoint D E := Finset.disjoint_left.2 fun c hD hc => by
        obtain ⟨-, -, b, hb, hT⟩ := Finset.mem_filter.1 hc
        exact (Finset.mem_filter.1 hb).2 ⟨c, hD, hT⟩
      have hsub : Yᶜ.disjSum (D ∪ E) ⊆ s.biUnion t := by
        intro z hz
        rcases Finset.mem_disjSum.1 hz with ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
        · obtain ⟨c, hc, hT⟩ : ∃ c ∈ D, T c.1 b := by simpa [Y] using hb
          exact Finset.mem_biUnion.2 ⟨.inr c, Finset.mem_toRight.1 hc, by simpa [t] using hT⟩
        · rcases Finset.mem_union.1 hc with hc | hc
          · exact Finset.mem_biUnion.2 ⟨.inr c, Finset.mem_toRight.1 hc, by simp [t]⟩
          · obtain ⟨-, ⟨a, ha, hS⟩, -⟩ := Finset.mem_filter.1 hc
            exact Finset.mem_biUnion.2 ⟨.inl a, Finset.mem_toLeft.1 ha, by simpa [t] using hS⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_disjSum, Finset.card_union_of_disjoint hd, Finset.card_compl, hE] at h1
      have h2 := h X Y
      have h3 : X.card + D.card = s.card := Finset.card_toLeft_add_card_toRight
      have h4 := Finset.card_le_univ Y
      omega
    obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 ht
    have h1 : ∀ a, ∃ c : C, f (.inl a) = .inr c ∧ S a c.1 := fun a => by simpa [t] using hft (.inl a)
    choose c hc hS using h1
    have h2 : ∀ a, ∃ b, f (.inr (c a)) = .inl b ∧ T (c a).1 b := fun a => by
      have := hft (.inr (c a))
      simp only [t, Sum.elim_inr, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this.resolve_left fun h => by simpa using hf (h.trans (hc a).symm)
    choose g hg hT using h2
    have hci : Function.Injective c := fun a a' h => Sum.inl_injective (hf (by rw [hc, hc, h]))
    have hgi : Function.Injective g := fun a a' h => hci (Sum.inr_injective (hf (by rw [hg, hg, h])))
    refine ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hgi, hAB⟩),
      fun a => (c a).1, fun a => ⟨hS a, hT a⟩, fun m => ?_⟩
    have : Function.Injective fun a : {a // (c a).1 = m} => Fin.cast (congrArg cap a.2) (c a.1).2 := by
      rintro ⟨a, h1⟩ ⟨a', h2⟩ h
      refine Subtype.ext (hci (Sigma.ext (h1.trans h2.symm) ?_))
      exact (Fin.heq_ext_iff (congrArg cap (h1.trans h2.symm))).2 (by simpa [Fin.ext_iff] using h)
    simpa using Nat.card_le_card_of_injective _ this

theorem possible_routed_iff {A B M : Type} {U : Set A} {V : Set B} {S : U → M → Prop} {T : M → V → Prop} {cap : M → ℕ}
    {a : U} {b : V} : Possible (Routed S T cap) a b ↔
      ∃ m, (Routed (fun x n => S x n ∧ (x = a → n = m)) (fun n y => T n y ∧ (y = b → n = m)) cap).Nonempty := by
  classical
  constructor
  · rintro ⟨e, ⟨r, h, hc⟩, rfl⟩
    exact ⟨r a, e, r, fun x => ⟨⟨(h x).1, fun hx => hx ▸ rfl⟩, (h x).2, fun hx => e.injective hx ▸ rfl⟩, hc⟩
  · rintro ⟨m, e, r, h, hc⟩
    have ha : r a = m := (h a).1.2 rfl
    have hb : r (e.symm b) = m := (h _).2.2 (e.apply_symm_apply b)
    -- two routes through one middle point can exchange their ends
    refine ⟨(swap a (e.symm b)).trans e, ⟨r, fun x => ⟨(h x).1.1, ?_⟩, hc⟩, by simp⟩
    have : r (swap a (e.symm b) x) = r x := by
      by_cases h1 : x = a
      · subst h1; simp [ha, hb]
      by_cases h2 : x = e.symm b
      · subst h2; simp [ha, hb]
      rw [swap_apply_of_ne_of_ne h1 h2]
    exact this ▸ (h (swap a (e.symm b) x)).2.1

theorem exists_opposite_sign_iff {α : Type} [Fintype α] [DecidableEq α] {R : α → α → Prop} {σ : Perm α}
    (hσ : ∀ x, R x (σ x)) : (∃ τ : Perm α, (∀ x, R x (τ x)) ∧ Perm.sign τ = -Perm.sign σ) ↔
      ∃ c : Perm α, c.IsCycle ∧ Even c.support.card ∧ ∀ x ∈ c.support, R x (σ (c x)) := by
  constructor
  · rintro ⟨τ, hτ, hs⟩
    have hg : Perm.sign (σ⁻¹ * τ) = -1 := by simp [hs]
    by_contra! hn
    have : Perm.sign (σ⁻¹ * τ) = 1 := by
      rw [Perm.sign_of_cycleType', Multiset.prod_eq_one]
      intro z hz
      obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hz
      rw [Perm.cycleType_def] at hk
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hk
      obtain ⟨hc, hcx⟩ := Perm.mem_cycleFactorsFinset_iff.1 hc
      have : ¬ Even c.support.card := fun h => by
        obtain ⟨x, hx, hR⟩ := hn c hc h
        exact hR (by simpa [hcx x hx] using hτ x)
      simp [(Nat.not_even_iff_odd.1 this).neg_one_pow]
    exact absurd (hg.symm.trans this) (by decide)
  · rintro ⟨c, hc, he, h⟩
    refine ⟨σ * c, fun x => ?_, by simp [hc.sign, he.neg_one_pow]⟩
    by_cases hx : x ∈ c.support
    · exact h x hx
    · simpa [Perm.notMem_support.1 hx] using hσ x

/-- Some function computable in polynomial time decides, from the table of allowed pairs on `n` points (`n` in unary,
then the rows), whether an even permutation uses allowed pairs only. -/
def evenMatching_polytime : Wanted := ⟨∃ f : (Σ n, Fin n → Fin n → Bool) → Bool,
  Nonempty (Turing.TM2ComputableInPolyTime
    (fun x => List.replicate x.1 true ++ false :: (List.finRange x.1).flatMap fun i => List.ofFn (x.2 i))
    (fun b => [b]) f) ∧
    ∀ x, f x = true ↔ ∃ σ : Perm (Fin x.1), Perm.sign σ = 1 ∧ ∀ i, x.2 i (σ i) = true⟩

end Cascade.Matching

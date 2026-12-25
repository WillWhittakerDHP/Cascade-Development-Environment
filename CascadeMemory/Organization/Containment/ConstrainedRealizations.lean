import CascadeMemory.Organization.Containment.SumClosedClasses

/-!
# Constraints on realizations and their deciding members

`downRep` satisfies exactly the forced union inclusions and `coupRep` exactly the possible ones. For a class of
realizations, call an inclusion forced when every member satisfies it and possible when some member does. Four
constraints are compared.

* Nonempty fibres: `downRep` still qualifies; possibility also asks that `R` be nonempty when `L` is, and one
  realization satisfies exactly the possible inclusions (`exists_nonempty_decider`, `possible_nonempty_iff`).
  The class is closed under sums, so `joint_negations_iff_of_sum_closed` applies.
* Closure under sums: finitely many separately realizable negations are jointly realizable. For finitely many names a
  nonempty class has a member satisfying exactly the inclusions forced in it (`necessity_decider_of_sum_closed`).
  For infinitely many this needs more, as some such class of faithful realizations has none
  (`exists_sum_closed_without_necessity_decider`); closure under sums of arbitrary nonempty families is enough
  (`necessity_decider_of_sigma_closed`).
* A fixed carrier into which the names inject keeps both deciders (`exists_carrier_deciders`). For two or more
  pairwise incomparable names, finitely or infinitely many, that is also necessary: some realization on `U` satisfies
  exactly the inclusions forced on `U`, or exactly those possible on `U`, iff the names inject into `U`
  (`necessity_decider_carrier_iff`, `possibility_decider_carrier_iff`). For comparable names it is not: a chain of
  `n + 1` names keeps both deciders on `n` points (`exists_chain_deciders`).
* Fibres of at most `s` points: `downRep` still qualifies when no name has more than `s` names below or equal to it, so
  for pairwise incomparable names whenever `s ≥ 1` (`necessity_decider_fibre`). For `s ≥ 2` and
  pairwise incomparable names a realization satisfying exactly the possible inclusions exists iff there are at most
  `s + 1` names (`possibility_decider_fibre_iff`). For `s = 1` the fibres of two or more such names are distinct
  singletons, so every realization within the bound satisfies exactly the inclusions with `L ⊆ R`
  (`union_subset_iff_of_encard_le_one`). In other orders the bound can force new inclusions
  (`subset_union_of_encard_le_two`).

Either bound can make separately realizable negations conflict (`Examples.ConstrainedCooccurrence`).
-/

set_option autoImplicit false

universe u

namespace Cascade.Organization.Containment

variable {G : Type u} [Preorder G]

/-! ## Nonempty fibres -/

theorem exists_nonempty_decider : ∃ (U : Type u) (F : G → Set U), Faithful F ∧ (∀ g, (F g).Nonempty) ∧
    ∀ L R, unionF F L ⊆ unionF F R ↔ upperBounds R ⊆ upperBounds L ∧ (L.Nonempty → R.Nonempty) := by
  refine ⟨Option G, fun g => {x | ∀ u ∈ x, u ∈ coupRep g}, fun g h => ?_, fun g => ⟨none, by simp⟩, fun L R => ?_⟩
  · rw [coupRep_faithful g h]
    simp [Set.subset_def, Option.forall]
  · rw [← coupRep_iff]
    simp [Set.subset_def, Option.forall, mem_unionF, Set.Nonempty, and_comm]

theorem possible_nonempty_iff (L R : Set G) :
    (∃ (U : Type u) (F : G → Set U), Faithful F ∧ (∀ g, (F g).Nonempty) ∧ unionF F L ⊆ unionF F R) ↔
      upperBounds R ⊆ upperBounds L ∧ (L.Nonempty → R.Nonempty) := by
  refine ⟨fun ⟨U, F, hF, hn, h⟩ => ⟨(possible_iff L R).1 ⟨U, F, hF, h⟩, fun ⟨g, hg⟩ => ?_⟩, fun h => ?_⟩
  · obtain ⟨x, hx⟩ := hn g
    obtain ⟨r, hr, -⟩ := mem_unionF.1 (h (mem_unionF.2 ⟨g, hg, hx⟩))
    exact ⟨r, hr⟩
  · obtain ⟨U, F, hF, hn, hd⟩ := exists_nonempty_decider (G := G)
    exact ⟨U, F, hF, hn, (hd L R).2 h⟩

/-! ## Classes closed under sums -/

theorem necessity_decider_of_sum_closed [Finite G] (K : ∀ U : Type u, (G → Set U) → Prop)
    (hK : ∀ U₁ U₂ F₁ F₂, K U₁ F₁ → K U₂ F₂ → K (U₁ ⊕ U₂) (sumRep F₁ F₂)) (hne : ∃ U F, K U F) :
    ∃ U F, K U F ∧ ∀ L R, unionF F L ⊆ unionF F R ↔ ∀ V F', K V F' → unionF F' L ⊆ unionF F' R := by
  let S : Set (Set G × Set G) := {ψ | ∃ V F', K V F' ∧ ¬ unionF F' ψ.1 ⊆ unionF F' ψ.2}
  have hS : S.Finite := Set.toFinite S
  obtain ⟨U, F, hF, h⟩ : ∃ U F, K U F ∧ ∀ ψ ∈ S, ¬ unionF F ψ.1 ⊆ unionF F ψ.2 := by
    rcases S.eq_empty_or_nonempty with h0 | h0
    · obtain ⟨U, F, hF⟩ := hne
      exact ⟨U, F, hF, by simp [h0]⟩
    · obtain ⟨U, F, hF, -, h⟩ := (joint_negations_iff_of_sum_closed K hK ∅ hS.toFinset
        (hS.toFinset_nonempty.2 h0)).2 fun ψ hψ => by
          obtain ⟨V, F', hF', hn⟩ := hS.mem_toFinset.1 hψ
          exact ⟨V, F', hF', by simp, hn⟩
      exact ⟨U, F, hF, fun ψ hψ => h ψ (hS.mem_toFinset.2 hψ)⟩
  exact ⟨U, F, hF, fun L R => ⟨fun hs V F' hF' => by_contra fun hn => h (L, R) ⟨V, F', hF', hn⟩ hs,
    fun H => H U F hF⟩⟩

theorem necessity_decider_of_sigma_closed (K : ∀ U : Type u, (G → Set U) → Prop)
    (hK : ∀ (ι : Type u) [Nonempty ι] (U : ι → Type u) (F : ∀ i, G → Set (U i)), (∀ i, K (U i) (F i)) →
      K (Σ i, U i) fun g => {x | x.2 ∈ F x.1 g}) (hne : ∃ U F, K U F) :
    ∃ U F, K U F ∧ ∀ L R, unionF F L ⊆ unionF F R ↔ ∀ V F', K V F' → unionF F' L ⊆ unionF F' R := by
  obtain ⟨U₀, F₀, h₀⟩ := hne
  have (ψ : Set G × Set G) : ∃ U F, K U F ∧
      ((∃ V F', K V F' ∧ ¬ unionF F' ψ.1 ⊆ unionF F' ψ.2) → ¬ unionF F ψ.1 ⊆ unionF F ψ.2) := by
    by_cases h : ∃ V F', K V F' ∧ ¬ unionF F' ψ.1 ⊆ unionF F' ψ.2
    · obtain ⟨V, F', hF', hn⟩ := h
      exact ⟨V, F', hF', fun _ => hn⟩
    · exact ⟨U₀, F₀, h₀, fun h' => (h h').elim⟩
  choose U F hF h using this
  refine ⟨_, _, hK _ U F hF, fun L R => ⟨fun hs V F' hF' => by_contra fun hn =>
    h (L, R) ⟨V, F', hF', hn⟩ fun x hx => ?_, fun H => H _ _ (hK _ U F hF)⟩⟩
  obtain ⟨g, hg, hx⟩ := mem_unionF.1 hx
  obtain ⟨k, hk, hx⟩ := mem_unionF.1 (@hs ⟨(L, R), x⟩ (mem_unionF.2 ⟨g, hg, by exact hx⟩))
  exact mem_unionF.2 ⟨k, hk, hx⟩

theorem exists_sum_closed_without_necessity_decider [Infinite G] (hG : ∀ x y : G, x ≤ y → x = y) :
    ∃ K : ∀ U : Type u, (G → Set U) → Prop, (∀ U F, K U F → Faithful F) ∧ (∃ U F, K U F) ∧
      (∀ U₁ U₂ F₁ F₂, K U₁ F₁ → K U₂ F₂ → K (U₁ ⊕ U₂) (sumRep F₁ F₂)) ∧
      ¬ ∃ U F, K U F ∧ ∀ L R, unionF F L ⊆ unionF F R ↔ ∀ V F', K V F' → unionF F' L ⊆ unionF F' R := by
  let own {U : Type u} (F : G → Set U) : Set G := {g | ∃ x, ∀ k, x ∈ F k ↔ k = g}
  have hw (g : G) : ∃ F : G → Set (Option G), Faithful F ∧ (own F).Finite ∧ g ∈ own F := by
    refine ⟨fun k => {x | ∀ u, (x = none → k = g) ∧ (x = some u → u ≠ k)}, fun k l => ⟨fun h => hG k l h ▸ subset_rfl,
      fun h => ?_⟩, (Set.finite_singleton g).subset ?_, none, by simp⟩
    · by_contra hkl
      have := @h (some l) (by simpa using fun h : l = k => hkl (h ▸ le_rfl))
      simp at this
    · rintro k ⟨_ | u, hx⟩
      · simpa [‹Infinite G›.nonempty, eq_comm] using hx g
      · obtain ⟨l, hl⟩ := Set.Infinite.nonempty (Set.toFinite ({u, k} : Set G)).infinite_compl
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hl
        exact (hl.2 ((hx l).1 (by simpa using fun h : u = l => hl.1 h.symm))).elim
  refine ⟨fun U F => Faithful F ∧ (own F).Finite, fun _ _ h => h.1, ?_, fun U₁ U₂ F₁ F₂ h₁ h₂ =>
    ⟨sum_faithful h₁.1 h₂.1, (h₁.2.union h₂.2).subset ?_⟩, ?_⟩
  · obtain ⟨F, hF, hf, -⟩ := hw (Classical.arbitrary G)
    exact ⟨_, F, hF, hf⟩
  · rintro g ⟨x | x, hx⟩
    exacts [.inl ⟨x, by simpa only [mem_sumRep_inl] using hx⟩, .inr ⟨x, by simpa only [mem_sumRep_inr] using hx⟩]
  · rintro ⟨U, F, ⟨-, hf⟩, h⟩
    refine Set.infinite_univ (hf.subset fun g _ => ?_)
    obtain ⟨F', hF', hf', y, hy⟩ := hw g
    have hn : ¬ unionF F {g} ⊆ unionF F {g}ᶜ := fun hs => by
      obtain ⟨k, hk, hyk⟩ := mem_unionF.1 ((h _ _).1 hs _ F' ⟨hF', hf'⟩ (mem_unionF.2 ⟨g, rfl, (hy g).2 rfl⟩))
      exact hk ((hy k).1 hyk)
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.1 hn
    replace hx : x ∈ F g := by simpa [unionF] using hx
    exact ⟨x, fun k => ⟨fun hk => by_contra fun hne => hx' (mem_unionF.2 ⟨k, hne, hk⟩), fun hk => hk ▸ hx⟩⟩

/-! ## A fixed carrier -/

private theorem faithful_image {U V : Type u} (i : U ↪ V) {F : G → Set U} (hF : Faithful F) :
    Faithful fun g => i '' F g := fun g h => by
  rw [Set.image_subset_image_iff i.injective, hF g h]

omit [Preorder G] in
private theorem unionF_image {U V : Type u} (i : U ↪ V) (F : G → Set U) (L : Set G) :
    unionF (fun g => i '' F g) L = i '' unionF F L := by
  simp [unionF, Set.image_iUnion]

theorem exists_carrier_deciders {U : Type u} (i : G ↪ U) :
    (∃ F : G → Set U, Faithful F ∧ ∀ L R, unionF F L ⊆ unionF F R ↔ ∀ g ∈ L, ∃ r ∈ R, g ≤ r) ∧
      ∃ F : G → Set U, Faithful F ∧ ∀ L R, unionF F L ⊆ unionF F R ↔ upperBounds R ⊆ upperBounds L := by
  refine ⟨⟨fun g => i '' downRep g, faithful_image i downRep_faithful, fun L R => ?_⟩,
    ⟨fun g => i '' coupRep g, faithful_image i coupRep_faithful, fun L R => ?_⟩⟩
  · rw [unionF_image, unionF_image, Set.image_subset_image_iff i.injective, downRep_iff]
  · rw [unionF_image, unionF_image, Set.image_subset_image_iff i.injective, coupRep_iff]

private theorem le_choose : ∀ {n m : ℕ}, 0 < m → m < n → n ≤ n.choose m
  | n + 1, m + 1, _, h => by
    have h0 := Nat.choose_pos (by omega : m ≤ n)
    rw [Nat.choose_succ_succ]
    rcases Nat.eq_or_lt_of_le (by omega : m + 1 ≤ n) with rfl | h'
    · simp
    · have := le_choose m.succ_pos h'
      simp only [Nat.succ_eq_add_one] at *
      omega

theorem nonempty_embedding_of_symmetric [Finite G] [Nontrivial G] (hG : ∀ x y : G, x ≤ y → x = y) {U : Type u}
    {F : G → Set U} (hF : Faithful F)
    (hσ : ∀ (σ : Equiv.Perm G) L R, unionF F L ⊆ unionF F R → unionF F (σ '' L) ⊆ unionF F (σ '' R)) :
    Nonempty (G ↪ U) := by
  classical
  have := Fintype.ofFinite G
  let N (x : U) : Finset G := {g | x ∉ F g}
  have key (x g) (hx : x ∈ F g) (σ : Equiv.Perm G) : ∃ y ∈ F (σ g), (N x).map σ.toEmbedding ⊆ N y := by
    by_contra! H
    have := hσ σ⁻¹ {σ g} (σ '' N x) fun y hy => by
      obtain ⟨_, rfl, hy⟩ := mem_unionF.1 hy
      obtain ⟨k, hk, hk'⟩ := Finset.not_subset.1 (H y hy)
      exact mem_unionF.2 ⟨k, by simpa using hk, by simpa [N] using hk'⟩
    obtain ⟨_, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, hxk⟩ := mem_unionF.1 (this (mem_unionF.2 ⟨g, by simp, hx⟩))
    simp [N] at hk hxk
    exact hk hxk
  obtain ⟨g, h, hgh⟩ := exists_pair_ne G
  obtain ⟨x₀, hx₀, hx₀'⟩ := Set.not_subset.1 fun hs => hgh (hG g h ((hF g h).2 hs))
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun A => ∃ x g, x ∈ F g ∧ N x = A) Finset.card ⟨N x₀, by simp; exact ⟨x₀, ⟨g, hx₀⟩, rfl⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, forall_exists_index, and_imp] at hA hmax
  obtain ⟨x, k, hxk, rfl⟩ := hA
  have hpos : 0 < (N x).card :=
    (Finset.card_pos.2 ⟨h, by simpa [N] using hx₀'⟩).trans_le (hmax _ x₀ g hx₀ rfl)
  have hlt : (N x).card < Fintype.card G := Finset.card_lt_univ_of_notMem (x := k) (by simpa [N] using hxk)
  have hall (B : Finset.powersetCard (N x).card (Finset.univ : Finset G)) : ∃ y, N y = B := by
    obtain ⟨B, hB⟩ := B
    have hB := (Finset.mem_powersetCard.1 hB).2
    let e := Finset.equivOfCardEq hB.symm
    obtain ⟨y, hy, hs⟩ := key x k hxk e.extendSubtype
    have hm : (N x).map e.extendSubtype.toEmbedding = B := Finset.eq_of_subset_of_card_le (fun b hb => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hb
      exact e.extendSubtype_mem a ha) (by simp [hB])
    rw [hm] at hs
    exact ⟨y, (Finset.eq_of_subset_of_card_le hs (hB ▸ hmax _ y _ hy rfl)).symm⟩
  choose f hf using hall
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (α := G) (β := Finset.powersetCard (N x).card (Finset.univ : Finset G)) (by simpa using le_choose hpos hlt)
  exact ⟨j.trans ⟨f, fun B C h => Subtype.ext (by rw [← hf B, h, hf C])⟩⟩

private theorem faithful_perm (hG : ∀ x y : G, x ≤ y → x = y) {U : Type u} {F : G → Set U} (hF : Faithful F)
    (σ : Equiv.Perm G) : Faithful fun g => F (σ g) := fun g h => by
  rw [← hF]
  exact ⟨fun hgh => (hG _ _ hgh ▸ le_rfl), fun hgh => (σ.injective (hG _ _ hgh) ▸ le_rfl)⟩

omit [Preorder G] in
private theorem unionF_perm {U : Type u} (F : G → Set U) (σ : Equiv.Perm G) (L : Set G) :
    unionF (fun g => F (σ g)) L = unionF F (σ '' L) := by
  simp only [unionF, Set.biUnion_image]

private theorem option_embedding (U : Type u) [Infinite U] : Nonempty (Option U ↪ U) := by
  rw [← Cardinal.le_def, Cardinal.mk_option, Cardinal.add_one_eq (Cardinal.aleph0_le_mk U)]

private theorem infinite_carrier [Infinite G] (hG : ∀ x y : G, x ≤ y → x = y) {U : Type u} {F : G → Set U}
    (hF : Faithful F) : Infinite U := by
  by_contra hU
  rw [not_infinite_iff_finite] at hU
  exact not_finite_iff_infinite.2 ‹_› (Finite.of_injective F fun g h hgh => hG g h ((hF g h).2 hgh.subset))

theorem necessity_decider_carrier_iff [Nontrivial G] (hG : ∀ x y : G, x ≤ y → x = y) {U : Type u} :
    (∃ F : G → Set U, Faithful F ∧ ∀ L R, unionF F L ⊆ unionF F R ↔
      ∀ F' : G → Set U, Faithful F' → unionF F' L ⊆ unionF F' R) ↔ Nonempty (G ↪ U) := by
  refine ⟨fun ⟨F, hF, h⟩ => ?_, fun ⟨i⟩ => ?_⟩
  · cases finite_or_infinite G
    · refine nonempty_embedding_of_symmetric hG hF fun σ L R hs => ?_
      rw [h] at hs ⊢
      intro F' hF'
      simpa only [unionF_perm] using hs _ (faithful_perm hG hF' σ)
    have := infinite_carrier hG hF
    obtain ⟨i⟩ := option_embedding U
    have (x : U) : ∃ g, ∀ k, x ∈ F k → x ∈ F g := by
      by_cases hx : ∃ g, x ∈ F g
      · exact hx.imp fun g hg _ _ => hg
      · exact ⟨Classical.arbitrary G, fun k hk => (hx ⟨k, hk⟩).elim⟩
    choose c hc using this
    refine ⟨Function.Embedding.ofSurjective c fun g => by_contra fun hg => ?_⟩
    let F' (k : G) : Set (Option U) := {x | (x = none ∧ k = g) ∨ ∃ y ∈ F k, k ≠ g ∧ x = some y}
    have hF' : Faithful F' := fun k l => ⟨fun hkl => hG k l hkl ▸ subset_rfl, fun hs => ?_⟩
    · have := (h Set.univ (Set.range c)).1 (fun x hx => by
        obtain ⟨k, -, hk⟩ := mem_unionF.1 hx
        exact mem_unionF.2 ⟨c x, ⟨x, rfl⟩, hc x k hk⟩) _ (faithful_image i hF')
      rw [unionF_image, unionF_image, Set.image_subset_image_iff i.injective] at this
      obtain ⟨k, hk, h' | ⟨y, -, -, h'⟩⟩ := mem_unionF.1 (this (mem_unionF.2 ⟨g, trivial, .inl ⟨rfl, rfl⟩⟩))
      · exact hg (h'.2 ▸ hk)
      · simp at h'
    · by_cases hk : k = g
      · rcases hs (.inl ⟨rfl, hk⟩) with h' | ⟨y, -, -, h'⟩
        · exact (hk.trans h'.2.symm).le
        · simp at h'
      · have hsub : F k ⊆ F l := fun x hx => by
          rcases hs (.inr ⟨x, hx, hk, rfl⟩) with h' | ⟨y, hy, -, h'⟩
          · simp at h'
          · exact Option.some.inj h' ▸ hy
        exact (hF k l).2 hsub
  · obtain ⟨F, hF, h⟩ := (exists_carrier_deciders i).1
    exact ⟨F, hF, fun L R => ⟨fun hs F' hF' => (forced_iff L R).2 ((h L R).1 hs) U F' hF', fun H => H F hF⟩⟩

theorem possibility_decider_carrier_iff [Nontrivial G] (hG : ∀ x y : G, x ≤ y → x = y) {U : Type u} :
    (∃ F : G → Set U, Faithful F ∧ ∀ L R, unionF F L ⊆ unionF F R ↔
      ∃ F' : G → Set U, Faithful F' ∧ unionF F' L ⊆ unionF F' R) ↔ Nonempty (G ↪ U) := by
  classical
  refine ⟨fun ⟨F, hF, h⟩ => ?_, fun ⟨i⟩ => ?_⟩
  · cases finite_or_infinite G
    · refine nonempty_embedding_of_symmetric hG hF fun σ L R hs => (h _ _).2 ⟨_, faithful_perm hG hF σ⁻¹, ?_⟩
      simpa only [unionF_perm, ← Set.image_comp, ← Equiv.Perm.coe_mul, inv_mul_cancel, Equiv.Perm.coe_one,
        Set.image_id] using hs
    have := infinite_carrier hG hF
    obtain ⟨i⟩ := option_embedding U
    let j : Option (Option (Option U)) ↪ U := (i.optionMap.optionMap.trans i.optionMap).trans i
    have key (g k l : G) (hgk : g ≠ k) (hgl : g ≠ l) (hkl : k ≠ l) : F g ⊆ F k ∪ F l := by
      let F' (x : G) : Set (Option (Option (Option U))) := if x = g then {none, some none} else
        if x = k then {none, some (some none)} else if x = l then {some none, some (some none)} else
          (fun y => some (some (some y))) '' F x
      have hF' : Faithful F' := fun x y => ⟨fun hxy => hG x y hxy ▸ subset_rfl, fun hs => ?_⟩
      · have := (h {g} {k, l}).2 ⟨_, faithful_image j hF', by
          rw [unionF_image, unionF_image, Set.image_subset_image_iff j.injective]
          simp [F', unionF, hgk.symm, hgl.symm, hkl.symm, Set.subset_def]⟩
        simpa [unionF, Set.biUnion_insert] using this
      · by_cases hF0 : (F x).Nonempty
        · obtain ⟨z, hz⟩ := hF0
          by_contra hne
          have hxy : x ≠ y := fun h => hne (h ▸ le_rfl)
          have hs' := mt (hF x y).2 hne
          dsimp only [F'] at hs
          split_ifs at hs <;> simp_all [Set.subset_def]
          obtain ⟨w, hw, hw'⟩ := hs'
          exact hw' (hs w hw)
        · rw [Set.not_nonempty_iff_eq_empty] at hF0
          exact (hF x y).2 (hF0 ▸ Set.empty_subset _)
    have (g : G) : ∃ x, x ∉ F g ∧ ∃ k, x ∈ F k := by
      obtain ⟨k, hk⟩ := exists_ne g
      obtain ⟨x, hx, hx'⟩ := Set.not_subset.1 fun hs => hk (hG k g ((hF k g).2 hs))
      exact ⟨x, hx', k, hx⟩
    choose f hf k hk using this
    refine ⟨f, fun g l hgl => by_contra fun hne => ?_⟩
    rcases key (k g) g l (fun h => hf g (by simpa only [h] using hk g))
      (fun h => hf l (by simpa only [h, hgl] using hk g)) hne (hk g) with h' | h'
    exacts [hf g h', hf l (hgl ▸ h')]
  · obtain ⟨F, hF, h⟩ := (exists_carrier_deciders i).2
    exact ⟨F, hF, fun L R => ⟨fun hs => ⟨F, hF, hs⟩, fun ⟨F', hF', hs⟩ =>
      (h L R).2 ((possible_iff L R).1 ⟨U, F', hF', hs⟩)⟩⟩

theorem exists_chain_deciders (n : ℕ) : ∃ F : Fin (n + 1) → Set (Fin n), Faithful F ∧ ∀ L R,
    (unionF F L ⊆ unionF F R ↔ ∀ F' : Fin (n + 1) → Set (Fin n), Faithful F' → unionF F' L ⊆ unionF F' R) ∧
      (unionF F L ⊆ unionF F R ↔ ∃ F' : Fin (n + 1) → Set (Fin n), Faithful F' ∧ unionF F' L ⊆ unionF F' R) := by
  have key {F : Fin (n + 1) → Set (Fin n)} (hF : Faithful F) (L R : Set (Fin (n + 1))) :
      unionF F L ⊆ unionF F R ↔ ∀ g ∈ L, g ≠ 0 → ∃ r ∈ R, g ≤ r := by
    have hmono : StrictMono F := fun a b hab =>
      ⟨(hF a b).1 hab.le, fun h => absurd ((hF b a).2 h) (not_le.2 hab)⟩
    have hcard : ∀ i (hi : i < n + 1), (F 0).ncard + i ≤ (F ⟨i, hi⟩).ncard := by
      intro i
      induction i with
      | zero => intro hi; exact le_rfl
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := Set.ncard_lt_ncard (hmono (show (⟨i, by omega⟩ : Fin (n + 1)) < ⟨i + 1, hi⟩ by simp [Fin.lt_def]))
          (Set.toFinite _)
        omega
    have h0 : F 0 = ∅ := by
      have h1 := hcard n (by omega)
      have h2 : (F ⟨n, by omega⟩).ncard ≤ n := by
        simpa using Set.ncard_le_ncard (Set.subset_univ (F ⟨n, by omega⟩)) (Set.toFinite _)
      exact (Set.ncard_eq_zero (Set.toFinite _)).1 (by omega)
    constructor
    · intro h g hg hg0
      by_contra! hr
      have hpos : 0 < g.val := Nat.pos_of_ne_zero fun h => hg0 (Fin.ext h)
      have hlt : (⟨g.val - 1, by omega⟩ : Fin (n + 1)) < g := by simp only [Fin.lt_def]; omega
      refine absurd ((hF g _).2 fun x hx => ?_) (not_le.2 hlt)
      obtain ⟨r, hrR, hxr⟩ := mem_unionF.1 (h (mem_unionF.2 ⟨g, hg, hx⟩))
      have hrg := hr r hrR
      exact (hF r _).1 (by simp only [Fin.le_def, Fin.lt_def] at *; omega) hxr
    · intro h x hx
      obtain ⟨g, hg, hxg⟩ := mem_unionF.1 hx
      obtain ⟨r, hr, hgr⟩ := h g hg (by rintro rfl; simp [h0] at hxg)
      exact mem_unionF.2 ⟨r, hr, (hF g r).1 hgr hxg⟩
  have hF : Faithful fun g : Fin (n + 1) => {x : Fin n | x.val < g.val} := fun g h => by
    refine ⟨fun hgh x hx => Nat.lt_of_lt_of_le (show x.val < g.val from hx) hgh, fun hs => ?_⟩
    by_contra hgh
    have hlt := not_le.1 hgh
    exact Nat.lt_irrefl h.val (@hs ⟨h.val, by have := g.isLt; simp only [Fin.lt_def] at hlt; omega⟩ hlt)
  exact ⟨_, hF, fun L R => ⟨⟨fun h F' hF' => (key hF' L R).2 ((key hF L R).1 h), fun h => h _ hF⟩,
    ⟨fun h => ⟨_, hF, h⟩, fun ⟨_, hF', h⟩ => (key hF L R).2 ((key hF' L R).1 h)⟩⟩⟩

/-! ## Bounded fibres -/

theorem union_subset_iff_of_encard_le_one [Nontrivial G] (hG : ∀ x y : G, x ≤ y → x = y) {U : Type u}
    {F : G → Set U} (hF : Faithful F) (hc : ∀ g, (F g).encard ≤ 1) (L R : Set G) :
    unionF F L ⊆ unionF F R ↔ L ⊆ R := by
  refine ⟨fun h g hg => ?_, fun h x hx => ?_⟩
  · obtain ⟨k, hk⟩ := exists_ne g
    obtain ⟨x, hx, -⟩ := Set.not_subset.1 fun hs => hk (hG _ _ ((hF g k).2 hs)).symm
    obtain ⟨r, hr, hxr⟩ := mem_unionF.1 (h (mem_unionF.2 ⟨g, hg, hx⟩))
    have hgr : F g ⊆ F r := fun y hy => Set.encard_le_one_iff.1 (hc g) y x hy hx ▸ hxr
    exact hG g r ((hF g r).2 hgr) ▸ hr
  · obtain ⟨g, hg, hxg⟩ := mem_unionF.1 hx
    exact mem_unionF.2 ⟨g, h hg, hxg⟩

theorem necessity_decider_fibre {s : ℕ} (hs : ∀ g : G, (Set.Iic g).encard ≤ s) :
    ∃ (U : Type u) (F : G → Set U), Faithful F ∧ (∀ g, (F g).encard ≤ s) ∧
      ∀ L R, unionF F L ⊆ unionF F R ↔ ∀ (V : Type u) (F' : G → Set V), Faithful F' →
        (∀ g, (F' g).encard ≤ s) → unionF F' L ⊆ unionF F' R :=
  ⟨G, downRep, downRep_faithful, hs, fun L R =>
    ⟨fun h V F' hF' _ => (forced_iff L R).2 ((downRep_iff L R).1 h) V F' hF',
    fun H => H G downRep downRep_faithful hs⟩⟩

theorem subset_union_of_encard_le_two {U : Type u} {F : G → Set U} (hF : Faithful F) {a b g : G} (ha : a ≤ g)
    (hb : b ≤ g) (hab : ¬ a ≤ b) (hba : ¬ b ≤ a) (h : (F g).encard ≤ 2) : F g ⊆ F a ∪ F b := by
  obtain ⟨x, hx, hxb⟩ := Set.not_subset.1 (mt (hF a b).2 hab)
  obtain ⟨y, hy, hya⟩ := Set.not_subset.1 (mt (hF b a).2 hba)
  have hxy : x ≠ y := by rintro rfl; exact hya hx
  rw [← (Set.toFinite {x, y}).eq_of_subset_of_encard_le
    (Set.pair_subset ((hF a g).1 ha hx) ((hF b g).1 hb hy)) (by rwa [Set.encard_pair hxy])]
  rintro z (rfl | rfl)
  exacts [.inl hx, .inr hy]

theorem possibility_decider_fibre_iff (hG : ∀ x y : G, x ≤ y → x = y) {s : ℕ} (hs : 2 ≤ s) :
    (∃ (U : Type u) (F : G → Set U), Faithful F ∧ (∀ g, (F g).encard ≤ s) ∧
      ∀ L R, unionF F L ⊆ unionF F R ↔ ∃ (V : Type u) (F' : G → Set V), Faithful F' ∧
        (∀ g, (F' g).encard ≤ s) ∧ unionF F' L ⊆ unionF F' R) ↔ ENat.card G ≤ s + 1 := by
  classical
  constructor
  · rintro ⟨U, F, hF, hc, h⟩
    have key (g h' k : G) (hgh : g ≠ h') (hgk : g ≠ k) (hhk : h' ≠ k) : F g ⊆ F h' ∪ F k := by
      have := (h {g} {h', k}).2 ⟨Option G, fun x => if x = g then {some h', some k} else if x = h' then
        {some h', none} else if x = k then {some k, none} else {some x}, fun x y => ?_, fun x => ?_, ?_⟩
      · simpa [unionF, Set.biUnion_insert] using this
      · refine ⟨fun hxy => hG x y hxy ▸ subset_rfl, fun hxy => ?_⟩
        suffices x = y from this ▸ le_rfl
        by_contra hne
        dsimp only at hxy
        split_ifs at hxy <;> simp_all [Set.subset_def]
      · refine le_trans ?_ (Nat.cast_le.2 hs)
        dsimp only
        split_ifs <;> first | exact (Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; rfl) | simp
      · simp [unionF, hgh.symm, hgk.symm, hhk.symm, Set.subset_def]
    rcases isEmpty_or_nonempty G with _ | ⟨⟨g⟩⟩
    · rw [(ENat.card_eq_zero_iff_empty G).2 ‹_›]
      exact zero_le
    have hx (k : {k // k ≠ g}) : ∃ x ∈ F g, x ∉ F k :=
      Set.not_subset.1 fun hs => k.2 (hG _ _ ((hF g k).2 hs)).symm
    choose f hfg hf using hx
    have hinj : Function.Injective fun k => (⟨f k, hfg k⟩ : F g) := fun k l hkl => by
      by_contra hne
      have hkl : f k = f l := congrArg Subtype.val hkl
      rcases key g k l k.2.symm l.2.symm (fun h => hne (Subtype.ext h)) (hfg k) with h | h
      exacts [hf k h, hf l (hkl ▸ h)]
    have h1 := (ENat.card_le_card_of_injective hinj).trans (hc g)
    have h2 : ENat.card G = ENat.card {k // k ≠ g} + 1 := by
      rw [← ENat.card_congr (Equiv.optionSubtypeNe g), ENat.card, Cardinal.mk_option, map_add, map_one, ENat.card]
    exact h2 ▸ add_le_add_left h1 1
  · intro hcard
    have : Finite G := ENat.card_lt_top.1 (hcard.trans_lt (by exact_mod_cast ENat.coe_lt_top (s + 1)))
    have := Fintype.ofFinite G
    rw [ENat.card_eq_coe_fintype_card] at hcard
    have hcard : Fintype.card G ≤ s + 1 := by exact_mod_cast hcard
    have hle (g : G) : (coupRep g).encard ≤ s := by
      have : coupRep g ⊆ {g}ᶜ := fun u hu h => hu (h ▸ le_rfl)
      refine (Set.encard_le_encard this).trans ?_
      rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_compl, Finset.card_compl]
      simp only [Set.toFinset_singleton, Finset.card_singleton, Nat.cast_le]
      omega
    exact ⟨G, coupRep, coupRep_faithful, hle, fun L R => ⟨fun h => ⟨G, coupRep, coupRep_faithful, hle, h⟩,
      fun ⟨V, F', hF', _, h⟩ => (coupRep_iff L R).2 ((possible_iff L R).1 ⟨V, F', hF', h⟩)⟩⟩

end Cascade.Organization.Containment

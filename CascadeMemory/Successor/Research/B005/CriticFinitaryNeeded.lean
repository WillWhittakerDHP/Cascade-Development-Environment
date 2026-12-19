import Research.B005.Compression

/-!
# B005 critic-3: `Finitary` is needed for `→` of `rfut_class_singleton_iff`

Research Lean (not adopted), commission B005, participant critic-3.

`I` on `ℕ`: a state resolves iff it contains no pair `{n+1, n+2}` and, if it contains `0`, it is
finite.  `I` is a genuine downward-closed issue.  The future class of `univ` is the singleton
`{univ}`, yet `0` lies in no obstruction, so `core I univ ≠ univ`: clause (a) of the
characterization fails although the class is a singleton.  (`0` is pinned only by the infinite
non-resolving state `evens`, whose every finite part resolves.)
-/

namespace B005.CriticFinitary

open Inquiry.Resolution B004.OverlapResolution B005.RestrictionFutures B005.Compression

def Ipin : Issue ℕ := {s | (s.Finite ∨ 0 ∉ s) ∧ ∀ n, ¬ (n + 1 ∈ s ∧ n + 2 ∈ s)}

theorem Ipin_down : ∀ s t, t ⊆ s → s ∈ Ipin → t ∈ Ipin := by
  rintro s t hts ⟨h1, h2⟩
  refine ⟨?_, fun n hn => h2 n ⟨hts hn.1, hts hn.2⟩⟩
  rcases h1 with h | h
  · exact Or.inl (h.subset hts)
  · exact Or.inr fun h0 => h (hts h0)

theorem isIssue_Ipin : IsIssue Ipin := by
  refine ⟨⟨Or.inl Set.finite_empty, fun n h => h.1⟩, fun s t h hs => Ipin_down s t h hs,
    fun w => ⟨Or.inl (Set.finite_singleton w), fun n ⟨h1, h2⟩ => ?_⟩⟩
  simp only [Set.mem_singleton_iff] at h1 h2
  omega

def evens : Set ℕ := {n | n % 2 = 0}

theorem evens_infinite : evens.Infinite := by
  exact Set.infinite_of_forall_exists_gt fun a =>
    ⟨2 * (a + 1), show (2 * (a + 1)) % 2 = 0 by omega, by omega⟩

theorem evens_notMem : evens ∉ Ipin := by
  rintro ⟨h | h, -⟩
  · exact evens_infinite h
  · exact h (by simp [evens])

theorem evens_erase_mem (s : Set ℕ) (hs : s ⊆ evens) (h0 : 0 ∉ s) : s ∈ Ipin := by
  refine ⟨Or.inr h0, fun n ⟨h1, h2⟩ => ?_⟩
  have a := hs h1; have b := hs h2
  simp only [evens, Set.mem_ofPred_eq] at a b
  omega

/-- The future class of `univ` is a singleton. -/
theorem class_univ_singleton : ∀ Γ', RFut Ipin Set.univ Γ' → Γ' = Set.univ := by
  intro Γ' h
  apply Set.eq_univ_of_forall
  intro m
  by_contra hm
  rcases m with _ | k
  · -- `0` is pinned by `evens`
    have h1 : Set.univ ∩ evens ∉ Ipin := by rw [Set.univ_inter]; exact evens_notMem
    exact h1 ((h evens).2 (evens_erase_mem _ Set.inter_subset_right
      fun h0 => hm h0.1))
  · -- `k+1` is pinned by the pair `{k+1, k+2}`
    have h1 : Set.univ ∩ {k + 1, k + 2} ∉ Ipin := by
      rintro ⟨-, h⟩
      exact h k ⟨⟨trivial, Or.inl rfl⟩, ⟨trivial, Or.inr rfl⟩⟩
    apply h1
    refine (h {k + 1, k + 2}).2 ⟨Or.inl ((Set.toFinite {k + 1, k + 2}).subset
      Set.inter_subset_right), fun n ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at a2 b2
    rcases a2 with a2 | a2 <;> rcases b2 with b2 | b2
    · omega
    · have : n = k := by omega
      subst this; exact hm a1
    · omega
    · omega

/-- `0` lies in no obstruction of `Ipin`. -/
theorem zero_not_mem_obstruction (S : Set ℕ) (hS : IsObstruction Ipin S) : 0 ∉ S := by
  intro h0
  obtain ⟨hSn, hmin⟩ := hS
  by_cases hfin : S.Finite
  · -- then `S` contains a pair `{n+1,n+2}`, which itself does not resolve
    have : ¬ ∀ n, ¬ (n + 1 ∈ S ∧ n + 2 ∈ S) := fun h => hSn ⟨Or.inl hfin, h⟩
    push Not at this
    obtain ⟨n, h1, h2⟩ := this
    have hT : ({n + 1, n + 2} : Set ℕ) ⊂ S := by
      refine Set.ssubset_iff_subset_ne.2 ⟨?_, fun e => ?_⟩
      · intro x hx; rcases hx with rfl | rfl; exacts [h1, h2]
      · have : (0 : ℕ) ∈ ({n + 1, n + 2} : Set ℕ) := e ▸ h0
        simp at this
    exact (hmin _ hT).2 n ⟨Or.inl rfl, Or.inr rfl⟩
  · -- infinite with `0`: removing another point keeps it infinite with `0`
    obtain ⟨x, hx, hx0⟩ : ∃ x ∈ S, x ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hfin ((Set.finite_singleton 0).subset fun y hy => hne y hy)
    have hT := hmin (S \ {x}) (Set.sdiff_singleton_ssubset.2 hx)
    rcases hT.1 with h | h
    · exact hfin ((h.insert x).subset fun y hy => by
        by_cases e : y = x
        · exact Or.inl e
        · exact Or.inr ⟨hy, e⟩)
    · exact h ⟨h0, fun e => hx0 (Set.mem_singleton_iff.1 e).symm⟩

theorem core_univ_ne : core Ipin Set.univ ≠ Set.univ := by
  intro h
  have : (0 : ℕ) ∈ core Ipin Set.univ := by rw [h]; trivial
  obtain ⟨S, hS, h0⟩ := this
  exact zero_not_mem_obstruction S hS.2 h0

/-- **Witness.** For a genuine downward-closed issue, the future class of `univ` is a singleton while
`core ≠ univ`: the `→` direction of `rfut_class_singleton_iff` fails without `Finitary`. -/
theorem finitary_needed :
    IsIssue Ipin ∧ (∀ Γ', RFut Ipin Set.univ Γ' → Γ' = Set.univ) ∧
      core Ipin Set.univ ≠ Set.univ ∧ ¬ Finitary Ipin :=
  ⟨isIssue_Ipin, class_univ_singleton, core_univ_ne, fun hI => core_univ_ne
    ((rfut_class_singleton_iff Ipin_down hI Set.univ).1 class_univ_singleton).1⟩

end B005.CriticFinitary

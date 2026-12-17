import Research.A008.CriticPartner

/-!
# A008 / B020: total left sides — refinement is union-closure plus `univ`

Research Lean (B020 formalizer-2). Answers the open question of `ft486vyz` §4: for total left
sides (`∀ u, ∃ t, L u t`) on a nonempty reading type, agreement of hitting profiles on `𝒮`
forces agreement on `𝒮'` iff every `S' ∈ 𝒮'` is a union of members of `𝒮` or is `univ`.
Sufficiency is `Research.A008.Partner.Critic.total_univ_free` with
`profileEq_of_subset_unionClosure`; necessity reuses the witness of
`Research.A008.Partner.mem_unionClosure_of_forall` (fibres `{t} ∪ Sᶜ` and `Sᶜ`), which are
total exactly when `S ≠ univ`.
-/

namespace Research.A008.Partner.Total

open Set Research.A008.Partner

variable {U T : Type*}

/-! A left side `L` is total when every reading relates to some interface value:
`Relator.LeftTotal L`, that is `∀ u, ∃ t, L u t`. -/

/-- Union-closure of `insert univ 𝒮` is union-closure of `𝒮` plus `univ`. -/
theorem mem_unionClosure_insert_univ_iff {𝒮 : Set (Set T)} {S : Set T} :
    S ∈ UnionClosure (insert univ 𝒮) ↔ S ∈ UnionClosure 𝒮 ∨ S = univ := by
  constructor
  · rintro ⟨F, hF, rfl⟩
    by_cases hu : univ ∈ F
    · right
      exact eq_univ_of_univ_subset (subset_sUnion_of_mem hu)
    · left
      refine ⟨F, fun A hA => ?_, rfl⟩
      rcases hF hA with h | h
      · exact absurd (h ▸ hA) hu
      · exact h
  · rintro (⟨F, hF, rfl⟩ | rfl)
    · exact ⟨F, hF.trans (subset_insert _ _), rfl⟩
    · exact ⟨{univ}, singleton_subset_iff.2 (mem_insert _ _), (sUnion_singleton _).symm⟩

/-- **Necessity for total sides.** If equal profiles on `𝒮` force equal hits on `S` for every
pair of total left sides on a nonempty `U`, then `S` is a union of members of `𝒮` or `univ`. -/
theorem mem_unionClosure_or_univ_of_forall_total [Nonempty U] {𝒮 : Set (Set T)} {S : Set T}
    (h : ∀ L L' : U → T → Prop, Relator.LeftTotal L → Relator.LeftTotal L' → ProfileEq 𝒮 L L' →
      ∀ u, (Hits L u S ↔ Hits L' u S)) :
    S ∈ UnionClosure 𝒮 ∨ S = univ := by
  by_cases hS : S = univ
  · exact Or.inr hS
  left
  obtain ⟨s, hs⟩ : ∃ s, s ∉ S := by
    by_contra hne
    push_neg at hne
    exact hS (eq_univ_of_forall hne)
  refine ⟨{A | A ∈ 𝒮 ∧ A ⊆ S}, fun A hA => hA.1, ?_⟩
  apply Set.Subset.antisymm
  · intro t htS
    by_contra hnot
    obtain ⟨u0⟩ := ‹Nonempty U›
    have key := h (fun _ x => x = t ∨ x ∉ S) (fun _ x => x ∉ S)
      (fun _ => ⟨s, Or.inr hs⟩) (fun _ => ⟨s, hs⟩) ?_ u0
    · obtain ⟨x, hxS, hx⟩ := key.1 ⟨t, htS, Or.inl rfl⟩
      exact hx hxS
    · intro u A hA
      constructor
      · rintro ⟨x, hxA, hx | hx⟩
        · have htA : t ∈ A := hx ▸ hxA
          by_contra hno
          apply hnot
          refine ⟨A, ⟨hA, fun y hyA => ?_⟩, htA⟩
          by_contra hyS
          exact hno ⟨y, hyA, hyS⟩
        · exact ⟨x, hxA, hx⟩
      · rintro ⟨x, hxA, hx⟩
        exact ⟨x, hxA, Or.inr hx⟩
  · exact Set.sUnion_subset fun A hA => hA.2

/-- **Total left sides: refinement is union-closure plus `univ`.** On a nonempty reading type,
agreement on `𝒮` forces agreement on `𝒮'` for every pair of total left sides iff every member
of `𝒮'` lies in `UnionClosure 𝒮` or is `univ`. -/
theorem profileEq_imp_iff_total [Nonempty U] (𝒮 𝒮' : Set (Set T)) :
    (∀ L L' : U → T → Prop, Relator.LeftTotal L → Relator.LeftTotal L' → ProfileEq 𝒮 L L' →
        ProfileEq 𝒮' L L') ↔
      ∀ S' ∈ 𝒮', S' ∈ UnionClosure 𝒮 ∨ S' = univ := by
  constructor
  · intro h S' hS'
    exact mem_unionClosure_or_univ_of_forall_total
      (fun L L' hL hL' hp u => h L L' hL hL' hp u S' hS')
  · intro h L L' hL hL' hp
    refine profileEq_of_subset_unionClosure (𝒮 := insert univ 𝒮) ?_
      (Critic.total_univ_free 𝒮 L L' hL hL' hp)
    intro S' hS'
    exact mem_unionClosure_insert_univ_iff.2 (h S' hS')

/-- The same criterion, as inclusion in the union-closure of `insert univ 𝒮`. -/
theorem profileEq_imp_iff_total_subset [Nonempty U] (𝒮 𝒮' : Set (Set T)) :
    (∀ L L' : U → T → Prop, Relator.LeftTotal L → Relator.LeftTotal L' → ProfileEq 𝒮 L L' →
        ProfileEq 𝒮' L L') ↔
      𝒮' ⊆ UnionClosure (insert univ 𝒮) := by
  rw [profileEq_imp_iff_total]
  exact ⟨fun h S hS => mem_unionClosure_insert_univ_iff.2 (h S hS),
    fun h S hS => mem_unionClosure_insert_univ_iff.1 (h hS)⟩

/-- **Boundary / separation.** On `Bool` with `𝒮 = ∅`: total sides agreeing on `∅` (always)
agree on `univ`, though `univ ∉ UnionClosure ∅`; for arbitrary relations they do not
(fibres `univ` and `∅`); and totality does not buy a proper set (`{true}` still fails). -/
theorem total_needs_less :
    (∀ L L' : Unit → Bool → Prop, Relator.LeftTotal L → Relator.LeftTotal L' → ProfileEq ∅ L L' →
        ProfileEq {univ} L L') ∧
      (univ : Set Bool) ∉ UnionClosure (∅ : Set (Set Bool)) ∧
      ¬ (∀ L L' : Unit → Bool → Prop, ProfileEq ∅ L L' → ProfileEq {univ} L L') ∧
      ¬ (∀ L L' : Unit → Bool → Prop, Relator.LeftTotal L → Relator.LeftTotal L' → ProfileEq ∅ L L' →
        ProfileEq {{true}} L L') := by
  have hnot : (univ : Set Bool) ∉ UnionClosure (∅ : Set (Set Bool)) := by
    rintro ⟨F, hF, hU⟩
    rw [subset_empty_iff] at hF
    subst hF
    have : true ∈ ⋃₀ (∅ : Set (Set Bool)) := hU ▸ trivial
    simp at this
  refine ⟨?_, hnot, ?_, ?_⟩
  · exact (profileEq_imp_iff_total _ _).2 (by rintro S' rfl; exact Or.inr rfl)
  · intro h
    have := h (fun _ _ => True) (fun _ _ => False) (by intro u S hS; exact absurd hS id)
      () univ rfl
    simp [Hits] at this
  · intro h
    have := (profileEq_imp_iff_total _ _).1 h {true} rfl
    rcases this with hm | he
    · obtain ⟨F, hF, hU⟩ := hm
      rw [subset_empty_iff] at hF
      subst hF
      have : true ∈ ⋃₀ (∅ : Set (Set Bool)) := hU ▸ rfl
      simp at this
    · have : false ∈ ({true} : Set Bool) := he ▸ trivial
      simp at this

end Research.A008.Partner.Total

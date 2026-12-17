import Research.A007.Joint

/-!
# A007: withdrawal lemmas — reduced summaries, witnesses, supports

Research Lean, commission A007 (formalizer-1). Not part of any release.
What only the `lab/a007-joint` version of `Research/A007/Joint.lean` held: the reduced windows and
their withdrawal lemmas, the violated-window characterization of `J`, and the hitting forms of
"`r` extends in `J(D)`".  The interface section and the definitions `J`, `J_mono`, `IsSupport` are in
`Research/A007/Joint.lean`.
-/

namespace Research.A007

section Withdraw

variable {X ι W Y : Type}

/-! ### 3. Reduced summaries -/

/-- Globally reduced windows: `E'_i := π_i[J(∅)]`. -/
def reduced (Γ : Set X) (π : ι → X → W) (E : ι → Set W) : ι → Set W :=
  fun i => π i '' J Γ π E ∅

theorem reduced_sub (Γ : Set X) (π : ι → X → W) (E : ι → Set W) (i : ι) :
    reduced Γ π E i ⊆ E i := by
  rintro _ ⟨x, ⟨_, hE⟩, rfl⟩
  exact hE i (Set.notMem_empty i)

/-- Reduction can only lose configurations under withdrawal: `J'(D) ⊆ J(D)`. -/
theorem reduced_withdraw_sub (Γ : Set X) (π : ι → X → W) (E : ι → Set W) (D : Set ι) :
    J Γ π (reduced Γ π E) D ⊆ J Γ π E D :=
  fun _ ⟨hx, hE⟩ => ⟨hx, fun i hi => reduced_sub Γ π E i (hE i hi)⟩

/-- Reduction preserves the unwithdrawn solution set: `J'(∅) = J(∅)`. -/
theorem reduced_empty (Γ : Set X) (π : ι → X → W) (E : ι → Set W) :
    J Γ π (reduced Γ π E) ∅ = J Γ π E ∅ := by
  apply le_antisymm (reduced_withdraw_sub Γ π E ∅)
  intro x hx
  exact ⟨hx.1, fun i _ => ⟨x, hx, rfl⟩⟩

/-! ### 4. Witness characterization -/

/-- Windows violated by `x`. -/
def viol (π : ι → X → W) (E : ι → Set W) (x : X) : Set ι :=
  {i | π i x ∉ E i}

theorem mem_J_iff_viol (Γ : Set X) (π : ι → X → W) (E : ι → Set W) (D : Set ι) (x : X) :
    x ∈ J Γ π E D ↔ x ∈ Γ ∧ viol π E x ⊆ D := by
  simp only [J, viol, Set.mem_ofPred_eq, Set.subset_def]
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, fun i hi => by_contra fun hD => hi (h i hD)⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, fun i hD => by_contra fun hi => hD (h i hi)⟩

/-- A reading `r` of `ρ` (e.g. the projection to a coordinate set `S`) extends in `J(D)` iff some
configuration of `Γ` with that reading violates only withdrawn windows. -/
theorem extends_iff_viol (Γ : Set X) (π : ι → X → W) (E : ι → Set W) (D : Set ι)
    (ρ : X → Y) (r : Y) :
    r ∈ ρ '' J Γ π E D ↔ ∃ x ∈ Γ, ρ x = r ∧ viol π E x ⊆ D := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, ((mem_J_iff_viol Γ π E D x).1 hx).1, rfl, ((mem_J_iff_viol Γ π E D x).1 hx).2⟩
  · rintro ⟨x, hx, rfl, hv⟩
    exact ⟨x, (mem_J_iff_viol Γ π E D x).2 ⟨hx, hv⟩, rfl⟩

theorem isSupport_iff (Γ : Set X) (π : ι → X → W) (E : ι → Set W) (ρ : X → Y) (r : Y)
    (C : Set ι) :
    IsSupport Γ π E ρ r C ↔ r ∉ ρ '' J Γ π E Cᶜ := by
  simp only [IsSupport, J, Set.mem_compl_iff, not_not]

theorem isSupport_mono (Γ : Set X) (π : ι → X → W) (E : ι → Set W) (ρ : X → Y) (r : Y)
    {C C' : Set ι} (h : C ⊆ C') (hC : IsSupport Γ π E ρ r C) : IsSupport Γ π E ρ r C' := by
  rw [isSupport_iff] at hC ⊢
  exact fun hr => hC (Set.image_mono (J_mono Γ π E (Set.compl_subset_compl.2 h)) hr)

/-- Hitting form (no finiteness needed): `r` extends in `J(D)` iff `D` meets every support. -/
theorem extends_iff_hits (Γ : Set X) (π : ι → X → W) (E : ι → Set W) (D : Set ι)
    (ρ : X → Y) (r : Y) :
    r ∈ ρ '' J Γ π E D ↔ ∀ C, IsSupport Γ π E ρ r C → (D ∩ C).Nonempty := by
  constructor
  · intro hr C hC
    rw [isSupport_iff] at hC
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsub : D ⊆ Cᶜ := fun i hD hC' => (hne ▸ (⟨hD, hC'⟩ : i ∈ D ∩ C) : i ∈ (∅ : Set ι))
    exact hC (Set.image_mono (J_mono Γ π E hsub) hr)
  · intro h
    by_contra hr
    have hC : IsSupport Γ π E ρ r Dᶜ := by rwa [isSupport_iff, compl_compl]
    obtain ⟨i, hD, hDc⟩ := h Dᶜ hC
    exact hDc hD

/-- Minimal-support form, for finitely many windows: `r` extends in `J(D)` iff `D` meets every
inclusion-minimal support. -/
theorem extends_iff_hits_minimal [Finite ι] (Γ : Set X) (π : ι → X → W) (E : ι → Set W)
    (D : Set ι) (ρ : X → Y) (r : Y) :
    r ∈ ρ '' J Γ π E D ↔
      ∀ C, Minimal (IsSupport Γ π E ρ r) C → (D ∩ C).Nonempty := by
  constructor
  · intro hr C hC
    exact (extends_iff_hits Γ π E D ρ r).1 hr C hC.prop
  · intro h
    by_contra hr
    have hC : IsSupport Γ π E ρ r Dᶜ := by rwa [isSupport_iff, compl_compl]
    obtain ⟨C, hCD, hmin⟩ :=
      (Set.toFinite {C : Set ι | IsSupport Γ π E ρ r C}).exists_le_minimal hC
    obtain ⟨i, hD, hCi⟩ := h C hmin
    exact hCD hCi hD

end Withdraw

end Research.A007

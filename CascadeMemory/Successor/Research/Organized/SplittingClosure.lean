import Mathlib

/-!
# Finest splittings: the admission-respecting join, and infinite products with finite exclusion

Cards gbj7be7j and p7287gk3 (B3-A08).  The definitions `glue`, `Splits`, `Agree`, `Local`, `SplitsS`,
`RelSplits` and the lemmas `glue_agree`, `splits_iff_conj`, `splits_meet`, `splits_of_ker`, `splitsS_inf`,
`splitsS_top`, `relSplits_iff_of_splits` were first given in `B3A08.Grouping`
(lab/rr15-a08 6507490, `COMMISSIONS/B3-A08/organized/Grouping.lean`); they are declared here, once, and
`Grouping.lean` imports this file.

* `splitsS_iff_le_finest`: for nonempty `A` with finest splitting `r`, `A` splits along `s` iff `r ≤ s`.
* `respecting_iff` (gbj7be7j): for nonempty `D = C ∩ Γ`, with `rΓ`, `rD` finest for `Γ` and `D`, a partition
  `b` respects `Γ` and implements `C` on `Γ` iff `rΓ ≤ b` and `rD ≤ b`; `finest_respecting`: the finest such
  partition is `rΓ ⊔ rD`.
* `splitsS_sInf_of_finiteExclusion` (p7287gk3): if `C` is nonempty and every configuration outside `C` is
  excluded by its restriction to a finite set of coordinates, the meet of any family of splitting
  partitions splits; hence `exists_finest_of_finiteExclusion` (no finiteness of coordinates or values).
* `FiniteSupport.*`: the set of finitely supported `ℕ → Bool` tuples fails the exclusion premise at the
  all-true tuple.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace RR18.SplittingClosure

section Splitting

variable {ι : Type} {X : ι → Type}

/-- Glue a family of configurations along a grouping: coordinate `i` is read from the member chosen
for `i`'s group. -/
def glue {κ : Type} (blk : ι → κ) (y : κ → ∀ i, X i) : ∀ i, X i := fun i => y (blk i) i

/-- `C` **splits along** `blk`: gluing members of `C` group by group stays in `C`. -/
def Splits {κ : Type} (blk : ι → κ) (C : Set (∀ i, X i)) : Prop :=
  ∀ y : κ → ∀ i, X i, (∀ k, y k ∈ C) → glue blk y ∈ C

/-- Two configurations agree on group `k`. -/
def Agree {κ : Type} (blk : ι → κ) (k : κ) (x y : ∀ i, X i) : Prop := ∀ i, blk i = k → x i = y i

/-- A condition reads only group `k`. -/
def Local {κ : Type} (blk : ι → κ) (k : κ) (P : (∀ i, X i) → Prop) : Prop :=
  ∀ x y, Agree blk k x y → (P x ↔ P y)

theorem glue_agree {κ : Type} (blk : ι → κ) (y : κ → ∀ i, X i) (k : κ) :
    Agree blk k (glue blk y) (y k) := fun i hi => by simp [glue, hi]

/-- `C` splits along `blk` (is closed under gluing) iff it is a conjunction of conditions each reading
only one group. -/
theorem splits_iff_conj {κ : Type} (blk : ι → κ) (C : Set (∀ i, X i)) :
    Splits blk C ↔
      ∃ P : κ → (∀ i, X i) → Prop, (∀ k, Local blk k (P k)) ∧ ∀ x, x ∈ C ↔ ∀ k, P k x := by
  constructor
  swap
  · rintro ⟨P, hloc, hC⟩ y hy
    refine (hC _).2 fun k => ?_
    exact ((hloc k) _ _ (glue_agree blk y k)).2 (((hC (y k)).1 (hy k)) k)
  · intro h
    refine ⟨fun k x => ∃ z ∈ C, Agree blk k x z, ?_, fun x => ⟨fun hx k => ⟨x, hx, fun _ _ => rfl⟩, ?_⟩⟩
    · intro k x y hxy
      constructor
      · rintro ⟨z, hz, hxz⟩
        exact ⟨z, hz, fun i hi => (hxy i hi).symm.trans (hxz i hi)⟩
      · rintro ⟨z, hz, hyz⟩
        exact ⟨z, hz, fun i hi => (hxy i hi).trans (hyz i hi)⟩
    · intro hx
      choose z hz hxz using hx
      have e : glue blk z = x := funext fun i => ((hxz (blk i)) i rfl).symm
      exact e ▸ h z hz

/-- The one-group grouping always splits: every criterion is "a whole-level condition". -/
theorem splits_trivial (C : Set (∀ i, X i)) : Splits (fun _ : ι => ()) C := fun y hy => hy ()

/-- **The meet theorem.**  Splitting along two groupings gives splitting along their common
refinement. -/
theorem splits_meet {κ₁ κ₂ : Type} (b₁ : ι → κ₁) (b₂ : ι → κ₂) {C : Set (∀ i, X i)}
    (h₁ : Splits b₁ C) (h₂ : Splits b₂ C) : Splits (fun i => (b₁ i, b₂ i)) C := by
  intro y hy
  have hw : ∀ k₁, glue b₂ (fun k₂ => y (k₁, k₂)) ∈ C := fun k₁ => h₂ _ fun k₂ => hy (k₁, k₂)
  exact h₁ _ hw

/-- Splitting is invariant under any grouping with a finer kernel, for nonempty criteria. -/
theorem splits_of_ker {κ κ' : Type} (b : ι → κ) (b' : ι → κ') {C : Set (∀ i, X i)} (hne : C.Nonempty)
    (hker : ∀ i j, b i = b j → b' i = b' j) (h : Splits b C) : Splits b' C := by
  classical
  intro y hy
  obtain ⟨c, hc⟩ := hne
  let z : κ → ∀ i, X i := fun k => if hk : ∃ i, b i = k then y (b' hk.choose) else c
  have hz : ∀ k, z k ∈ C := by
    intro k
    by_cases hk : ∃ i, b i = k
    · simp only [z, dif_pos hk]; exact hy _
    · simp only [z, dif_neg hk]; exact hc
  have e : glue b z = glue b' y := by
    funext i
    have hk : ∃ j, b j = b i := ⟨i, rfl⟩
    simp only [glue, z, dif_pos hk]
    rw [hker _ _ hk.choose_spec]
  exact e ▸ h z hz

/-- Splitting along a partition presented as a setoid. -/
def SplitsS (r : Setoid ι) (C : Set (∀ i, X i)) : Prop := Splits (Quotient.mk r) C

theorem splitsS_inf {r s : Setoid ι} {C : Set (∀ i, X i)} (hne : C.Nonempty)
    (hr : SplitsS r C) (hs : SplitsS s C) : SplitsS (r ⊓ s) C := by
  have hm := splits_meet (Quotient.mk r) (Quotient.mk s) hr hs
  refine splits_of_ker _ _ hne ?_ hm
  intro i j e
  simp only [Prod.mk.injEq] at e
  exact Quotient.sound ⟨Quotient.exact e.1, Quotient.exact e.2⟩

theorem splitsS_top (C : Set (∀ i, X i)) (hne : C.Nonempty) : SplitsS (⊤ : Setoid ι) C :=
  splits_of_ker (fun _ => ()) _ hne (fun i j _ => Quotient.sound trivial) (splits_trivial C)

/-- `C` agrees **on the admitted family** `Γ` with a conjunction of group-local conditions. -/
def RelSplits {κ : Type} (blk : ι → κ) (Γ C : Set (∀ i, X i)) : Prop :=
  ∃ P : κ → (∀ i, X i) → Prop, (∀ k, Local blk k (P k)) ∧ ∀ x ∈ Γ, x ∈ C ↔ ∀ k, P k x

/-- **When the admitted family itself splits along the grouping, relative splitting is splitting of
the admitted part of the criterion.** -/
theorem relSplits_iff_of_splits {κ : Type} (blk : ι → κ) {Γ : Set (∀ i, X i)} (hΓ : Splits blk Γ)
    (C : Set (∀ i, X i)) : RelSplits blk Γ C ↔ Splits blk (C ∩ Γ) := by
  constructor
  · rintro ⟨P, hl, h⟩ y hy
    have hg : glue blk y ∈ Γ := hΓ y fun k => (hy k).2
    refine ⟨(h _ hg).2 fun k => ?_, hg⟩
    exact ((hl k) _ _ (glue_agree blk y k)).2 ((h (y k) (hy k).2).1 (hy k).1 k)
  · intro hs
    obtain ⟨P, hl, h⟩ := (splits_iff_conj blk _).1 hs
    exact ⟨P, hl, fun x hx => ⟨fun hc => (h x).1 ⟨hc, hx⟩, fun hp => ((h x).2 hp).1⟩⟩

end Splitting

section Join

variable {ι : Type} {X : ι → Type}

/-- `r` is the finest partition along which `A` splits. -/
def IsFinest (r : Setoid ι) (A : Set (∀ i, X i)) : Prop :=
  SplitsS r A ∧ ∀ s : Setoid ι, SplitsS s A → r ≤ s

/-- **Ordinary splittings of a nonempty set are exactly the coarsenings of its finest splitting.** -/
theorem splitsS_iff_le_finest {r : Setoid ι} {A : Set (∀ i, X i)} (hne : A.Nonempty)
    (hr : IsFinest r A) (s : Setoid ι) : SplitsS s A ↔ r ≤ s := by
  refine ⟨hr.2 s, fun h => ?_⟩
  exact splits_of_ker (Quotient.mk r) (Quotient.mk s) hne
    (fun i j e => Quotient.sound (h (Quotient.exact e))) hr.1

/-- **Respecting `Γ` and implementing `C` on `Γ` is lying above both finest partitions.** -/
theorem respecting_iff {Γ C : Set (∀ i, X i)} (hD : (C ∩ Γ).Nonempty) {rΓ rD : Setoid ι}
    (hΓ : IsFinest rΓ Γ) (hDf : IsFinest rD (C ∩ Γ)) (b : Setoid ι) :
    (SplitsS b Γ ∧ RelSplits (Quotient.mk b) Γ C) ↔ rΓ ≤ b ∧ rD ≤ b := by
  have hΓne : Γ.Nonempty := hD.mono Set.inter_subset_right
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(splitsS_iff_le_finest hΓne hΓ b).1 h1, (splitsS_iff_le_finest hD hDf b).1 ?_⟩
    exact (relSplits_iff_of_splits _ h1 C).1 h2
  · rintro ⟨h1, h2⟩
    have hb : SplitsS b Γ := (splitsS_iff_le_finest hΓne hΓ b).2 h1
    exact ⟨hb, (relSplits_iff_of_splits _ hb C).2 ((splitsS_iff_le_finest hD hDf b).2 h2)⟩

/-- **The finest admission-respecting relative splitting is the join `rΓ ⊔ rD`.** -/
theorem finest_respecting {Γ C : Set (∀ i, X i)} (hD : (C ∩ Γ).Nonempty) {rΓ rD : Setoid ι}
    (hΓ : IsFinest rΓ Γ) (hDf : IsFinest rD (C ∩ Γ)) :
    IsLeast {b : Setoid ι | SplitsS b Γ ∧ RelSplits (Quotient.mk b) Γ C} (rΓ ⊔ rD) := by
  refine ⟨(respecting_iff hD hΓ hDf _).2 ⟨le_sup_left, le_sup_right⟩, ?_⟩
  intro b hb
  obtain ⟨h1, h2⟩ := (respecting_iff hD hΓ hDf b).1 hb
  exact sup_le h1 h2

end Join

section Infinite

variable {ι : Type} {X : ι → Type}

/-- Every configuration outside `C` is excluded by its restriction to finitely many coordinates. -/
def FiniteExclusion (C : Set (∀ i, X i)) : Prop :=
  ∀ x, x ∉ C → ∃ F : Finset ι, ∀ c ∈ C, ¬ ∀ i ∈ F, c i = x i

/-- Finite meets of splitting partitions split (from `splitsS_inf`, `splitsS_top`). -/
theorem splitsS_finset_inf {C : Set (∀ i, X i)} (hne : C.Nonempty) {β : Type} (P : Finset β)
    (r : β → Setoid ι) (hr : ∀ b ∈ P, SplitsS (r b) C) : SplitsS (P.inf r) C := by
  classical
  induction P using Finset.induction_on with
  | empty => simpa using splitsS_top C hne
  | insert b P hb ih =>
    rw [Finset.inf_insert]
    exact splitsS_inf hne (hr b (Finset.mem_insert_self b P))
      (ih fun b' hb' => hr b' (Finset.mem_insert_of_mem hb'))

/-- **Finite exclusion makes splitting closed under arbitrary meets.** -/
theorem splitsS_sInf_of_finiteExclusion {C : Set (∀ i, X i)} (hne : C.Nonempty)
    (hfe : FiniteExclusion C) (R : Set (Setoid ι)) (hR : ∀ r ∈ R, SplitsS r C) :
    SplitsS (sInf R) C := by
  classical
  intro y hy
  by_contra hz
  obtain ⟨F, hF⟩ := hfe _ hz
  obtain ⟨c, hc⟩ := hne
  -- for each separated pair in F × F choose a member of R separating it
  have hsep : ∀ p : ι × ι, ∃ r : Setoid ι, (¬ (sInf R) p.1 p.2) → r ∈ R ∧ ¬ r p.1 p.2 := by
    intro p
    by_cases hp : (sInf R) p.1 p.2
    · exact ⟨⊤, fun h => absurd hp h⟩
    · have : ¬ ∀ r ∈ R, r p.1 p.2 := by
        intro hall
        exact hp (Setoid.sInf_iff.2 hall)
      push_neg at this
      obtain ⟨r, hr, hnr⟩ := this
      exact ⟨r, fun _ => ⟨hr, hnr⟩⟩
  choose ρ hρ using hsep
  let P : Finset (ι × ι) := (F ×ˢ F).filter (fun p => ¬ (sInf R) p.1 p.2)
  let rF : Setoid ι := P.inf ρ
  have hrF : SplitsS rF C := splitsS_finset_inf ⟨c, hc⟩ P ρ (fun p hp =>
    hR _ ((hρ p) (Finset.mem_filter.1 hp).2).1)
  -- on F, rF agrees with sInf R
  have hle : sInf R ≤ rF := by
    apply Finset.le_inf
    intro p hp
    have hmem := ((hρ p) (Finset.mem_filter.1 hp).2).1
    exact sInf_le hmem
  have hF_eq : ∀ i ∈ F, ∀ j ∈ F, rF i j → (sInf R) i j := by
    intro i hi j hj hij
    by_contra hn
    have hp : (i, j) ∈ P := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi, hj⟩, hn⟩
    have h1 : rF ≤ ρ (i, j) := Finset.inf_le hp
    exact ((hρ (i, j)) hn).2 (h1 hij)
  -- glue along rF from the witnesses used for z
  let w : Quotient rF → ∀ i, X i := fun q =>
    if hq : ∃ i ∈ F, Quotient.mk rF i = q then y (Quotient.mk (sInf R) hq.choose) else c
  have hw : ∀ q, w q ∈ C := by
    intro q
    by_cases hq : ∃ i ∈ F, Quotient.mk rF i = q
    · simp only [w, dif_pos hq]; exact hy _
    · simp only [w, dif_neg hq]; exact hc
  have hg := hrF w hw
  apply hF _ hg
  intro i hi
  have hq : ∃ j ∈ F, Quotient.mk rF j = Quotient.mk rF i := ⟨i, hi, rfl⟩
  simp only [glue, w, dif_pos hq]
  obtain ⟨hj, hji⟩ := hq.choose_spec
  have : (sInf R) hq.choose i := hF_eq _ hj _ hi (Quotient.exact hji)
  rw [Quotient.sound this]

/-- **A finest splitting exists under finite exclusion**, with no finiteness of coordinates or values. -/
theorem exists_finest_of_finiteExclusion {C : Set (∀ i, X i)} (hne : C.Nonempty)
    (hfe : FiniteExclusion C) : ∃ r : Setoid ι, IsFinest r C :=
  ⟨sInf {r | SplitsS r C}, splitsS_sInf_of_finiteExclusion hne hfe _ (fun _ h => h),
    fun _ hs => sInf_le hs⟩

end Infinite

namespace FiniteSupport

/-- Finitely supported Boolean tuples. -/
def C : Set (ℕ → Bool) := {x | {i | x i = true}.Finite}

/-- The all-true tuple is outside `C`, yet every finite restriction of it is realized in `C`:
the finite exclusion premise fails. -/
theorem not_finiteExclusion : ¬ FiniteExclusion C := by
  intro h
  have hout : (fun _ => true : ℕ → Bool) ∉ C := by
    simp [C, Set.infinite_univ]
  obtain ⟨F, hF⟩ := h _ hout
  apply hF (fun i => decide (i ∈ F))
  · show {i | decide (i ∈ F) = true}.Finite
    simpa using F.finite_toSet
  · intro i hi; simp [hi]

end FiniteSupport

end RR18.SplittingClosure

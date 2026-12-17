import Research.B027.HistoryRecords

open B027.HistoryRecords.Ex7 (v Ψ)


/-!
# B027 · History records, follow-ups (formalizer-1)

Nothing here is adopted.

* **A. Item 9, exact condition.**  `StepDet 𝒞`: over the families `H` of a class `𝒞`, `D'` is a
  function of `D`.  Over all families (`𝒞 = Set.univ`) this holds iff the covering condition holds
  (`det_iff_stepCover`), and it implies a `T` indexed by `(Ψ-type, reading)`.  Over the finite
  families it is monotonicity of successor readings in the type (`stepDet_finite_iff_monotone`);
  so monotonicity is the same determinism asked of fewer families (`StepDet.mono`), and when every
  type is finite the two classes agree (`stepDet_univ_iff_finite`).  A type-indexed `T` alone is
  not enough (`ExA.typeT_not_enough`), and for infinite types the finite families are not enough
  (`ExChain.monotone_not_enough`).
* **B. Admit/withdraw minimality.**  `(H, A) ~ (H', A')` (equal answers after every op sequence)
  iff `D H = D H'` and the symmetric difference of `A, A'` is inert for `D H`
  (`opEquiv_iff`); a finite set is inert iff each of its grounds is (`inert_iff_forall`).  So
  `(D H, A)` is not minimal (`ExB.not_minimal`); `(D H, A modulo inert grounds)` is.
-/

set_option autoImplicit false

namespace B027.HistoryRecords

open Set AdmitWithdraw
open scoped Classical

/-! ## A. Item 9: the exact condition -/

section StepExact

variable {Hist Z Z' Y Y' : Type*}

theorem sat_iff_subset_typeOf (Ψ : Set (Set Hist)) {F : Finset (Set Hist)} (hF : ↑F ⊆ Ψ)
    (h : Hist) : (∀ ψ ∈ F, h ∈ ψ) ↔ ↑F ⊆ typeOf Ψ h := by
  constructor
  · intro hs ψ hψ; exact ⟨hF hψ, hs ψ hψ⟩
  · intro hT ψ hψ; exact (hT (Finset.mem_coe.mpr hψ)).2

theorem subset_of_subset_typeOf (Ψ : Set (Set Hist)) {F : Finset (Set Hist)} {h : Hist}
    (hF : ↑F ⊆ typeOf Ψ h) : ↑F ⊆ Ψ := fun _ hψ => (hF hψ).1

/-- `D'` is a function of `D`, uniformly over the families of the class `𝒞` (Nerode form).  At
`𝒞 = Set.univ` this is determinism over all families; at the finite families it is monotonicity of
successor readings in the `Ψ`-type within a reading (`stepDet_finite_iff_monotone`). -/
def StepDet (𝒞 : Set (Set Hist)) (fin : Hist → Z) (σ : Z → Z' → Prop) (v' : Z' → Y') (w : Z → Y)
    (Ψ : Set (Set Hist)) : Prop :=
  ∀ H ∈ 𝒞, ∀ H' ∈ 𝒞,
    D (w ∘ fin) Ψ H = D (w ∘ fin) Ψ H' → D' fin σ v' Ψ H = D' fin σ v' Ψ H'

/-- Determinism over a class of families is inherited by every smaller class. -/
theorem StepDet.mono {𝒞 𝒞' : Set (Set Hist)} {fin : Hist → Z} {σ : Z → Z' → Prop} {v' : Z' → Y'}
    {w : Z → Y} {Ψ : Set (Set Hist)} (h𝒞 : 𝒞 ⊆ 𝒞') (h : StepDet 𝒞' fin σ v' w Ψ) :
    StepDet 𝒞 fin σ v' w Ψ :=
  fun H hH H' hH' => h H (h𝒞 hH) H' (h𝒞 hH')

variable (fin : Hist → Z) (σ : Z → Z' → Prop) (v' : Z' → Y') (w : Z → Y) (Ψ : Set (Set Hist))

theorem stepDet_iff_exists_function :
    StepDet Set.univ fin σ v' w Ψ ↔
      ∃ Φ : (Y → Set (Finset (Set Hist))) → Y' → Set (Finset (Set Hist)),
        ∀ H, D' fin σ v' Ψ H = Φ (D (w ∘ fin) Ψ H) := by
  have e := exists_factor_iff (fun _ : Set Hist => True) (D' fin σ v' Ψ) (D (w ∘ fin) Ψ)
  simp only [forall_const] at e
  unfold StepDet
  simp only [Set.mem_univ, forall_const]
  exact e.symm

/-- **A, finite families.**  `D'` is a function of `D` over the finite families iff successor
readings are monotone in the `Ψ`-type, within a reading.  (Necessity uses only the families
`{h₁, h₂}` and `{h₂}`; sufficiency uses the finiteness of the family to find one history whose type
contains a given type.) -/
theorem stepDet_finite_iff_monotone :
    StepDet {H | H.Finite} fin σ v' w Ψ ↔
      ∀ h₁ h₂ y', w (fin h₁) = w (fin h₂) → typeOf Ψ h₁ ⊆ typeOf Ψ h₂ →
        (∃ z', σ (fin h₁) z' ∧ v' z' = y') → (∃ z', σ (fin h₂) z' ∧ v' z' = y') := by
  constructor
  · intro hdet h h' y' hw hsub hy
    have transfer : ∀ F : Finset (Set Hist), ↑F ⊆ Ψ → (∀ ψ ∈ F, h ∈ ψ) → ∀ ψ ∈ F, h' ∈ ψ := by
      intro F hF hs ψ hψ
      exact (hsub ⟨hF (Finset.mem_coe.mpr hψ), hs ψ hψ⟩).2
    have hD : D (w ∘ fin) Ψ {h, h'} = D (w ∘ fin) Ψ {h'} := by
      funext y
      ext F
      constructor
      · rintro ⟨hF, k, hk, hv, hs⟩
        rcases hk with rfl | hk
        · exact ⟨hF, h', rfl, hw.symm.trans hv, transfer F hF hs⟩
        · rw [Set.mem_singleton_iff] at hk; subst hk
          exact ⟨hF, k, rfl, hv, hs⟩
      · rintro ⟨hF, k, hk, hv, hs⟩
        exact ⟨hF, k, Or.inr hk, hv, hs⟩
    obtain ⟨z', hσ, hv'⟩ := hy
    have hmem : (∅ : Finset (Set Hist)) ∈ D' fin σ v' Ψ {h, h'} y' :=
      ⟨by simp, h, Or.inl rfl, z', hσ, hv', by simp⟩
    rw [hdet _ (Set.toFinite _) _ (Set.finite_singleton _) hD] at hmem
    obtain ⟨-, k, hk, z'', hσ', hv'', -⟩ := hmem
    rw [Set.mem_singleton_iff] at hk; subst hk
    exact ⟨z'', hσ', hv''⟩
  · intro hm
    have half : ∀ H H' : Set Hist, H'.Finite → D (w ∘ fin) Ψ H = D (w ∘ fin) Ψ H' →
        ∀ y', D' fin σ v' Ψ H y' ⊆ D' fin σ v' Ψ H' y' := by
      rintro H H' hfin hD y' F ⟨hF, h, hh, z', hσ, hv', hs⟩
      have key : ∃ k ∈ H', w (fin k) = w (fin h) ∧ typeOf Ψ h ⊆ typeOf Ψ k := by
        by_contra hno
        have hch : ∀ k : Hist, ∃ ψ : Set Hist, k ∈ H' → w (fin k) = w (fin h) →
            ψ ∈ typeOf Ψ h ∧ ψ ∉ typeOf Ψ k := by
          intro k
          by_cases hk : k ∈ H' ∧ w (fin k) = w (fin h)
          · obtain ⟨ψ, hψ, hψk⟩ := Set.not_subset.1 (fun hsub => hno ⟨k, hk.1, hk.2, hsub⟩)
            exact ⟨ψ, fun _ _ => ⟨hψ, hψk⟩⟩
          · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
        choose g hg using hch
        let G : Finset (Set Hist) :=
          (hfin.toFinset.filter (fun k => w (fin k) = w (fin h))).image g
        have hmemG : ∀ ψ ∈ G, ∃ k ∈ H', w (fin k) = w (fin h) ∧ g k = ψ := by
          intro ψ hψ
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hψ
          rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hk
          exact ⟨k, hk.1, hk.2, rfl⟩
        have hGD : G ∈ D (w ∘ fin) Ψ H (w (fin h)) := by
          refine ⟨?_, h, hh, rfl, ?_⟩
          · intro ψ hψ
            obtain ⟨k, hk, hkw, rfl⟩ := hmemG ψ (Finset.mem_coe.1 hψ)
            exact (hg k hk hkw).1.1
          · intro ψ hψ
            obtain ⟨k, hk, hkw, rfl⟩ := hmemG ψ hψ
            exact (hg k hk hkw).1.2
        rw [hD] at hGD
        obtain ⟨-, k, hk, hkv, hks⟩ := hGD
        have hgk : g k ∈ G := Finset.mem_image.2
          ⟨k, by rw [Finset.mem_filter, Set.Finite.mem_toFinset]; exact ⟨hk, hkv⟩, rfl⟩
        exact (hg k hk hkv).2 ⟨(hg k hk hkv).1.1, hks _ hgk⟩
      obtain ⟨k, hk, hkv, hsub⟩ := key
      obtain ⟨z'', hσ', hv''⟩ := hm h k y' hkv.symm hsub ⟨z', hσ, hv'⟩
      exact ⟨hF, k, hk, z'', hσ', hv'', fun ψ hψ =>
        (hsub ⟨hF (Finset.mem_coe.mpr hψ), hs ψ hψ⟩).2⟩
    intro H hH H' hH' hD
    funext y'
    exact Set.Subset.antisymm (half H H' hH' hD y') (half H' H hH hD.symm y')

/-- **A, exact, all families.**  `D'` is a function of `D` over all families iff the covering
condition holds:
whenever `h` has successor reading `y'` and a set `S` of histories of the same reading covers every
finite part of `h`'s type, every finite part of `h`'s type is covered by a member of `S` that also
has successor reading `y'`.  The covering condition is this characterization of `StepDet`, not a
second definition. -/
theorem det_iff_stepCover :
    StepDet Set.univ fin σ v' w Ψ ↔
      ∀ h y', (∃ z', σ (fin h) z' ∧ v' z' = y') → ∀ S : Set Hist,
        (∀ s ∈ S, w (fin s) = w (fin h)) →
        (∀ F : Finset (Set Hist), ↑F ⊆ typeOf Ψ h → ∃ s ∈ S, ↑F ⊆ typeOf Ψ s) →
        ∀ F : Finset (Set Hist), ↑F ⊆ typeOf Ψ h →
          ∃ s ∈ S, (∃ z', σ (fin s) z' ∧ v' z' = y') ∧ ↑F ⊆ typeOf Ψ s := by
  constructor
  · intro hdet h y' hsucc S hS hcov F hF
    have hD : D (w ∘ fin) Ψ S = D (w ∘ fin) Ψ (S ∪ {h}) := by
      funext y
      ext G
      constructor
      · rintro ⟨hG, s, hs, hv, hsat⟩
        exact ⟨hG, s, Set.mem_union_left _ hs, hv, hsat⟩
      · rintro ⟨hG, s, hs, hv, hsat⟩
        rcases hs with hs | hs
        · exact ⟨hG, s, hs, hv, hsat⟩
        · rw [Set.mem_singleton_iff] at hs
          subst hs
          obtain ⟨s', hs', hsub⟩ := hcov G ((sat_iff_subset_typeOf Ψ hG s).mp hsat)
          exact ⟨hG, s', hs', (hS s' hs').trans hv, (sat_iff_subset_typeOf Ψ hG s').mpr hsub⟩
    have hD' := hdet _ trivial _ trivial hD
    obtain ⟨z', h1, h2⟩ := hsucc
    have hm : F ∈ D' fin σ v' Ψ (S ∪ {h}) y' :=
      ⟨subset_of_subset_typeOf Ψ hF, h, Set.mem_union_right _ (Set.mem_singleton h), z', h1, h2,
        (sat_iff_subset_typeOf Ψ (subset_of_subset_typeOf Ψ hF) h).mpr hF⟩
    rw [← hD'] at hm
    obtain ⟨hFΨ, s, hs, z'', h1', h2', hsat⟩ := hm
    exact ⟨s, hs, ⟨z'', h1', h2'⟩, (sat_iff_subset_typeOf Ψ hFΨ s).mp hsat⟩
  · intro hC
    have aux : ∀ H H' : Set Hist, D (w ∘ fin) Ψ H = D (w ∘ fin) Ψ H' →
        ∀ y' F, F ∈ D' fin σ v' Ψ H y' → F ∈ D' fin σ v' Ψ H' y' := by
      rintro H H' hD y' F ⟨hFΨ, h, hh, z', h1, h2, hsat⟩
      have hcov : ∀ G : Finset (Set Hist), ↑G ⊆ typeOf Ψ h →
          ∃ s ∈ {s | s ∈ H' ∧ w (fin s) = w (fin h)}, ↑G ⊆ typeOf Ψ s := by
        intro G hG
        have hGΨ := subset_of_subset_typeOf Ψ hG
        have hm : G ∈ D (w ∘ fin) Ψ H (w (fin h)) :=
          ⟨hGΨ, h, hh, rfl, (sat_iff_subset_typeOf Ψ hGΨ h).mpr hG⟩
        rw [hD] at hm
        obtain ⟨-, s, hs, hv, hsat'⟩ := hm
        exact ⟨s, ⟨hs, hv⟩, (sat_iff_subset_typeOf Ψ hGΨ s).mp hsat'⟩
      obtain ⟨s, ⟨hs, -⟩, ⟨z'', h1', h2'⟩, hsub⟩ :=
        hC h y' ⟨z', h1, h2⟩ {s | s ∈ H' ∧ w (fin s) = w (fin h)} (fun s hs => hs.2) hcov F
          ((sat_iff_subset_typeOf Ψ hFΨ h).mp hsat)
      exact ⟨hFΨ, s, hs, z'', h1', h2', (sat_iff_subset_typeOf Ψ hFΨ s).mpr hsub⟩
    intro H _ H' _ hD
    funext y'
    ext F
    exact ⟨aux H H' hD y' F, aux H' H hD.symm y' F⟩

/-- `StepDet` (through its covering condition) gives a `T` indexed by `(Ψ-type, reading)`. -/
theorem exists_typeT_of_stepDet (hC : StepDet Set.univ fin σ v' w Ψ) :
    ∃ T : Set (Set Hist) → Y → Y' → Prop, ∀ h y',
      (∃ z', σ (fin h) z' ∧ v' z' = y') ↔ T (typeOf Ψ h) (w (fin h)) y' := by
  rw [det_iff_stepCover] at hC
  refine ⟨fun t y y' => ∃ h, typeOf Ψ h = t ∧ w (fin h) = y ∧ ∃ z', σ (fin h) z' ∧ v' z' = y',
    fun h y' => ⟨fun hs => ⟨h, rfl, rfl, hs⟩, ?_⟩⟩
  rintro ⟨h₂, ht, hw, hs⟩
  obtain ⟨s, hs', hsucc, -⟩ := hC h₂ y' hs {h} (fun s hs => by rw [Set.mem_singleton_iff.mp hs, hw])
    (fun F hF => ⟨h, Set.mem_singleton h, ht ▸ hF⟩) ∅ (by simp)
  rw [Set.mem_singleton_iff.mp hs'] at hsucc
  exact hsucc

/-- **A, finite types.**  When every `Ψ`-type is finite, `D'` is a function of `D` over all
families iff it is one over the finite families, that is, iff successor readings are monotone in
the type within each reading (`stepDet_finite_iff_monotone`).  The forward half is `StepDet.mono`
and needs no finiteness. -/
theorem stepDet_univ_iff_finite (hfin : ∀ h, (typeOf Ψ h).Finite) :
    StepDet Set.univ fin σ v' w Ψ ↔ StepDet {H | H.Finite} fin σ v' w Ψ := by
  refine ⟨StepDet.mono (Set.subset_univ _), fun hM => (det_iff_stepCover fin σ v' w Ψ).2 ?_⟩
  have hM' := (stepDet_finite_iff_monotone fin σ v' w Ψ).1 hM
  intro h y' hsucc S hS hcov F hF
  obtain ⟨s, hs, hsub⟩ := hcov (hfin h).toFinset (by rw [Set.Finite.coe_toFinset])
  rw [Set.Finite.coe_toFinset] at hsub
  exact ⟨s, hs, hM' h s y' (hS s hs).symm hsub hsucc, hF.trans hsub⟩

end StepExact

/- **A, refutation of the type-indexed conjecture.**  A `T` indexed by `(type, reading)` exists,
but `D'` is not a function of `D`: the type `∅` of `false` is hidden below the type of `true`. -/
namespace ExA

def w : Bool → Unit := fun _ => ()
def σ : Bool → Bool → Prop := fun z z' => z' = z

theorem mem_type (h : Bool) : ({true} : Set Bool) ∈ typeOf Ψ h ↔ h = true :=
  ⟨fun hm => hm.2, fun hh => ⟨Set.mem_singleton _, by rw [hh]; exact Set.mem_singleton _⟩⟩

theorem typeT_not_enough :
    (∃ T : Set (Set Bool) → Unit → Bool → Prop, ∀ h y',
        (∃ z', σ (id h) z' ∧ id z' = y') ↔ T (typeOf Ψ h) (w (id h)) y') ∧
      ¬ StepDet Set.univ id σ id w Ψ := by
  constructor
  · refine ⟨fun t _ y' => (y' = true ↔ ({true} : Set Bool) ∈ t), fun h y' => ?_⟩
    simp only [mem_type, σ, id, exists_eq_left]
    cases h <;> cases y' <;> simp
  · intro hdet
    have hM := (stepDet_finite_iff_monotone id σ id w Ψ).1 (hdet.mono (Set.subset_univ _))
    have hsub : typeOf Ψ false ⊆ typeOf Ψ true := by
      rintro ψ ⟨hψ, hf⟩
      have : ψ = {true} := hψ
      rw [this] at hf
      simp at hf
    obtain ⟨z', hz, hv⟩ := hM false true false rfl hsub ⟨false, rfl, rfl⟩
    simp only [σ, id] at hz hv
    rw [hz] at hv
    simp at hv

end ExA

/- **A, infinite types.**  Monotonicity (determinism over the finite families) is not enough when
types are infinite: an increasing chain of types exhausts the type of `none` without reaching
it. -/
namespace ExChain

def ψk (k : ℕ) : Set (Option ℕ) := {h | h = none ∨ ∃ n, h = some n ∧ k < n}
def Ψ : Set (Set (Option ℕ)) := Set.range ψk
def w : Option ℕ → Unit := fun _ => ()
def σ : Option ℕ → Unit → Prop := fun z _ => z = none

theorem bound (F : Finset (Set (Option ℕ))) (hF : ↑F ⊆ Ψ) :
    ∃ N, ∀ m, N ≤ m → ∀ ψ ∈ F, some m ∈ ψ := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ ψ hψ => absurd hψ (Finset.notMem_empty ψ)⟩
  | @insert ψ F _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hF
    obtain ⟨⟨k, rfl⟩, hF⟩ := hF
    obtain ⟨N, hN⟩ := ih hF
    refine ⟨max N (k + 1), fun m hm φ hφ => ?_⟩
    rcases Finset.mem_insert.mp hφ with rfl | hφ
    · exact Or.inr ⟨m, rfl, by omega⟩
    · exact hN m (le_trans (le_max_left _ _) hm) φ hφ

theorem monotone : StepDet {H | H.Finite} id σ id w Ψ := by
  rw [stepDet_finite_iff_monotone]
  intro h₁ h₂ y' _ hsub hs
  obtain ⟨_, hz, -⟩ := hs
  simp only [σ, id] at hz
  subst hz
  refine ⟨(), ?_, rfl⟩
  simp only [σ, id]
  cases h₂ with
  | none => rfl
  | some n =>
    exfalso
    have hmem : ψk n ∈ typeOf Ψ (none : Option ℕ) := ⟨⟨n, rfl⟩, Or.inl rfl⟩
    obtain ⟨-, h⟩ := hsub hmem
    rcases h with h | ⟨m, hm, hlt⟩
    · simp at h
    · simp only [Option.some.injEq] at hm
      omega

theorem monotone_not_enough :
    StepDet {H | H.Finite} id σ id w Ψ ∧ ¬ StepDet Set.univ id σ id w Ψ := by
  refine ⟨monotone, fun hdet => ?_⟩
  have hD : D (w ∘ id) Ψ (Set.range some) = D (w ∘ id) Ψ (insert none (Set.range some)) := by
    funext y
    ext F
    constructor
    · rintro ⟨hF, h, hh, hv, hs⟩
      exact ⟨hF, h, Set.mem_insert_of_mem _ hh, hv, hs⟩
    · rintro ⟨hF, -, -, -, -⟩
      obtain ⟨N, hN⟩ := bound F hF
      exact ⟨hF, some N, ⟨N, rfl⟩, rfl, hN N le_rfl⟩
  have hD' := hdet _ trivial _ trivial hD
  have hm : (∅ : Finset (Set (Option ℕ))) ∈ D' id σ id Ψ (insert none (Set.range some)) () :=
    ⟨by simp, none, Set.mem_insert _ _, (), rfl, rfl, by simp⟩
  rw [← hD'] at hm
  obtain ⟨_, h, hh, z', hz, _, _⟩ := hm
  obtain ⟨n, rfl⟩ := hh
  simp [σ] at hz

end ExChain

/-! ## B. Minimality of `(D H_base, A)` for admit/withdraw -/

section AdmitWithdraw

variable {Hist Y : Type*} (v : Hist → Y) (Ψ : Set (Set Hist))

/-- Canonical equivalence of states `(H, A)`: equal answers after every op sequence. -/
def OpEquiv (H : Set Hist) (A : Finset (Set Hist)) (H' : Set Hist) (A' : Finset (Set Hist)) :
    Prop :=
  ∀ ops : List (Op (Set Hist)), (∀ o ∈ ops, o.ground ∈ Ψ) →
    surv v H (run ops A) = surv v H' (run ops A')

/-- A finite set of grounds is inert for a record: adding it never changes membership. -/
def Inert (R : Y → Set (Finset (Set Hist))) (E : Finset (Set Hist)) : Prop :=
  ∀ y, ∀ J : Finset (Set Hist), ↑J ⊆ Ψ → (E ∪ J ∈ R y ↔ J ∈ R y)

theorem run_cons' (o : Op (Set Hist)) (ops : List (Op (Set Hist))) (F : Finset (Set Hist)) :
    run (o :: ops) F = run ops (o.apply F) := rfl

theorem run_append' (l₁ l₂ : List (Op (Set Hist))) (F : Finset (Set Hist)) :
    run (l₁ ++ l₂) F = run l₂ (run l₁ F) := List.foldl_append

theorem run_withdraws (L : List (Set Hist)) (F : Finset (Set Hist)) :
    run (L.map Op.withdraw) F = F \ L.toFinset := by
  induction L generalizing F with
  | nil => ext; simp [run]
  | cons ψ L ih =>
    rw [List.map_cons, run_cons', ih]
    show (F.erase ψ) \ L.toFinset = F \ (ψ :: L).toFinset
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset, List.mem_cons]
    tauto

theorem run_admits (L : List (Set Hist)) (F : Finset (Set Hist)) :
    run (L.map Op.admit) F = F ∪ L.toFinset := by
  induction L generalizing F with
  | nil => ext; simp [run]
  | cons ψ L ih =>
    rw [List.map_cons, run_cons', ih]
    show insert ψ F ∪ L.toFinset = F ∪ (ψ :: L).toFinset
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
    tauto

/-- Every pair `(A \ W) ∪ I`, `(A' \ W) ∪ I` is reached by one op sequence. -/
theorem opEquiv_reach {H H' : Set Hist} {A A' : Finset (Set Hist)}
    (he : OpEquiv v Ψ H A H' A') (W I : Finset (Set Hist)) (hW : ↑W ⊆ Ψ) (hI : ↑I ⊆ Ψ) :
    surv v H ((A \ W) ∪ I) = surv v H' ((A' \ W) ∪ I) := by
  have key := he (W.toList.map Op.withdraw ++ I.toList.map Op.admit) (by
    intro o ho
    rcases List.mem_append.mp ho with h | h
    · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp h
      exact hW (Finset.mem_coe.mpr (Finset.mem_toList.mp hψ))
    · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp h
      exact hI (Finset.mem_coe.mpr (Finset.mem_toList.mp hψ)))
  rw [run_append', run_withdraws, run_admits, run_append', run_withdraws, run_admits,
    Finset.toList_toFinset, Finset.toList_toFinset] at key
  exact key

theorem union_subset_Ψ {E J : Finset (Set Hist)} (hE : ↑E ⊆ Ψ) (hJ : ↑J ⊆ Ψ) :
    ↑(E ∪ J) ⊆ Ψ := by
  rw [Finset.coe_union]; exact Set.union_subset hE hJ

theorem surv_eq_of_D_eq {H H' : Set Hist} (hD : D v Ψ H = D v Ψ H') {X : Finset (Set Hist)}
    (hX : ↑X ⊆ Ψ) : surv v H X = surv v H' X :=
  (D_eq_iff_surv v Ψ H H').mp hD X hX

theorem inert_of_surv {H : Set Hist} {E : Finset (Set Hist)} (hE : ↑E ⊆ Ψ)
    (h : ∀ J : Finset (Set Hist), ↑J ⊆ Ψ → surv v H (E ∪ J) = surv v H J) :
    Inert Ψ (D v Ψ H) E := by
  intro y J hJ
  rw [← mem_surv_iff v Ψ H y (union_subset_Ψ Ψ hE hJ), ← mem_surv_iff v Ψ H y hJ, h J hJ]

/-- **B, exact characterization.**  `(H, A) ~ (H', A')` iff `D H = D H'` and the symmetric
difference of the admitted sets is inert for `D H`. -/
theorem opEquiv_iff (H H' : Set Hist) (A A' : Finset (Set Hist)) (hA : ↑A ⊆ Ψ)
    (hA' : ↑A' ⊆ Ψ) :
    OpEquiv v Ψ H A H' A' ↔
      D v Ψ H = D v Ψ H' ∧ Inert Ψ (D v Ψ H) ((A \ A') ∪ (A' \ A)) := by
  have hsd1 : ↑(A \ A') ⊆ Ψ := fun ψ hψ => hA (Finset.mem_coe.mpr
    (Finset.mem_sdiff.mp (Finset.mem_coe.mp hψ)).1)
  have hsd2 : ↑(A' \ A) ⊆ Ψ := fun ψ hψ => hA' (Finset.mem_coe.mpr
    (Finset.mem_sdiff.mp (Finset.mem_coe.mp hψ)).1)
  constructor
  · intro he
    have hAA : ↑(A ∪ A') ⊆ Ψ := union_subset_Ψ Ψ hA hA'
    have hD : D v Ψ H = D v Ψ H' := by
      rw [D_eq_iff_surv]
      intro J hJ
      have := opEquiv_reach v Ψ he (A ∪ A') J hAA hJ
      have e1 : (A \ (A ∪ A')) ∪ J = J := by
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      have e2 : (A' \ (A ∪ A')) ∪ J = J := by
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      rwa [e1, e2] at this
    refine ⟨hD, inert_of_surv v Ψ (union_subset_Ψ Ψ hsd1 hsd2) fun J hJ => ?_⟩
    -- withdrawing `A'` leaves `A \ A'` on the left and nothing on the right
    have f1 : ∀ K : Finset (Set Hist), ↑K ⊆ Ψ → surv v H ((A \ A') ∪ K) = surv v H K := by
      intro K hK
      have := opEquiv_reach v Ψ he A' K hA' hK
      have e : (A' \ A') ∪ K = K := by ext x; simp
      rw [e, ← surv_eq_of_D_eq v Ψ hD hK] at this
      exact this
    have f2 : ∀ K : Finset (Set Hist), ↑K ⊆ Ψ → surv v H ((A' \ A) ∪ K) = surv v H K := by
      intro K hK
      have := opEquiv_reach v Ψ he A K hA hK
      have e : (A \ A) ∪ K = K := by ext x; simp
      rw [e, ← surv_eq_of_D_eq v Ψ hD (union_subset_Ψ Ψ hsd2 hK)] at this
      exact this.symm
    rw [Finset.union_assoc, f1 _ (union_subset_Ψ Ψ hsd2 hJ), f2 J hJ]
  · rintro ⟨hD, hI⟩ ops hops
    set E := (A \ A') ∪ (A' \ A)
    -- invariant: the two admitted sets differ only inside `E`
    have inv : ∀ (ops : List (Op (Set Hist))) (X X' : Finset (Set Hist)),
        X ⊆ X' ∪ E → X' ⊆ X ∪ E → run ops X ⊆ run ops X' ∪ E ∧ run ops X' ⊆ run ops X ∪ E := by
      intro ops
      induction ops with
      | nil => intro X X' h1 h2; exact ⟨h1, h2⟩
      | cons o ops ih =>
        intro X X' h1 h2
        rw [run_cons', run_cons']
        apply ih
        · cases o with
          | admit ψ =>
            intro x hx
            have := @h1 x
            simp only [Op.apply, Finset.mem_insert, Finset.mem_union] at hx this ⊢
            tauto
          | withdraw ψ =>
            intro x hx
            have := @h1 x
            simp only [Op.apply, Finset.mem_erase, Finset.mem_union] at hx this ⊢
            tauto
        · cases o with
          | admit ψ =>
            intro x hx
            have := @h2 x
            simp only [Op.apply, Finset.mem_insert, Finset.mem_union] at hx this ⊢
            tauto
          | withdraw ψ =>
            intro x hx
            have := @h2 x
            simp only [Op.apply, Finset.mem_erase, Finset.mem_union] at hx this ⊢
            tauto
    have h0 : A ⊆ A' ∪ E ∧ A' ⊆ A ∪ E := by
      constructor <;>
      · intro x hx
        simp only [E, Finset.mem_union, Finset.mem_sdiff]
        tauto
    obtain ⟨i1, i2⟩ := inv ops A A' h0.1 h0.2
    have hX := run_subset Ψ ops A hA hops
    have hX' := run_subset Ψ ops A' hA' hops
    have heq : E ∪ run ops A = E ∪ run ops A' := by
      ext x
      have a := @i1 x
      have b := @i2 x
      simp only [Finset.mem_union] at a b ⊢
      tauto
    ext y
    rw [mem_surv_iff v Ψ H y hX, mem_surv_iff v Ψ H' y hX', ← hD, ← hI y _ hX, heq,
      hI y _ hX']

/-- Inertness of a finite set is inertness of each of its grounds. -/
theorem inert_iff_forall (H : Set Hist) (E : Finset (Set Hist)) (hE : ↑E ⊆ Ψ) :
    Inert Ψ (D v Ψ H) E ↔ ∀ ψ ∈ E, Inert Ψ (D v Ψ H) {ψ} := by
  constructor
  · intro hI ψ hψ y J hJ
    constructor
    · intro hm
      exact D_downward v Ψ H y Finset.subset_union_right hm
    · intro hm
      have := (hI y J hJ).mpr hm
      exact D_downward v Ψ H y (Finset.union_subset_union (Finset.singleton_subset_iff.mpr hψ)
        (Finset.Subset.refl J)) this
  · intro hall y J hJ
    refine ⟨fun hm => D_downward v Ψ H y Finset.subset_union_right hm, fun hm => ?_⟩
    clear hE
    induction E using Finset.induction_on with
    | empty => simpa using hm
    | @insert ψ E' _ ih =>
      have hE' : ∀ φ ∈ E', Inert Ψ (D v Ψ H) {φ} :=
        fun φ hφ => hall φ (Finset.mem_insert_of_mem hφ)
      have hψ : Inert Ψ (D v Ψ H) {ψ} := hall ψ (Finset.mem_insert_self ψ E')
      have h1 := ih hE'
      have hE'J : ↑(E' ∪ J) ⊆ Ψ := by
        rw [Finset.coe_union]
        refine Set.union_subset (fun φ hφ => ?_) hJ
        have := hE' φ (Finset.mem_coe.mp hφ)
        have h2 := (this y J hJ).mpr hm
        obtain ⟨hs, -⟩ := h2
        exact hs (by simp)
      have h2 := (hψ y (E' ∪ J) hE'J).mpr h1
      rwa [← Finset.union_assoc, ← Finset.insert_eq] at h2

/-- `(D H, A)` is sufficient for the canonical equivalence. -/
theorem opEquiv_of_D_eq (H H' : Set Hist) (A : Finset (Set Hist)) (hA : ↑A ⊆ Ψ)
    (hD : D v Ψ H = D v Ψ H') : OpEquiv v Ψ H A H' A := by
  intro ops hops
  exact surv_run_determined v Ψ H H' hD ops A hA hops

/-- A single ground is inert iff admitting it never changes membership in the record. -/
theorem inert_singleton_iff (H : Set Hist) {ψ : Set Hist} :
    Inert Ψ (D v Ψ H) {ψ} ↔ ∀ y (G : Finset (Set Hist)), insert ψ G ∈ D v Ψ H y ↔ G ∈ D v Ψ H y := by
  constructor
  · intro hI y G
    by_cases hG : ↑G ⊆ Ψ
    · rw [Finset.insert_eq]; exact hI y G hG
    · constructor
      · intro hm
        exact absurd ((Finset.coe_subset.mpr (Finset.subset_insert ψ G)).trans hm.1) hG
      · intro hm; exact absurd hm.1 hG
  · intro h y G _
    rw [← Finset.insert_eq]; exact h y G

/-- **B, exact characterization, groundwise.**  `(H, A) ~ (H', A')` iff `D H = D H'` and every
ground in which `A` and `A'` differ is inert in `D H`. -/
theorem opEquiv_iff_grounds (H H' : Set Hist) (A A' : Finset (Set Hist)) (hA : ↑A ⊆ Ψ)
    (hA' : ↑A' ⊆ Ψ) :
    OpEquiv v Ψ H A H' A' ↔
      D v Ψ H = D v Ψ H' ∧ ∀ ψ ∈ (A \ A') ∪ (A' \ A), ∀ y (G : Finset (Set Hist)),
        insert ψ G ∈ D v Ψ H y ↔ G ∈ D v Ψ H y := by
  have hE : ↑((A \ A') ∪ (A' \ A)) ⊆ Ψ := by
    intro ψ hψ
    simp only [Finset.coe_union, Finset.coe_sdiff, Set.mem_union, Set.mem_diff,
      Finset.mem_coe] at hψ
    rcases hψ with ⟨h, -⟩ | ⟨h, -⟩
    · exact hA (Finset.mem_coe.mpr h)
    · exact hA' (Finset.mem_coe.mpr h)
  rw [opEquiv_iff v Ψ H H' A A' hA hA', inert_iff_forall v Ψ H _ hE]
  simp only [inert_singleton_iff]

/-- **B, coarseness.**  Any record `r` of states from which the answer after every admit/withdraw
run is a function determines `D` of the base, and can separate admitted sets only by non-inert
grounds. -/
theorem record_determines_D {ρ : Type*} (r : Set Hist → Finset (Set Hist) → ρ)
    (hr : ∀ ops : List (Op (Set Hist)), (∀ o ∈ ops, o.ground ∈ Ψ) →
      ∃ g : ρ → Set Y, ∀ H A, ↑A ⊆ Ψ → surv v H (run ops A) = g (r H A))
    (H H' : Set Hist) (A A' : Finset (Set Hist)) (hA : ↑A ⊆ Ψ) (hA' : ↑A' ⊆ Ψ)
    (he : r H A = r H' A') :
    D v Ψ H = D v Ψ H' ∧ ∀ ψ ∈ (A \ A') ∪ (A' \ A), ∀ y (G : Finset (Set Hist)),
        insert ψ G ∈ D v Ψ H y ↔ G ∈ D v Ψ H y := by
  have hq : OpEquiv v Ψ H A H' A' := by
    intro ops hops
    obtain ⟨g, hg⟩ := hr ops hops
    rw [hg H A hA, hg H' A' hA', he]
  exact (opEquiv_iff_grounds v Ψ H H' A A' hA hA').mp hq

end AdmitWithdraw

/- **B, not minimal.**  On base `univ : Set Bool` with `Ψ = {{true}}`, admitting `{true}` never
changes an answer, though `false ∉ {true}`: `(univ, ∅) ~ (univ, {{true}})`.  On the empty base
every two admitted sets are equivalent. -/

namespace ExB


theorem surv_univ {X : Finset (Set Bool)} (hX : ↑X ⊆ Ψ) : surv v univ X = univ := by
  ext ⟨⟩
  refine ⟨fun _ => trivial, fun _ => ⟨true, ⟨trivial, fun ψ hψ => ?_⟩, rfl⟩⟩
  have : ψ = {true} := hX (Finset.mem_coe.mpr hψ)
  rw [this]; exact Set.mem_singleton true

theorem not_minimal :
    OpEquiv v Ψ univ ∅ univ {{true}} ∧ (∅ : Finset (Set Bool)) ≠ {{true}} ∧ ¬ (univ ⊆ ({true} : Set Bool)) := by
  refine ⟨fun ops hops => ?_, (Finset.singleton_ne_empty _).symm, fun h => ?_⟩
  · have h1 := run_subset Ψ ops ∅ (by simp) hops
    have h2 := run_subset Ψ ops {{true}} (by simp [Ψ]) hops
    rw [surv_univ h1, surv_univ h2]
  · have := h (Set.mem_univ false)
    simp at this

theorem empty_base (A A' : Finset (Set Bool)) : OpEquiv v Ψ ∅ A ∅ A' := by
  intro ops _
  simp [surv]

end ExB

end B027.HistoryRecords

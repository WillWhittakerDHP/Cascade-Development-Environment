import CascadeMemory.Histories.Records.Retention

open Cascade.Histories.Records.Examples.TypeNotMinimal (v Ψ)


/-!
# When a step, or later withdrawals, can be answered from the joint record

* A step.  `StepDet 𝒞` says that over the families in `𝒞` the joint record after the step, `D'`, is a function of the
  one before, `D`.  Over all families this holds iff, whenever `h` can have the next reading `y'`, some finite part of
  the type of `h` certifies it: every history of the same reading whose type contains this part can have the next
  reading `y'` (`stepDet_iff_finiteCertificate`).  It implies that the next readings depend only on the `Ψ`-type
  and the reading (`exists_typeT_of_stepDet`).  Over the finite families it is monotonicity of the next readings in the
  type (`stepDet_finite_iff_monotone`).  When every type is finite the two classes agree (`stepDet_univ_iff_finite`).
  Dependence on type and reading alone is not enough (`Examples.TypeIndexedRefutation.typeT_not_enough`), and for
  infinite types the finite families are not enough (`JointStep.Examples.InfiniteTypes.mono_not_sufficient`).
* Admission and withdrawal.  Two states `(H, A)` and `(H', A')`, of a base family and the set admitted, give equal
  answers after every sequence of operations iff `D H = D H'` and the grounds in which `A` and `A'` differ are inert for
  `D H` (`opEquiv_iff`, `opEquiv_iff_grounds`); in particular `D H` and `A` suffice.  They can be more than is needed
  (`Examples.EquivalentAdmissions.not_minimal`).  Any record of states that gives all these answers determines `D H`,
  and `A` up to inert grounds (`record_determines_D`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Records

open Set Withdrawal.Ledgers.Operations
open scoped Classical

/-! ## The joint record under a step -/

section StepExact

variable {Hist Z Z' Y Y' : Type*}

theorem sat_iff_subset_typeOf (Ψ : Set (Set Hist)) {F : Finset (Set Hist)} (hF : ↑F ⊆ Ψ)
    (h : Hist) : (∀ ψ ∈ F, h ∈ ψ) ↔ ↑F ⊆ typeOf Ψ h := by
  constructor
  · intro hs ψ hψ; exact ⟨hF hψ, hs ψ hψ⟩
  · intro hT ψ hψ; exact (hT (Finset.mem_coe.mpr hψ)).2

theorem subset_of_subset_typeOf (Ψ : Set (Set Hist)) {F : Finset (Set Hist)} {h : Hist}
    (hF : ↑F ⊆ typeOf Ψ h) : ↑F ⊆ Ψ := fun _ hψ => (hF hψ).1

/-- `D'` is a function of `D` over the families of the class `𝒞`. -/
def StepDet (𝒞 : Set (Set Hist)) (fin : Hist → Z) (σ : Z → Z' → Prop) (v' : Z' → Y') (w : Z → Y)
    (Ψ : Set (Set Hist)) : Prop :=
  ∀ H ∈ 𝒞, ∀ H' ∈ 𝒞,
    D (w ∘ fin) Ψ H = D (w ∘ fin) Ψ H' → D' fin σ v' Ψ H = D' fin σ v' Ψ H'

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

theorem stepDet_iff_finiteCertificate :
    StepDet Set.univ fin σ v' w Ψ ↔
      ∀ h y', (∃ z', σ (fin h) z' ∧ v' z' = y') → ∃ G : Finset (Set Hist), ↑G ⊆ typeOf Ψ h ∧
        ∀ s, w (fin s) = w (fin h) → ↑G ⊆ typeOf Ψ s → ∃ z', σ (fin s) z' ∧ v' z' = y' := by
  constructor
  · intro hdet h y' ⟨z', h1, h2⟩
    by_contra! hn
    let S := {s | w (fin s) = w (fin h) ∧ ¬ ∃ z', σ (fin s) z' ∧ v' z' = y'}
    have hD : D (w ∘ fin) Ψ (insert h S) = D (w ∘ fin) Ψ S := by
      ext y F
      refine ⟨?_, fun ⟨hF, s, hs, e⟩ => ⟨hF, s, .inr hs, e⟩⟩
      rintro ⟨hF, s, rfl | hs, rfl, hsat⟩
      · obtain ⟨s', e, hs', hno⟩ := hn F ((sat_iff_subset_typeOf Ψ hF _).1 hsat)
        exact ⟨hF, s', ⟨e, by simpa using hno⟩, e, (sat_iff_subset_typeOf Ψ hF _).2 hs'⟩
      · exact ⟨hF, s, hs, rfl, hsat⟩
    have hm : (∅ : Finset (Set Hist)) ∈ D' fin σ v' Ψ (insert h S) y' := ⟨by simp, h, .inl rfl, z', h1, h2, by simp⟩
    rw [hdet _ trivial _ trivial hD] at hm
    obtain ⟨-, s, hs, z, h1, h2, -⟩ := hm
    exact hs.2 ⟨z, h1, h2⟩
  · intro hc
    have aux (H H' : Set Hist) (hD : D (w ∘ fin) Ψ H = D (w ∘ fin) Ψ H') y' :
        D' fin σ v' Ψ H y' ⊆ D' fin σ v' Ψ H' y' := by
      rintro F ⟨hF, h, hh, z', h1, h2, hsat⟩
      obtain ⟨G, hG, force⟩ := hc h y' ⟨z', h1, h2⟩
      have hG' := subset_of_subset_typeOf Ψ hG
      have hm : F ∪ G ∈ D (w ∘ fin) Ψ H (w (fin h)) := ⟨by simp [hF, hG'], h, hh, rfl, fun ψ hψ =>
        (Finset.mem_union.1 hψ).elim (hsat ψ) fun hψ => (hG hψ).2⟩
      rw [hD] at hm
      obtain ⟨-, s, hs, e, hs'⟩ := hm
      obtain ⟨z, k1, k2⟩ := force s e
        ((sat_iff_subset_typeOf Ψ hG' s).1 fun ψ hψ => hs' ψ (Finset.mem_union_right _ hψ))
      exact ⟨hF, s, hs, z, k1, k2, fun ψ hψ => hs' ψ (Finset.mem_union_left _ hψ)⟩
    exact fun H _ H' _ hD => funext fun y' => (aux H H' hD y').antisymm (aux H' H hD.symm y')

theorem exists_typeT_of_stepDet (hC : StepDet Set.univ fin σ v' w Ψ) :
    ∃ T : Set (Set Hist) → Y → Y' → Prop, ∀ h y',
      (∃ z', σ (fin h) z' ∧ v' z' = y') ↔ T (typeOf Ψ h) (w (fin h)) y' := by
  refine ⟨fun t y y' => ∃ h, typeOf Ψ h = t ∧ w (fin h) = y ∧ ∃ z', σ (fin h) z' ∧ v' z' = y',
    fun h y' => ⟨fun hs => ⟨h, rfl, rfl, hs⟩, fun ⟨h₂, ht, hw, hs⟩ => ?_⟩⟩
  obtain ⟨G, hG, force⟩ := (stepDet_iff_finiteCertificate fin σ v' w Ψ).1 hC h₂ y' hs
  exact force h hw.symm (ht ▸ hG)

theorem stepDet_univ_iff_finite (hfin : ∀ h, (typeOf Ψ h).Finite) :
    StepDet Set.univ fin σ v' w Ψ ↔ StepDet {H | H.Finite} fin σ v' w Ψ := by
  refine ⟨StepDet.mono (Set.subset_univ _), fun hM => (stepDet_iff_finiteCertificate fin σ v' w Ψ).2 fun h y' hs =>
    ⟨(hfin h).toFinset, by simp, fun s e hsub => ?_⟩⟩
  exact (stepDet_finite_iff_monotone fin σ v' w Ψ).1 hM h s y' e.symm (by simpa using hsub) hs

end StepExact

/- A `T` indexed by `(type, reading)` exists,
but `D'` is not a function of `D`: the type `∅` of `false` is hidden below the type of `true`. -/
namespace Examples.TypeIndexedRefutation

def w : Bool → Unit := fun _ => ()
def σ : Bool → Bool → Prop := fun z z' => z' = z

theorem mem_type (h : Bool) : ({true} : Set Bool) ∈ typeOf Ψ h ↔ h = «true» :=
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
    have hsub : typeOf Ψ false ⊆ typeOf Ψ «true» := by
      rintro ψ ⟨hψ, hf⟩
      have : ψ = {true} := hψ
      rw [this] at hf
      simp at hf
    obtain ⟨z', hz, hv⟩ := hM false true false rfl hsub ⟨false, rfl, rfl⟩
    simp only [σ, id] at hz hv
    rw [hz] at hv
    simp at hv

end Examples.TypeIndexedRefutation

/-! ## Admission and withdrawal -/

section AdmitWithdraw

variable {Hist Y : Type*} (v : Hist → Y) (Ψ : Set (Set Hist))

/-- The states `(H, A)` and `(H', A')` give equal answers after every sequence of admissions and withdrawals of grounds
in `Ψ`. -/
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

/- On base `univ : Set Bool` with `Ψ = {{true}}`, admitting `{true}` never
changes an answer, though `false ∉ {true}`: `(univ, ∅) ~ (univ, {{true}})`.  On the empty base
every two admitted sets are equivalent. -/

namespace Examples.EquivalentAdmissions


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

end Examples.EquivalentAdmissions

end Cascade.Histories.Records

import Mathlib
import CascadeMemory.Withdrawal.Ledgers.Operations
import CascadeMemory.Inquiry.ChangeVersusRevision.Change
import CascadeMemory.Inquiry.RestrictionFutures.RestrictionFutures

/-!
# What must be kept of a set of possible histories when grounds about the past may still be accepted

* Two times with a reading `v` of the later one.  The retained reading is enough to update on a ground about the past
  exactly when the ground is constant on the admissible predecessors of each reading (`reading_exact_iff`); the update
  is then intersection with a fixed set of readings (`R_adm_eq_inter`).  The criterion holds on every class of
  admissible attributions that contains the admissible singletons (`reading_congr_iff_of_singletons`).  The relation
  `K` between past and reading is what the readings after all possible admissions determine (`R_adm_all_iff_K`).  At
  `Y = Z`, `v = id` these are statements about `lawful`, `before`, `present` and `pred` of
  `Inquiry/ChangeVersusRevision/Change.lean`.
* Histories of any type, with a set `Ψ` of grounds that may be accepted.  The joint record `D` keeps, for each
  reading, the finite sets of grounds that some history with that reading satisfies together.  It answers every question
  about later admissions of finitely many of them (`mem_surv_iff`), and any record that answers these determines it
  (`D_factors_through`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Records

open Set

/-! ## A generic factorization lemma -/

theorem exists_factor_iff {α β γ : Type*} [Nonempty γ] (p : α → Prop) (f : α → γ) (g : α → β) :
    (∃ Φ : β → γ, ∀ a, p a → f a = Φ (g a)) ↔
      ∀ a a', p a → p a' → g a = g a' → f a = f a' := by
  classical
  constructor
  · rintro ⟨Φ, hΦ⟩ a a' ha ha' hg
    rw [hΦ a ha, hΦ a' ha', hg]
  · intro h
    refine ⟨fun b => if hb : ∃ a, p a ∧ g a = b then f hb.choose else Classical.arbitrary γ, ?_⟩
    intro a ha
    have hb : ∃ a', p a' ∧ g a' = g a := ⟨a, ha, rfl⟩
    dsimp only
    rw [dif_pos hb]
    exact h a _ ha hb.choose_spec.1 hb.choose_spec.2.symm

/-! ## Two times with a reading -/

section SetupA

variable {X Z Y : Type*}

/-- Admissible history attributions: past in the prior `A₀`, lawful under `τ`. -/
def Admissible (τ : X → Z → Prop) (A₀ : Set X) (H : Set (X × Z)) : Prop :=
  H ⊆ {p | p.1 ∈ A₀ ∧ τ p.1 p.2}

/-- Admission of a past ground. -/
def adm (ψ : Set X) (H : Set (X × Z)) : Set (X × Z) := {p ∈ H | p.1 ∈ ψ}

/-- The retained reading. -/
def R (v : Z → Y) (H : Set (X × Z)) : Set Y := (fun p => v p.2) '' H

/-- The admissible predecessors of a reading. -/
def P (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (y : Y) : Set X :=
  {x ∈ A₀ | ∃ z, τ x z ∧ v z = y}

theorem R_adm_eq_inter (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X)
    (hψ : ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ))
    (H : Set (X × Z)) (hH : Records.Admissible τ A₀ H) :
    R v (adm ψ H) = R v H ∩ {y | P τ A₀ v y ⊆ ψ} := by
  ext y
  constructor
  · rintro ⟨⟨x, z⟩, ⟨hxz, hxψ⟩, rfl⟩
    refine ⟨⟨(x, z), hxz, rfl⟩, ?_⟩
    intro x' hx'
    have hx : x ∈ P τ A₀ v (v z) := ⟨(hH hxz).1, z, (hH hxz).2, rfl⟩
    exact (hψ _ x hx x' hx').mp hxψ
  · rintro ⟨⟨⟨x, z⟩, hxz, rfl⟩, hP⟩
    have hP' : P τ A₀ v (v z) ⊆ ψ := hP
    exact ⟨(x, z), ⟨hxz, hP' ⟨(hH hxz).1, z, (hH hxz).2, rfl⟩⟩, rfl⟩

theorem mem_R_adm_singleton (v : Z → Y) (ψ : Set X) (x : X) (z : Z) :
    v z ∈ R v (adm ψ ({(x, z)} : Set (X × Z))) ↔ x ∈ ψ := by
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hab, ha⟩, -⟩
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    exact ha
  · intro hx
    exact ⟨(x, z), ⟨rfl, hx⟩, rfl⟩

theorem reading_congr_iff_of_singletons (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X)
    {𝒞 : Set (Set (X × Z))} (h𝒞 : ∀ H ∈ 𝒞, Records.Admissible τ A₀ H) (h₁ : ∀ x ∈ A₀, ∀ z, τ x z → {(x, z)} ∈ 𝒞) :
    (∀ H ∈ 𝒞, ∀ H' ∈ 𝒞, R v H = R v H' → R v (adm ψ H) = R v (adm ψ H')) ↔
      ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ) := by
  constructor
  · rintro h y x₁ ⟨hx₁, z₁, ht₁, rfl⟩ x₂ ⟨hx₂, z₂, ht₂, hz⟩
    rw [← mem_R_adm_singleton v ψ x₁ z₁, ← mem_R_adm_singleton v ψ x₂ z₂, hz,
      h _ (h₁ x₁ hx₁ z₁ ht₁) _ (h₁ x₂ hx₂ z₂ ht₂) (by simp [R, hz])]
  · intro hψ H hH H' hH' hR
    rw [R_adm_eq_inter τ A₀ v ψ hψ H (h𝒞 H hH), R_adm_eq_inter τ A₀ v ψ hψ H' (h𝒞 H' hH'), hR]

theorem reading_congr_iff (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X) :
    (∀ H H' : Set (X × Z), Records.Admissible τ A₀ H → Records.Admissible τ A₀ H' → R v H = R v H' →
        R v (adm ψ H) = R v (adm ψ H')) ↔
      ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ) :=
  Iff.trans ⟨fun h H hH H' hH' => h H H' hH hH', fun h H H' hH hH' => h H hH H' hH'⟩ <|
    reading_congr_iff_of_singletons τ A₀ v ψ (𝒞 := {H | Records.Admissible τ A₀ H}) (fun _ h => h)
      fun x hx z hz => by rintro _ rfl; exact ⟨hx, hz⟩

theorem reading_exact_iff (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X) :
    (∃ f : Set Y → Set Y, ∀ H : Set (X × Z), Records.Admissible τ A₀ H → R v (adm ψ H) = f (R v H)) ↔
      ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ) := by
  rw [← reading_congr_iff]
  exact exists_factor_iff (Records.Admissible τ A₀) (fun H => R v (adm ψ H)) (R v)

/-! ### The past–reading relation

It gives the reading after every admission (`R_adm_eq_snd_K`) and updates itself (`K_adm`).  The readings after
admitting single pasts already determine it (`K_eq_of_singletons`).  Nothing here asks that the attributions be
admissible. -/

/-- The past–reading relation of an attribution. -/
def K (v : Z → Y) (H : Set (X × Z)) : Set (X × Y) := {q | ∃ z, (q.1, z) ∈ H ∧ v z = q.2}

theorem K_adm (v : Z → Y) (ψ : Set X) (H : Set (X × Z)) :
    K v (adm ψ H) = K v H ∩ ψ ×ˢ (univ : Set Y) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨z, ⟨hxz, hx⟩, hz⟩
    exact ⟨⟨z, hxz, hz⟩, hx, trivial⟩
  · rintro ⟨⟨z, hxz, hz⟩, hx, -⟩
    exact ⟨z, ⟨hxz, hx⟩, hz⟩

theorem R_adm_eq_snd_K (v : Z → Y) (ψ : Set X) (H : Set (X × Z)) :
    R v (adm ψ H) = Prod.snd '' (K v H ∩ ψ ×ˢ (univ : Set Y)) := by
  rw [← K_adm]; ext y; simp [R, K]

theorem mem_R_adm_singleton_iff_K (v : Z → Y) (H : Set (X × Z)) (x : X) (y : Y) :
    y ∈ R v (adm {x} H) ↔ (x, y) ∈ K v H := by
  constructor
  · rintro ⟨⟨x', z⟩, ⟨hxz, hx'⟩, rfl⟩
    have : x' = x := hx'
    subst this
    exact ⟨z, hxz, rfl⟩
  · rintro ⟨z, hxz, rfl⟩
    exact ⟨(x, z), ⟨hxz, rfl⟩, rfl⟩

theorem K_eq_of_singletons (v : Z → Y) (H H' : Set (X × Z))
    (h : ∀ x : X, R v (adm {x} H) = R v (adm {x} H')) : K v H = K v H' := by
  ext ⟨x, y⟩
  rw [← mem_R_adm_singleton_iff_K, ← mem_R_adm_singleton_iff_K, h x]

theorem R_adm_all_iff_K (v : Z → Y) (H H' : Set (X × Z)) :
    (∀ ψ : Set X, R v (adm ψ H) = R v (adm ψ H')) ↔ K v H = K v H' :=
  ⟨fun h => K_eq_of_singletons v H H' fun x => h {x},
   fun h ψ => by rw [R_adm_eq_snd_K, R_adm_eq_snd_K, h]⟩

end SetupA

/-! ### The later state itself as the reading

At `Y = Z` and `v = id`, in the vocabulary of `Inquiry/ChangeVersusRevision/Change.lean`, admissibility is
`H ⊆ lawful τ ∩ before A₀`, admission of `ψ` is `· ∩ before ψ`, the reading is `present`, and the predecessors are
`A₀ ∩ pred τ y`. -/

section Present

open Inquiry.ChangeVersusRevision (before constant_on_iff lawful pred present)

variable {W : Type}

theorem admissible_iff_lawful_before (τ : W → W → Prop) (A₀ : Set W) (H : Set (W × W)) :
    Records.Admissible τ A₀ H ↔ H ⊆ lawful τ ∩ before A₀ := by
  constructor
  · intro h p hp; exact ⟨(h hp).2, (h hp).1⟩
  · intro h p hp; exact ⟨(h hp).2, (h hp).1⟩

theorem adm_eq_inter_before (ψ : Set W) (H : Set (W × W)) : adm ψ H = H ∩ before ψ := rfl

theorem R_id_eq_present (H : Set (W × W)) : R (id : W → W) H = present H := rfl

theorem P_id_eq_inter_pred (τ : W → W → Prop) (A₀ : Set W) (y : W) :
    P τ A₀ (id : W → W) y = A₀ ∩ pred τ y := by
  ext x
  simp only [P, pred, id, Set.mem_setOf_eq, Set.mem_inter_iff, exists_eq_right]

theorem present_exact_iff (τ : W → W → Prop) (A₀ : Set W) (ψ : Set W) :
    (∃ f : Set W → Set W, ∀ H : Set (W × W), H ⊆ lawful τ ∩ before A₀ →
        present (H ∩ before ψ) = f (present H)) ↔
      ∀ w', A₀ ∩ pred τ w' ⊆ ψ ∨ A₀ ∩ pred τ w' ∩ ψ = ∅ := by
  have e := reading_exact_iff τ A₀ (id : W → W) ψ
  simp only [admissible_iff_lawful_before, adm_eq_inter_before, R_id_eq_present,
    P_id_eq_inter_pred] at e
  rw [e]
  exact forall_congr' fun w' => (constant_on_iff _ ψ).symm

end Present

/-! ## Histories as an abstract type

The joint record is downward closed (`D_downward`), updates itself on admission of a ground in `Ψ` (`D_inter`), and is
the same thing as the survivor function on finite subsets of `Ψ` (`D_eq_iff_surv`).  Admissions commute: what a sequence
of them leaves depends only on the set of grounds admitted (`restrictWord_congr`, `image_restrictWord`). -/

section SetupB

open scoped Classical
open Inquiry.RestrictionFutures (restrictWord restrictWord_eq)

variable {Hist Y : Type*}

/-- Survivors' readings after admitting the finite set `F` of grounds. -/
def surv (v : Hist → Y) (H : Set Hist) (F : Finset (Set Hist)) : Set Y :=
  v '' {h ∈ H | ∀ ψ ∈ F, h ∈ ψ}

/-- The joint-satisfiability record. -/
def D (v : Hist → Y) (Ψ : Set (Set Hist)) (H : Set Hist) (y : Y) : Set (Finset (Set Hist)) :=
  {F | ↑F ⊆ Ψ ∧ ∃ h ∈ H, v h = y ∧ ∀ ψ ∈ F, h ∈ ψ}

variable (v : Hist → Y) (Ψ : Set (Set Hist))

theorem D_downward (H : Set Hist) (y : Y) {F G : Finset (Set Hist)} (hGF : G ⊆ F)
    (hF : F ∈ D v Ψ H y) : G ∈ D v Ψ H y := by
  obtain ⟨hFΨ, h, hH, hv, hs⟩ := hF
  exact ⟨fun ψ hψ => hFΨ (Finset.mem_coe.mpr (hGF (Finset.mem_coe.mp hψ))), h, hH, hv,
    fun ψ hψ => hs ψ (hGF hψ)⟩

theorem D_inter (H : Set Hist) (y : Y) {ψ : Set Hist} (hψ : ψ ∈ Ψ) :
    D v Ψ (H ∩ ψ) y = {F | ↑F ⊆ Ψ ∧ insert ψ F ∈ D v Ψ H y} := by
  ext F
  constructor
  · rintro ⟨hF, h, ⟨hH, hψh⟩, hv, hs⟩
    refine ⟨hF, ?_, h, hH, hv, ?_⟩
    · rw [Finset.coe_insert]; exact Set.insert_subset_iff.mpr ⟨hψ, hF⟩
    · intro φ hφ
      rcases Finset.mem_insert.mp hφ with rfl | hφ
      · exact hψh
      · exact hs φ hφ
  · rintro ⟨hF, -, h, hH, hv, hs⟩
    exact ⟨hF, h, ⟨hH, hs ψ (Finset.mem_insert_self ψ F)⟩, hv,
      fun φ hφ => hs φ (Finset.mem_insert_of_mem hφ)⟩

theorem mem_surv_iff (H : Set Hist) (y : Y) {F : Finset (Set Hist)} (hF : ↑F ⊆ Ψ) :
    y ∈ surv v H F ↔ F ∈ D v Ψ H y := by
  constructor
  · rintro ⟨h, ⟨hH, hs⟩, rfl⟩; exact ⟨hF, h, hH, rfl, hs⟩
  · rintro ⟨-, h, hH, rfl, hs⟩; exact ⟨h, ⟨hH, hs⟩, rfl⟩

theorem D_eq_iff_surv (H H' : Set Hist) :
    D v Ψ H = D v Ψ H' ↔ ∀ F : Finset (Set Hist), ↑F ⊆ Ψ → surv v H F = surv v H' F := by
  constructor
  · intro h F hF
    ext y
    rw [mem_surv_iff v Ψ H y hF, mem_surv_iff v Ψ H' y hF, h]
  · intro h
    funext y
    ext F
    constructor
    · intro hFD
      have hF := hFD.1
      rw [← mem_surv_iff v Ψ H y hF, h F hF] at hFD
      exact (mem_surv_iff v Ψ H' y hF).mp hFD
    · intro hFD
      have hF := hFD.1
      rw [← mem_surv_iff v Ψ H' y hF, ← h F hF] at hFD
      exact (mem_surv_iff v Ψ H y hF).mp hFD

theorem restrictWord_congr (H : Set Hist) {l l' : List (Set Hist)} (hl : l.toFinset = l'.toFinset) :
    restrictWord l H = restrictWord l' H := by
  rw [restrictWord_eq, restrictWord_eq]
  simp only [← List.mem_toFinset, hl]

theorem image_restrictWord (H : Set Hist) (l : List (Set Hist)) :
    v '' restrictWord l H = surv v H l.toFinset := by
  rw [restrictWord_eq]
  unfold surv
  congr 1
  ext h
  simp

theorem D_factors_through {ρ : Type*} (r : Set Hist → ρ)
    (hr : ∀ F : Finset (Set Hist), ↑F ⊆ Ψ → ∃ g : ρ → Set Y, ∀ H, surv v H F = g (r H)) :
    ∃ G : ρ → Y → Set (Finset (Set Hist)), ∀ H, D v Ψ H = G (r H) := by
  have := (exists_factor_iff (fun _ => True) (D v Ψ) r).2 fun H H' _ _ e =>
    (D_eq_iff_surv v Ψ H H').2 fun F hF => by obtain ⟨g, hg⟩ := hr F hF; rw [hg, hg, e]
  simpa using this

/-! ### Grounds that the reading decides

If every ground is constant on the fibres of `v` within `Amb`, the record of a family within `Amb` depends only on its
set of readings; `D_congr_iff` (`Records/SteppedRecords.lean`) gives the converse. -/

theorem D_collapse (Amb : Set Hist)
    (hΨ : ∀ ψ ∈ Ψ, ∀ h ∈ Amb, ∀ h' ∈ Amb, v h = v h' → (h ∈ ψ ↔ h' ∈ ψ))
    (H : Set Hist) (hH : H ⊆ Amb) (y : Y) :
    D v Ψ H y =
      {F : Finset (Set Hist) | ↑F ⊆ Ψ ∧ y ∈ v '' H ∧ ∀ ψ ∈ F, ∀ h ∈ Amb, v h = y → h ∈ ψ} := by
  ext F
  constructor
  · rintro ⟨hF, h, hh, rfl, hs⟩
    exact ⟨hF, ⟨h, hh, rfl⟩, fun ψ hψ h' hh' hv =>
      (hΨ ψ (hF (Finset.mem_coe.mpr hψ)) h (hH hh) h' hh' hv.symm).mp (hs ψ hψ)⟩
  · rintro ⟨hF, ⟨h, hh, rfl⟩, hs⟩
    exact ⟨hF, h, hh, rfl, fun ψ hψ => hs ψ hψ h (hH hh) rfl⟩

/-! ### The type record

It determines `D` (`D_congr_of_KT`), and can keep more (`Examples.TypeNotMinimal.KT_not_minimal`). -/

/-- The `Ψ`-type of a history. -/
def typeOf (Ψ : Set (Set Hist)) (h : Hist) : Set (Set Hist) := {ψ ∈ Ψ | h ∈ ψ}

/-- The type record. -/
def KT (H : Set Hist) : Set (Set (Set Hist) × Y) := (fun h => (typeOf Ψ h, v h)) '' H

theorem D_eq_of_KT (H : Set Hist) (y : Y) :
    D v Ψ H y = {F : Finset (Set Hist) | ↑F ⊆ Ψ ∧ ∃ T, (T, y) ∈ KT v Ψ H ∧ ↑F ⊆ T} := by
  ext F
  constructor
  · rintro ⟨hF, h, hh, rfl, hs⟩
    exact ⟨hF, typeOf Ψ h, ⟨h, hh, rfl⟩, fun ψ hψ => ⟨hF hψ, hs ψ hψ⟩⟩
  · rintro ⟨hF, T, ⟨h, hh, he⟩, hT⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hF, h, hh, rfl, fun ψ hψ => (hT (Finset.mem_coe.mpr hψ)).2⟩

theorem D_congr_of_KT (H H' : Set Hist) (h : KT v Ψ H = KT v Ψ H') : D v Ψ H = D v Ψ H' := by
  funext y
  rw [D_eq_of_KT, D_eq_of_KT, h]

/-! ### A step

If the readings that can follow a state depend on its reading alone, the new record is a union of old ones
(`D'_eq_iUnion`), so over all families the old record determines it.  The converse needs a hypothesis
(`exists_T_of_D_determines`, `Examples.RichnessNeeded.converse_needs_richness`). -/

section Step

variable {Z Z' Y' : Type*}

/-- The joint record after one further step. -/
def D' (fin : Hist → Z) (σ : Z → Z' → Prop) (v' : Z' → Y') (Ψ : Set (Set Hist)) (H : Set Hist)
    (y' : Y') : Set (Finset (Set Hist)) :=
  {F | ↑F ⊆ Ψ ∧ ∃ h ∈ H, ∃ z', σ (fin h) z' ∧ v' z' = y' ∧ ∀ ψ ∈ F, h ∈ ψ}

theorem D'_eq_iUnion (fin : Hist → Z) (σ : Z → Z' → Prop) (v' : Z' → Y') (w : Z → Y)
    (Ψ : Set (Set Hist)) (T : Y → Y' → Prop)
    (hT : ∀ z y', (∃ z', σ z z' ∧ v' z' = y') ↔ T (w z) y') (H : Set Hist) (y' : Y') :
    D' fin σ v' Ψ H y' = ⋃ (y : Y) (_ : T y y'), D (w ∘ fin) Ψ H y := by
  ext F
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨hF, h, hh, z', hσ, hv', hs⟩
    exact ⟨w (fin h), (hT (fin h) y').mp ⟨z', hσ, hv'⟩, hF, h, hh, rfl, hs⟩
  · rintro ⟨y, hTy, hF, h, hh, rfl, hs⟩
    obtain ⟨z', hσ, hv'⟩ := (hT (fin h) y').mpr hTy
    exact ⟨hF, h, hh, z', hσ, hv', hs⟩

theorem exists_T_of_D_determines (fin : Hist → Z) (σ : Z → Z' → Prop) (v' : Z' → Y')
    (w : Z → Y) (Ψ : Set (Set Hist))
    (hdet : ∀ H H' : Set Hist, D (w ∘ fin) Ψ H = D (w ∘ fin) Ψ H' →
      D' fin σ v' Ψ H = D' fin σ v' Ψ H')
    (hrich : ∀ z₁ z₂, w z₁ = w z₂ →
      ∃ h₁ h₂, fin h₁ = z₁ ∧ fin h₂ = z₂ ∧ ∀ ψ ∈ Ψ, (h₁ ∈ ψ ↔ h₂ ∈ ψ)) :
    ∃ T : Y → Y' → Prop, ∀ z y', (∃ z', σ z z' ∧ v' z' = y') ↔ T (w z) y' := by
  refine ⟨fun y y' => ∃ z, w z = y ∧ ∃ z', σ z z' ∧ v' z' = y',
    fun z y' => ⟨fun hz => ⟨z, rfl, hz⟩, ?_⟩⟩
  rintro ⟨z₂, hz₂, z', hσ, hv'⟩
  obtain ⟨h₁, h₂, rfl, rfl, htype⟩ := hrich z z₂ hz₂.symm
  have hD : D (w ∘ fin) Ψ {h₁} = D (w ∘ fin) Ψ {h₂} := by
    funext y
    ext F
    constructor
    · rintro ⟨hF, h, hh, hv, hs⟩
      rw [Set.mem_singleton_iff] at hh; subst hh
      exact ⟨hF, h₂, Set.mem_singleton h₂, hz₂.trans hv,
        fun ψ hψ => (htype ψ (hF (Finset.mem_coe.mpr hψ))).mp (hs ψ hψ)⟩
    · rintro ⟨hF, h, hh, hv, hs⟩
      rw [Set.mem_singleton_iff] at hh; subst hh
      exact ⟨hF, h₁, Set.mem_singleton h₁, hz₂.symm.trans hv,
        fun ψ hψ => (htype ψ (hF (Finset.mem_coe.mpr hψ))).mpr (hs ψ hψ)⟩
  have hD' := hdet _ _ hD
  have hmem : (∅ : Finset (Set Hist)) ∈ D' fin σ v' Ψ {h₂} y' :=
    ⟨by simp, h₂, Set.mem_singleton h₂, z', hσ, hv', by simp⟩
  rw [← hD'] at hmem
  obtain ⟨-, h, hh, z'', hσ', hv'', -⟩ := hmem
  rw [Set.mem_singleton_iff] at hh; subst hh
  exact ⟨z'', hσ', hv''⟩

end Step

/-! ### Withdrawal

The joint record of the base family together with the set now admitted answers for every sequence of admissions and
withdrawals (`surv_run_eq`).  The record of the family now surviving does not
(`Examples.WithdrawalWitness.no_withdrawal_map`). -/

-- Admitting or withdrawing a ground, and running a sequence of such operations on the admitted
-- set, are `Cascade.Withdrawal.Ledgers.Operations.Op` and
-- `Cascade.Withdrawal.Ledgers.Operations.run` (`Withdrawal/Ledgers/Operations.lean`).
open Withdrawal.Ledgers.Operations

theorem run_subset (ops : List (Op (Set Hist))) (F : Finset (Set Hist)) (hF : ↑F ⊆ Ψ)
    (hops : ∀ o ∈ ops, o.ground ∈ Ψ) : ↑(run ops F) ⊆ Ψ := by
  induction ops generalizing F with
  | nil => exact hF
  | cons o ops ih =>
    show ↑(run ops (o.apply F)) ⊆ Ψ
    apply ih
    · cases o with
      | admit ψ =>
        show ↑(insert ψ F) ⊆ Ψ
        rw [Finset.coe_insert]
        exact Set.insert_subset_iff.mpr ⟨hops (Op.admit ψ) (by simp), hF⟩
      | withdraw ψ =>
        show ↑(F.erase ψ) ⊆ Ψ
        exact (Finset.coe_subset.mpr (Finset.erase_subset ψ F)).trans hF
    · intro o' ho'
      exact hops o' (List.mem_cons_of_mem _ ho')

theorem surv_run_eq (H : Set Hist) (ops : List (Op (Set Hist))) (F : Finset (Set Hist))
    (hF : ↑F ⊆ Ψ) (hops : ∀ o ∈ ops, o.ground ∈ Ψ) :
    surv v H (run ops F) = {y | run ops F ∈ D v Ψ H y} := by
  ext y
  exact mem_surv_iff v Ψ H y (run_subset Ψ ops F hF hops)

end SetupB

/-! ## Examples -/

section Examples

open scoped Classical

/-! ### Equal survivors under each ground alone, different joint records -/

namespace Examples.Separation

def A : Set (Bool × Bool) := {h | h.1 = true}
def B : Set (Bool × Bool) := {h | h.2 = true}
def Ψ : Set (Set (Bool × Bool)) := {A, B}
def v : Bool × Bool → Unit := fun _ => ()
def Hpar : Set (Bool × Bool) := {(false, false), (true, true)}
def Hcross : Set (Bool × Bool) := {(false, true), (true, false)}

theorem surv_univ_of {H : Set (Bool × Bool)} {F : Finset (Set (Bool × Bool))}
    (h : ∃ x ∈ H, ∀ ψ ∈ F, x ∈ ψ) : surv v H F = univ := by
  obtain ⟨x, hx, hs⟩ := h
  ext ⟨⟩
  exact ⟨fun _ => trivial, fun _ => ⟨x, ⟨hx, hs⟩, rfl⟩⟩

theorem reading_eq : v '' Hpar = v '' Hcross := by
  ext ⟨⟩
  exact ⟨fun _ => ⟨(false, true), by simp [Hcross], rfl⟩,
    fun _ => ⟨(false, false), by simp [Hpar], rfl⟩⟩

theorem surv_empty : surv v Hpar ∅ = surv v Hcross ∅ := by
  rw [surv_univ_of ⟨(false, false), by simp [Hpar], by simp⟩,
    surv_univ_of ⟨(false, true), by simp [Hcross], by simp⟩]

theorem surv_A : surv v Hpar {A} = surv v Hcross {A} := by
  rw [surv_univ_of ⟨(true, true), by simp [Hpar], by simp [A]⟩,
    surv_univ_of ⟨(true, false), by simp [Hcross], by simp [A]⟩]

theorem surv_B : surv v Hpar {B} = surv v Hcross {B} := by
  rw [surv_univ_of ⟨(true, true), by simp [Hpar], by simp [B]⟩,
    surv_univ_of ⟨(false, true), by simp [Hcross], by simp [B]⟩]

theorem surv_AB_par : surv v Hpar {A, B} = univ :=
  surv_univ_of ⟨(true, true), by simp [Hpar], by
    intro ψ hψ
    rcases Finset.mem_insert.mp hψ with rfl | hψ
    · simp [A]
    · rw [Finset.mem_singleton.mp hψ]; simp [B]⟩

theorem surv_AB_cross : surv v Hcross {A, B} = ∅ := by
  ext u
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨x, ⟨hx, hs⟩, -⟩
  have hA : x ∈ A := hs A (Finset.mem_insert_self A {B})
  have hB : x ∈ B := hs B (Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
  simp only [Hcross, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · simp [A] at hA
  · simp [B] at hB

theorem separating :
    v '' Hpar = v '' Hcross ∧ surv v Hpar ∅ = surv v Hcross ∅ ∧
      surv v Hpar {A} = surv v Hcross {A} ∧ surv v Hpar {B} = surv v Hcross {B} ∧
      surv v Hpar {A, B} ≠ surv v Hcross {A, B} ∧ D v Ψ Hpar ≠ D v Ψ Hcross := by
  have hne : surv v Hpar {A, B} ≠ surv v Hcross {A, B} := by
    rw [surv_AB_par, surv_AB_cross]
    exact Set.univ_nonempty.ne_empty
  refine ⟨reading_eq, surv_empty, surv_A, surv_B, hne, ?_⟩
  intro h
  have hsub : ↑({A, B} : Finset (Set (Bool × Bool))) ⊆ Ψ := by
    intro ψ hψ
    simp only [Finset.coe_insert, Finset.coe_singleton] at hψ
    exact hψ
  exact hne ((D_eq_iff_surv v Ψ Hpar Hcross).mp h _ hsub)

end Examples.Separation

/-! ### The type record is not minimal -/

namespace Examples.TypeNotMinimal

def Ψ : Set (Set Bool) := {{true}}
def v : Bool → Unit := fun _ => ()

theorem sat_true {F : Finset (Set Bool)} (hF : ↑F ⊆ Ψ) : ∀ ψ ∈ F, true ∈ ψ := by
  intro ψ hψ
  have : ψ = {true} := hF (Finset.mem_coe.mpr hψ)
  rw [this]; exact Set.mem_singleton true

theorem KT_not_minimal :
    KT v Ψ (univ : Set Bool) ≠ KT v Ψ {true} ∧ D v Ψ (univ : Set Bool) = D v Ψ {true} := by
  constructor
  · intro h
    have hmem : (typeOf Ψ false, ()) ∈ KT v Ψ (univ : Set Bool) := ⟨false, trivial, rfl⟩
    rw [h] at hmem
    obtain ⟨x, hx, he⟩ := hmem
    rw [Set.mem_singleton_iff] at hx; subst hx
    simp only [Prod.mk.injEq] at he
    have h1 : ({true} : Set Bool) ∈ typeOf Ψ «true» := ⟨Set.mem_singleton _, Set.mem_singleton _⟩
    rw [he.1] at h1
    exact absurd h1.2 (by simp)
  · funext y
    ext F
    constructor
    · rintro ⟨hF, -⟩; exact ⟨hF, true, Set.mem_singleton true, rfl, sat_true hF⟩
    · rintro ⟨hF, -⟩; exact ⟨hF, true, trivial, rfl, sat_true hF⟩

end Examples.TypeNotMinimal

/-! ### Composition through an interface

The joint record of a composite of two stages is computed from what each interface value `b` allows on either side
(`joint_mem_D_iff`), the first stage entering through its record indexed by `b` (`joint_mem_D_iff_stage`).  Records for
the grounds of each stage alone, indexed by the final reading, do not determine it
(`Examples.CompositionWitness.forget_interface`). -/

section Composition

variable {X₀ X₁ Y : Type*}

/-- Composite family of a two-stage relation. -/
def comp (E₁ : Set (X₀ × X₁)) (E₂ : Set (X₁ × Y)) : Set (X₀ × X₁ × Y) :=
  {h | (h.1, h.2.1) ∈ E₁ ∧ (h.2.1, h.2.2) ∈ E₂}

def fin3 : X₀ × X₁ × Y → Y := fun h => h.2.2
def lift₁ (ψ : Set X₀) : Set (X₀ × X₁ × Y) := {h | h.1 ∈ ψ}
def lift₂ (ψ : Set X₁) : Set (X₀ × X₁ × Y) := {h | h.2.1 ∈ ψ}

def liftΨ (Ψ₁ : Set (Set X₀)) (Ψ₂ : Set (Set X₁)) : Set (Set (X₀ × X₁ × Y)) :=
  lift₁ '' Ψ₁ ∪ lift₂ '' Ψ₂

noncomputable def joint (F₁ : Finset (Set X₀)) (F₂ : Finset (Set X₁)) : Finset (Set (X₀ × X₁ × Y)) :=
  F₁.image lift₁ ∪ F₂.image lift₂

theorem sat_joint (F₁ : Finset (Set X₀)) (F₂ : Finset (Set X₁)) (h : X₀ × X₁ × Y) :
    (∀ ψ ∈ joint F₁ F₂, h ∈ ψ) ↔ (∀ ψ ∈ F₁, h.1 ∈ ψ) ∧ (∀ ψ ∈ F₂, h.2.1 ∈ ψ) := by
  constructor
  · intro hs
    exact ⟨fun ψ hψ => hs (lift₁ ψ) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hψ)),
      fun ψ hψ => hs (lift₂ ψ) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hψ))⟩
  · rintro ⟨h1, h2⟩ φ hφ
    rcases Finset.mem_union.mp hφ with hφ | hφ
    · obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hφ; exact h1 ψ hψ
    · obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hφ; exact h2 ψ hψ

theorem joint_subset {Ψ₁ : Set (Set X₀)} {Ψ₂ : Set (Set X₁)} {F₁ : Finset (Set X₀)}
    {F₂ : Finset (Set X₁)} (hF₁ : ↑F₁ ⊆ Ψ₁) (hF₂ : ↑F₂ ⊆ Ψ₂) :
    ((joint F₁ F₂ : Finset (Set (X₀ × X₁ × Y))) : Set (Set (X₀ × X₁ × Y))) ⊆ liftΨ Ψ₁ Ψ₂ := by
  intro φ hφ
  rw [Finset.mem_coe] at hφ
  rcases Finset.mem_union.mp hφ with hφ | hφ
  · obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hφ
    exact Or.inl ⟨ψ, hF₁ (Finset.mem_coe.mpr hψ), rfl⟩
  · obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hφ
    exact Or.inr ⟨ψ, hF₂ (Finset.mem_coe.mpr hψ), rfl⟩

theorem joint_mem_D_iff (E₁ : Set (X₀ × X₁)) (E₂ : Set (X₁ × Y)) (Ψ₁ : Set (Set X₀))
    (Ψ₂ : Set (Set X₁)) (F₁ : Finset (Set X₀)) (F₂ : Finset (Set X₁))
    (hF₁ : ↑F₁ ⊆ Ψ₁) (hF₂ : ↑F₂ ⊆ Ψ₂) (c : Y) :
    joint F₁ F₂ ∈ D fin3 (liftΨ Ψ₁ Ψ₂) (comp E₁ E₂) c ↔
      ∃ b, (b, c) ∈ E₂ ∧ (∀ ψ ∈ F₂, b ∈ ψ) ∧ ∃ a, (a, b) ∈ E₁ ∧ ∀ ψ ∈ F₁, a ∈ ψ := by
  constructor
  · rintro ⟨-, ⟨a, b, c'⟩, ⟨h1, h2⟩, rfl, hs⟩
    rw [sat_joint] at hs
    exact ⟨b, h2, hs.2, a, h1, hs.1⟩
  · rintro ⟨b, h2, hb, a, h1, ha⟩
    exact ⟨joint_subset hF₁ hF₂, (a, b, c), ⟨h1, h2⟩, rfl, (sat_joint F₁ F₂ _).mpr ⟨ha, hb⟩⟩

/-- The interface-indexed stage-0 record. -/
def stage₁ (E₁ : Set (X₀ × X₁)) (Ψ₁ : Set (Set X₀)) (b : X₁) : Set (Finset (Set X₀)) :=
  {F₁ | ↑F₁ ⊆ Ψ₁ ∧ ∃ a, (a, b) ∈ E₁ ∧ ∀ ψ ∈ F₁, a ∈ ψ}

theorem joint_mem_D_iff_stage (E₁ : Set (X₀ × X₁)) (E₂ : Set (X₁ × Y)) (Ψ₁ : Set (Set X₀))
    (Ψ₂ : Set (Set X₁)) (F₁ : Finset (Set X₀)) (F₂ : Finset (Set X₁))
    (hF₁ : ↑F₁ ⊆ Ψ₁) (hF₂ : ↑F₂ ⊆ Ψ₂) (c : Y) :
    joint F₁ F₂ ∈ D fin3 (liftΨ Ψ₁ Ψ₂) (comp E₁ E₂) c ↔
      ∃ b, (b, c) ∈ E₂ ∧ (∀ ψ ∈ F₂, b ∈ ψ) ∧ F₁ ∈ stage₁ E₁ Ψ₁ b := by
  rw [joint_mem_D_iff E₁ E₂ Ψ₁ Ψ₂ F₁ F₂ hF₁ hF₂ c]
  constructor
  · rintro ⟨b, h2, hb, rest⟩; exact ⟨b, h2, hb, hF₁, rest⟩
  · rintro ⟨b, h2, hb, -, rest⟩; exact ⟨b, h2, hb, rest⟩

end Composition

namespace Examples.CompositionWitness

def Ψ₁ : Set (Set Bool) := {{true}}
def Ψ₂ : Set (Set Bool) := {{true}}
def E₁par : Set (Bool × Bool) := {(false, false), (true, true)}
def E₁cross : Set (Bool × Bool) := {(false, true), (true, false)}
def E₂ : Set (Bool × Unit) := univ

open TypeNotMinimal (sat_true)

abbrev Dpar := D fin3 (liftΨ Ψ₁ Ψ₂) (comp E₁par E₂)
abbrev Dcross := D fin3 (liftΨ Ψ₁ Ψ₂) (comp E₁cross E₂)

theorem empty_sub {α : Type*} (S : Set (Set α)) : ↑(∅ : Finset (Set α)) ⊆ S := by simp

theorem forget_interface :
    (∀ F₁ : Finset (Set Bool), ↑F₁ ⊆ Ψ₁ → ∀ c,
        (joint F₁ ∅ ∈ Dpar c ↔ joint F₁ ∅ ∈ Dcross c)) ∧
    (∀ F₂ : Finset (Set Bool), ↑F₂ ⊆ Ψ₂ → ∀ c,
        (joint ∅ F₂ ∈ Dpar c ↔ joint ∅ F₂ ∈ Dcross c)) ∧
    joint {{true}} {{true}} ∈ Dpar () ∧ joint {{true}} {{true}} ∉ Dcross () := by
  have h1 : ↑({{true}} : Finset (Set Bool)) ⊆ Ψ₁ := by simp [Ψ₁]
  have h2 : ↑({{true}} : Finset (Set Bool)) ⊆ Ψ₂ := by simp [Ψ₂]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F₁ hF₁ c
    rw [joint_mem_D_iff _ _ _ _ _ _ hF₁ (empty_sub _) c,
      joint_mem_D_iff _ _ _ _ _ _ hF₁ (empty_sub _) c]
    exact ⟨fun _ => ⟨false, trivial, by simp, true, by simp [E₁cross], sat_true hF₁⟩,
      fun _ => ⟨true, trivial, by simp, true, by simp [E₁par], sat_true hF₁⟩⟩
  · intro F₂ hF₂ c
    rw [joint_mem_D_iff _ _ _ _ _ _ (empty_sub _) hF₂ c,
      joint_mem_D_iff _ _ _ _ _ _ (empty_sub _) hF₂ c]
    exact ⟨fun _ => ⟨true, trivial, sat_true hF₂, false, by simp [E₁cross], by simp⟩,
      fun _ => ⟨true, trivial, sat_true hF₂, true, by simp [E₁par], by simp⟩⟩
  · rw [joint_mem_D_iff _ _ _ _ _ _ h1 h2]
    exact ⟨true, trivial, by simp, true, by simp [E₁par], by simp⟩
  · rw [joint_mem_D_iff _ _ _ _ _ _ h1 h2]
    rintro ⟨b, -, hb, a, hab, ha⟩
    have hb' : b ∈ ({true} : Set Bool) := hb {true} (Finset.mem_singleton_self _)
    have ha' : a ∈ ({true} : Set Bool) := ha {true} (Finset.mem_singleton_self _)
    rw [Set.mem_singleton_iff] at hb' ha'
    subst hb' ha'
    simp [E₁cross] at hab

end Examples.CompositionWitness

/-! ### The richness hypothesis of `exists_T_of_D_determines` cannot be dropped -/

namespace Examples.RichnessNeeded

def Ψ : Set (Set Bool) := {{true}, {false}}
def w : Bool → Unit := fun _ => ()
def σ : Bool → Bool → Prop := fun z z' => z' = z

theorem singleton_sub (b : Bool) : ↑({{b}} : Finset (Set Bool)) ⊆ Ψ := by
  cases b <;> simp [Ψ]

theorem mem_iff_D (H : Set Bool) (b : Bool) :
    ({{b}} : Finset (Set Bool)) ∈ D (w ∘ id) Ψ H () ↔ b ∈ H := by
  constructor
  · rintro ⟨-, h, hh, -, hs⟩
    have : h ∈ ({b} : Set Bool) := hs {b} (Finset.mem_singleton_self _)
    rw [Set.mem_singleton_iff] at this
    rwa [this] at hh
  · intro hb
    refine ⟨singleton_sub b, b, hb, rfl, ?_⟩
    intro ψ hψ
    rw [Finset.mem_singleton.mp hψ]
    exact Set.mem_singleton b

theorem converse_needs_richness :
    (∀ H H' : Set Bool, D (w ∘ id) Ψ H = D (w ∘ id) Ψ H' →
        D' id σ id Ψ H = D' id σ id Ψ H') ∧
      ¬ ∃ T : Unit → Bool → Prop, ∀ z y', (∃ z', σ z z' ∧ id z' = y') ↔ T (w z) y' := by
  constructor
  · intro H H' h
    have : H = H' := by
      ext b
      rw [← mem_iff_D, ← mem_iff_D, h]
    rw [this]
  · rintro ⟨T, hT⟩
    have ht : T () «true» := (hT true true).mp ⟨true, rfl, rfl⟩
    obtain ⟨z', hσ, hz'⟩ := (hT false true).mpr ht
    simp only [σ, id] at hσ hz'
    rw [hσ] at hz'
    exact Bool.false_ne_true hz'

end Examples.RichnessNeeded

/-! ### Withdrawal is not a function of the current record -/

namespace Examples.WithdrawalWitness

def Ψ : Set (Set Bool) := {{true}}
def ψ : Set Bool := {true}
def H₁ : Set Bool := {true}
def H₂ : Set Bool := univ

theorem withdrawal_witness :
    H₁ ⊂ H₂ ∧ ψ ∈ Ψ ∧ D id Ψ (H₁ ∩ ψ) = D id Ψ (H₂ ∩ ψ) ∧ D id Ψ H₁ ≠ D id Ψ H₂ := by
  refine ⟨?_, Set.mem_singleton _, ?_, ?_⟩
  · rw [H₂, Set.ssubset_univ_iff]
    intro h
    have : false ∈ H₁ := h ▸ Set.mem_univ false
    simp [H₁] at this
  · have : H₁ ∩ ψ = H₂ ∩ ψ := by simp [H₁, H₂, ψ]
    rw [this]
  · intro h
    have hm : (∅ : Finset (Set Bool)) ∈ D id Ψ H₂ «false» := ⟨by simp, false, trivial, rfl, by simp⟩
    rw [← h] at hm
    obtain ⟨-, x, hx, hxv, -⟩ := hm
    rw [H₁, Set.mem_singleton_iff] at hx
    rw [hx] at hxv
    simp at hxv

theorem no_withdrawal_map :
    ¬ ∃ W : (Bool → Set (Finset (Set Bool))) → Bool → Set (Finset (Set Bool)),
      ∀ H : Set Bool, D id Ψ H = W (D id Ψ (H ∩ ψ)) := by
  rintro ⟨W, hW⟩
  obtain ⟨-, -, he, hne⟩ := withdrawal_witness
  exact hne (by rw [hW H₁, hW H₂, he])

end Examples.WithdrawalWitness

end Examples

end Cascade.Histories.Records

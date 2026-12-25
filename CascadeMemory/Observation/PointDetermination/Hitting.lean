import CascadeMemory.Observation.PointDetermination.Correspondences
import Cascade.Sufficiency
import Cascade.Observation
import Cascade.Assembly

open Cascade.Sufficiency.PointDetermination (col col_eq_predicted_iff ext forced hitting predicted
  sInter_hitting_eq_forced univ_mem_hitting)


/-!
# Point determination in complete lattices, and hitting families

The join of a lattice-valued payload over a subfamily depends only on the view image exactly when the payload is
constant on the fibres of the view (`iSup_descent_iff`); the additive extension of a set-valued contribution and the
existence of a member with a property are instances.  The column equation of an assembly is such a constancy
(`col_eq_predicted_iff_resolves`).  For nonempty sets within the ambient set, the ambient set is the only hitting set
exactly when all its points are forced (`hitting_singleton_iff`).
With set-valued payloads the attainable outputs over one view image need not be a hitting family
(`attain_not_hitting`).
-/

namespace Cascade.Observation.PointDetermination.Hitting
open Cascade.Observation Cascade.Answer Cascade.Family Cascade.Sufficiency Sufficiency.PointDetermination

/-! ## 1. Joins in any complete lattice -/
section Lattice
variable {M V L : Type} [CompleteLattice L]

theorem iSup_descent_iff {D : Set M} {α : M → V} {f : M → L} :
    (∀ Γ₁ ⊆ D, ∀ Γ₂ ⊆ D, α '' Γ₁ = α '' Γ₂ → (⨆ m ∈ Γ₁, f m) = ⨆ m ∈ Γ₂, f m) ↔
      Resolves D α f := by
  constructor
  · intro h m hm m' hm' e
    have := h {m} (Set.singleton_subset_iff.2 hm) {m'} (Set.singleton_subset_iff.2 hm')
      (by rw [Set.image_singleton, Set.image_singleton, e])
    simpa using this
  · intro h
    have side : ∀ Γ₁ ⊆ D, ∀ Γ₂ ⊆ D, α '' Γ₁ = α '' Γ₂ → (⨆ m ∈ Γ₁, f m) ≤ ⨆ m ∈ Γ₂, f m := by
      intro Γ₁ h₁ Γ₂ h₂ e
      refine iSup₂_le fun m hm => ?_
      obtain ⟨m', hm', hα⟩ : α m ∈ α '' Γ₂ := e ▸ ⟨m, hm, rfl⟩
      rw [h m (h₁ hm) m' (h₂ hm') hα.symm]
      exact le_iSup₂ (f := fun m _ => f m) m' hm'
    intro Γ₁ h₁ Γ₂ h₂ e
    exact le_antisymm (side Γ₁ h₁ Γ₂ h₂ e) (side Γ₂ h₂ Γ₁ h₁ e.symm)

/-- The additive extension is the `Set X` instance (`Correspondences.ext_eq_biUnion`). -/
example {X : Type} {D : Set M} {α : M → V} {R : M → Set X} :
    (∀ Γ₁ ⊆ D, ∀ Γ₂ ⊆ D, α '' Γ₁ = α '' Γ₂ → ext R Γ₁ = ext R Γ₂) ↔ Resolves D α R := by
  simp only [Correspondences.ext_eq_biUnion]; exact iSup_descent_iff

theorem exists_descent_iff {D : Set M} {α : M → V} {e : M → Prop} :
    (∀ Γ₁ ⊆ D, ∀ Γ₂ ⊆ D, α '' Γ₁ = α '' Γ₂ → ((∃ m ∈ Γ₁, e m) ↔ ∃ m ∈ Γ₂, e m)) ↔
      Recognizes D α e := by
  have h1 : ∀ Γ : Set M, (∃ m ∈ Γ, e m) = ⨆ m ∈ Γ, e m := fun Γ => by simp
  rw [Correspondences.recognizes_iff_resolves, ← iSup_descent_iff]
  refine forall₂_congr fun Γ₁ _ => forall₂_congr fun Γ₂ _ => imp_congr_right fun _ => ?_
  rw [h1, h1]; exact ⟨propext, fun h => h ▸ Iff.rfl⟩

theorem iSup_eq_iff_points {Y : Type} (R R' : Y → L) :
    (∀ O : Set Y, (⨆ y ∈ O, R y) = ⨆ y ∈ O, R' y) ↔ ∀ y, R y = R' y :=
  ⟨fun h y => by simpa using h {y}, fun h O => by simp only [h]⟩

end Lattice

/-! ## 2. The column equation is constancy of the column on interface fibres of the outside parts -/
section Amalg
variable {M X Y I : Type} {Γ : Set M}
open Cascade.Assembly

theorem col_eq_predicted_iff_resolves (S : PreSurgery Γ X Y I) :
    (∀ y, col S y = predicted S y) ↔ Resolves (S.out '' Γ) S.κ (col S) := by
  rw [col_eq_predicted_iff]
  constructor
  · intro hA y ⟨n, hn, hy⟩ y' ⟨n', hn', hy'⟩ e
    subst hy; subst hy'
    have side : ∀ a ∈ Γ, ∀ b ∈ Γ, S.κ (S.out a) = S.κ (S.out b) →
        col S (S.out a) ⊆ col S (S.out b) := by
      rintro a ha b hb eab x ⟨m, hm, rfl, hma⟩
      have : S.ι (S.ins m) = S.κ (S.out b) := by rw [S.compat m hm, hma, eab]
      obtain ⟨m'', hm'', e1, e2⟩ := hA m hm b hb this
      exact ⟨m'', hm'', e1, e2⟩
    exact le_antisymm (side n hn n' hn' e) (side n' hn' n hn e.symm)
  · intro hR m hm m' hm' e
    have e' : S.κ (S.out m) = S.κ (S.out m') := by rw [← S.compat m hm, e]
    have hs := hR (S.out m) ⟨m, hm, rfl⟩ (S.out m') ⟨m', hm', rfl⟩ e'
    have hx : S.ins m ∈ col S (S.out m) := ⟨m, hm, rfl, rfl⟩
    rw [hs] at hx
    obtain ⟨m'', hm'', e1, e2⟩ := hx
    exact ⟨m'', hm'', e1, e2⟩

end Amalg

/-! ## 3. Hitting families with one member -/
section Hitting
variable {X : Type}

theorem hitting_singleton_iff {𝒜 : Set (Set X)} {U : Set X}
    (h𝒜 : ∀ A ∈ 𝒜, A ⊆ U ∧ A.Nonempty) :
    hitting 𝒜 U = {U} ↔ U ⊆ forced 𝒜 := by
  constructor
  · intro h
    rw [← sInter_hitting_eq_forced h𝒜, h, Set.sInter_singleton]
  · intro h
    have hf : forced 𝒜 = U := le_antisymm
      (by rw [← sInter_hitting_eq_forced h𝒜]; exact Set.sInter_subset_of_mem (univ_mem_hitting h𝒜)) h
    ext F; constructor
    · intro hF
      have : forced 𝒜 ⊆ F := (sInter_hitting_eq_forced h𝒜) ▸ Set.sInter_subset_of_mem hF
      exact le_antisymm hF.1 (hf ▸ this)
    · rintro rfl; exact univ_mem_hitting h𝒜

end Hitting

/-! ## 4. Set-valued payloads: the attainable outputs over one view image need not be a hitting family -/
section NotHitting

/-- Payload on two situations sharing one view value: `{0,1}` and `{2}`. -/
def R0 : Fin 2 → Set (Fin 3) := fun i => if i = 0 then {0, 1} else {2}

/-- Attainable outputs over subfamilies whose (constant) view image is the whole point. -/
def attain : Set (Set (Fin 3)) :=
  {T | ∃ G : Set (Fin 2), (fun _ => ()) '' G = (Set.univ : Set Unit) ∧ ext R0 G = T}

theorem attain_not_hitting : ¬ ∃ (𝒜 : Set (Set (Fin 3))) (U : Set (Fin 3)), attain = hitting 𝒜 U := by
  rintro ⟨𝒜, U, h⟩
  have h2 : ({2} : Set (Fin 3)) ∈ attain := ⟨{1}, by ext u; simp, by
    ext x; simp [PointDetermination.ext, R0]⟩
  have hall : (Set.univ : Set (Fin 3)) ∈ attain := ⟨Set.univ, by ext u; simp, by
    ext x; fin_cases x <;> simp [PointDetermination.ext, R0]⟩
  rw [h] at h2 hall
  have h02 : ({0, 2} : Set (Fin 3)) ∈ hitting 𝒜 U := by
    refine ⟨fun x _ => hall.1 (Set.mem_univ x), fun A hA => ?_⟩
    obtain ⟨a, ha, ha2⟩ := h2.2 A hA
    exact ⟨a, ha, by simp at ha2; simp [ha2]⟩
  rw [← h] at h02
  obtain ⟨G, -, hG⟩ := h02
  have h0 : (0 : Fin 3) ∈ PointDetermination.ext R0 G := by rw [hG]; simp
  obtain ⟨m, hm, hx⟩ := h0
  have hm0 : m = 0 := by
    fin_cases m
    · rfl
    · simp [R0] at hx
  subst hm0
  have h1 : (1 : Fin 3) ∈ PointDetermination.ext R0 G := ⟨0, hm, by simp [R0]⟩
  rw [hG] at h1
  simp at h1

end NotHitting

end Cascade.Observation.PointDetermination.Hitting

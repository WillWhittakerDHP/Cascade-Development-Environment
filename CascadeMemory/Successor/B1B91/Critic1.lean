import Research.PointDetermination
import Cascade.Sufficiency
import Cascade.Observation
import Cascade.Assembly

open B1B91 (Hits col col_eq_predicted_iff ext forced hitting hitting_interval_iff predicted sInter_hitting_eq_forced univ_mem_hitting)


/-!
# B1-B91 critic-1: checks on the point-determination claims

Research Lean, not adopted.  Cascade 1.0.1.
-/

namespace B1B91C1
open Cascade.Observation Cascade.Answer Cascade.Family Cascade.Sufficiency B1B91

/-! ## 1. The trunk in its natural generality: any complete lattice -/
section Lattice
variable {M V L : Type} [CompleteLattice L]

/-- **Lattice trunk.**  The join of a lattice-valued payload over a subfamily is invariant under
equal view images on all subfamilies of `D` iff the payload is fibre-constant on `D`. -/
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

/-- `B1B91.ext` is the `Set X` instance of the lattice join. -/
theorem ext_eq_iSup {X : Type} (R : M → Set X) (Γ : Set M) : ext R Γ = ⨆ m ∈ Γ, R m := by
  ext x; simp [ext]

/-- The set-valued trunk recovered from the lattice trunk. -/
example {X : Type} {D : Set M} {α : M → V} {R : M → Set X} :
    (∀ Γ₁ ⊆ D, ∀ Γ₂ ⊆ D, α '' Γ₁ = α '' Γ₂ → ext R Γ₁ = ext R Γ₂) ↔ Resolves D α R := by
  simp only [ext_eq_iSup]; exact iSup_descent_iff

/-- A `Prop`-valued instance: whether the subfamily has any `e`-member is a function of its view
image on all subfamilies of `D` iff `e` is recognized. -/
theorem exists_descent_iff {D : Set M} {α : M → V} {e : M → Prop} :
    (∀ Γ₁ ⊆ D, ∀ Γ₂ ⊆ D, α '' Γ₁ = α '' Γ₂ → ((∃ m ∈ Γ₁, e m) ↔ ∃ m ∈ Γ₂, e m)) ↔
      Recognizes D α e := by
  have h1 : ∀ Γ : Set M, (∃ m ∈ Γ, e m) = ⨆ m ∈ Γ, e m := fun Γ => by simp
  have h2 : Recognizes D α e ↔ Resolves D α e :=
    ⟨fun h m hm m' hm' hα => propext (h m hm m' hm' hα),
     fun h m hm m' hm' hα => by rw [h m hm m' hm' hα]⟩
  rw [h2, ← iSup_descent_iff]
  refine forall₂_congr fun Γ₁ _ => forall₂_congr fun Γ₂ _ => imp_congr_right fun _ => ?_
  rw [h1, h1]; exact ⟨propext, fun h => h ▸ Iff.rfl⟩

/-- Point determination of two lattice-valued additive operations. -/
theorem iSup_eq_iff_points {Y : Type} (R R' : Y → L) :
    (∀ O : Set Y, (⨆ y ∈ O, R y) = ⨆ y ∈ O, R' y) ↔ ∀ y, R y = R' y :=
  ⟨fun h y => by simpa using h {y}, fun h O => by simp only [h]⟩

end Lattice

/-! ## 2. C3's content is the (outside-side) section constancy: an MVD, pointwise -/
section Amalg
variable {M X Y I : Type} {Γ : Set M}
open Cascade.Assembly

/-- The column equation (C3's pointwise core) is constancy of the column on the occurring outside
parts' interface fibres: the mirror of `B1A03.amalg_iff_section_const`. -/
theorem col_eq_predicted_iff_resolves (S : PreSurgery Γ X Y I) :
    (∀ y, col S y = predicted S y) ↔ Resolves (S.out '' Γ) S.κ (col S) := by
  rw [col_eq_predicted_iff, amalg_iff]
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

/-! ## 3. C4: "is an order interval" with a free top -/
section Hitting
variable {X : Type}

theorem hitting_interval_iff_general {𝒜 : Set (Set X)} {U : Set X}
    (h𝒜 : ∀ A ∈ 𝒜, A ⊆ U ∧ A.Nonempty) :
    (∃ L H, hitting 𝒜 U = Set.Icc L H) ↔ Hits 𝒜 (forced 𝒜) := by
  rw [← hitting_interval_iff h𝒜]
  constructor
  · rintro ⟨L, H, hLH⟩
    refine ⟨L, ?_⟩
    have hU := univ_mem_hitting h𝒜
    rw [hLH] at hU
    have hHU : H = U := by
      have hH : H ∈ hitting 𝒜 U := by rw [hLH]; exact ⟨hU.1.trans hU.2, le_rfl⟩
      exact le_antisymm hH.1 hU.2
    rw [hLH, hHU]
  · rintro ⟨L, hL⟩; exact ⟨L, U, hL⟩

/-- Single-fibre constancy (the attainable family is one point) is "everything is forced". -/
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

/-! ## 4. Witness: with set-valued (non-singleton) payloads, the attainable outputs over one view
image need not be a hitting family (they need not be up-closed). -/
section NotHitting

/-- Payload on two situations sharing one view value: `{0,1}` and `{2}`. -/
def R0 : Fin 2 → Set (Fin 3) := fun i => if i = 0 then {0, 1} else {2}

/-- Attainable outputs over subfamilies whose (constant) view image is the whole point. -/
def attain : Set (Set (Fin 3)) :=
  {T | ∃ G : Set (Fin 2), (fun _ => ()) '' G = (Set.univ : Set Unit) ∧ ext R0 G = T}

theorem attain_not_hitting : ¬ ∃ (𝒜 : Set (Set (Fin 3))) (U : Set (Fin 3)), attain = hitting 𝒜 U := by
  rintro ⟨𝒜, U, h⟩
  have h2 : ({2} : Set (Fin 3)) ∈ attain := ⟨{1}, by ext u; simp, by
    ext x; simp [ext, R0]⟩
  have hall : (Set.univ : Set (Fin 3)) ∈ attain := ⟨Set.univ, by ext u; simp, by
    ext x; fin_cases x <;> simp [ext, R0]⟩
  rw [h] at h2 hall
  have h02 : ({0, 2} : Set (Fin 3)) ∈ hitting 𝒜 U := by
    refine ⟨fun x _ => hall.1 (Set.mem_univ x), fun A hA => ?_⟩
    obtain ⟨a, ha, ha2⟩ := h2.2 A hA
    exact ⟨a, ha, by simp at ha2; simp [ha2]⟩
  rw [← h] at h02
  obtain ⟨G, -, hG⟩ := h02
  have h0 : (0 : Fin 3) ∈ ext R0 G := by rw [hG]; simp
  obtain ⟨m, hm, hx⟩ := h0
  have hm0 : m = 0 := by
    fin_cases m
    · rfl
    · simp [R0] at hx
  subst hm0
  have h1 : (1 : Fin 3) ∈ ext R0 G := ⟨0, hm, by simp [R0]⟩
  rw [hG] at h1
  simp at h1

end NotHitting

/-! ## 5. Sufficiency ↔ Resolves is not definitional: it needs an inhabited answer type -/
theorem resolves_without_decoder :
    Resolves (Set.univ : Set Empty) (fun _ => ()) (fun e : Empty => (e.elim : Empty)) ∧
      ¬ ∃ q' : Unit → Empty, SuffOn (Set.univ : Set Empty) (fun e : Empty => (e.elim : Empty))
        (fun _ => ()) q' :=
  ⟨fun m => m.elim, fun ⟨q', _⟩ => (q' ()).elim⟩

end B1B91C1

#print axioms B1B91.ext_factor_iff
#print axioms B1B91.descend_apply
#print axioms B1B91.ext_descent_iff
#print axioms B1B91.beckChevalley_iff_amalg
#print axioms B1B91.hitting_interval_iff

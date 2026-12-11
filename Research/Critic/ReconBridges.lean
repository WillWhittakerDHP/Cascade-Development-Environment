import Mathlib
import Cascade.Assembly
import Research.B026.Recon
import Research.B026.Factor
import Research.B026.AnswerPreservation
import Research.Critic.LocalHull

/-!
# Bridges for the extraction/reconstruction account (B026 critic-1)

* `Research.B002Check.image_eq_join_iff`: B002's statement, elaborated in B002's own naming
  context (`namespace Research.B002`-style, `open Cascade.Assembly`, `variable {M X Y I : Type}`),
  is proved by `Research.B026.Recon.Assembly.image_eq_join_iff'`.
* `RR18.LocalHull.inter_hull_eq_R`: `Γ ∩ H u D = R Γ proj (E proj D)` (any carrier, any windows);
  `relLocal_iff_recovery`: window-local presentability of `C` on `Γ` is recovery of `C ∩ Γ`.
* `AnswerPreservation.E/R` are definitionally `Recon.E/R`.
* `Compact.extend_finite`, `realized_canon_univ_finite`, `glue_iff_jd_finite`: with finite value
  types, on all finite windows of an ARBITRARY type `Q` (no countability), every pairwise
  compatible family is realized in the full product by its canonical candidate, so gluing is
  the join dependency (Tychonoff).
-/

set_option autoImplicit false

namespace Research.B002Check

open Cascade.Assembly

variable {M X Y I : Type}

theorem image_eq_join_iff {Γ : Set M} (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y) :
    (fun m => (S.ins m, S.out m)) '' Γ = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) ↔
      Amalg S ∧ S.ins '' Γ = {x | x ∈ Γ₁ ∧ ∃ y ∈ Γ₂, S.ι x = S.κ y} ∧
        S.out '' Γ = {y | y ∈ Γ₂ ∧ ∃ x ∈ Γ₁, S.ι x = S.κ y} :=
  Research.B026.Recon.Assembly.image_eq_join_iff' S Γ₁ Γ₂

end Research.B002Check

namespace RR18.LocalHull

variable {ι J : Type} {X : ι → Type}

/-- The local hull relative to a carrier is reconstruction after extraction. -/
theorem inter_hull_eq_R (u : J → Set ι) (Γ D : Set (∀ i, X i)) :
    Γ ∩ H u D = Research.B026.Recon.R Γ (fun j => proj (X := X) (u j))
      (Research.B026.Recon.E (fun j => proj (X := X) (u j)) D) := by
  ext x
  constructor
  · rintro ⟨hΓ, h⟩
    refine ⟨hΓ, fun j => ?_⟩
    obtain ⟨d, hd, hxd⟩ := h j
    exact ⟨d, hd, ((proj_eq_iff _ _ _).2 hxd).symm⟩
  · rintro ⟨hΓ, h⟩
    refine ⟨hΓ, fun j => ?_⟩
    obtain ⟨d, hd, e⟩ := h j
    exact ⟨d, hd, (proj_eq_iff _ _ _).1 e.symm⟩

/-- Window-local presentability on `Γ` is recovery `R (E A) = A` of `A = C ∩ Γ` with carrier `Γ`. -/
theorem relLocal_iff_recovery (u : J → Set ι) (Γ C : Set (∀ i, X i)) :
    (∃ P : J → (∀ i, X i) → Prop, (∀ j, ReadsOnly (u j) (P j)) ∧ ∀ x ∈ Γ, x ∈ C ↔ ∀ j, P j x) ↔
      Research.B026.Recon.R Γ (fun j => proj (X := X) (u j))
        (Research.B026.Recon.E (fun j => proj (X := X) (u j)) (C ∩ Γ)) = C ∩ Γ := by
  rw [relLocal_iff, inter_hull_eq_R]

end RR18.LocalHull

namespace Research.B026.Critic

theorem answerPreservation_E_eq {X ι : Type} {L : ι → Type} :
    @Research.B026.AnswerPreservation.E X ι L = @Research.B026.Recon.E X ι L := rfl

theorem answerPreservation_R_eq {X ι : Type} {L : ι → Type} :
    @Research.B026.AnswerPreservation.R X ι L = @Research.B026.Recon.R X ι L := rfl

namespace Compact

open Research.WindowGluing Research.B026.Factor Research.B026.Factor.CountableChain

variable {Q : Type} {V : Q → Type}

/-- **Compactness**: finite value types, all finite windows of any `Q`. -/
theorem extend_finite [∀ p, Finite (V p)] {e : ∀ F : Finset Q, Set (∀ p : W F, V p)}
    (hc : PairwiseCompatible W e) (K : Finset Q) (z : ∀ p : W K, V p) (hz : z ∈ e K) :
    ∃ g : ∀ p, V p, (∀ F, res (W F) g ∈ e F) ∧ res (W K) g = z := by
  classical
  have hne : ∀ p, Nonempty (V p) := fun p => by
    obtain ⟨y, -, -⟩ := ext_mem hc (Finset.subset_union_left : K ⊆ K ∪ {p}) hz
    exact ⟨y ⟨p, by simp [W]⟩⟩
  letI : ∀ p, TopologicalSpace (V p) := fun _ => ⊥
  haveI : ∀ p, DiscreteTopology (V p) := fun _ => ⟨rfl⟩
  haveI : ∀ p, CompactSpace (V p) := fun _ => Finite.compactSpace
  have hcont : ∀ F : Finset Q, Continuous (res (V := V) (W F)) :=
    fun F => continuous_pi fun p => continuous_apply _
  have hK : IsCompact (res (V := V) (W K) ⁻¹' {z}) :=
    ((isClosed_discrete ({z} : Set (∀ p : W K, V p))).preimage (hcont K)).isCompact
  obtain ⟨g, hgK, hg⟩ := hK.inter_iInter_nonempty
    (fun F : Finset Q => res (V := V) (W F) ⁻¹' e F)
    (fun F => (isClosed_discrete (e F)).preimage (hcont F)) (by
      intro u
      obtain ⟨y, hy, hyz⟩ := ext_mem hc (Finset.subset_union_left : K ⊆ K ∪ u.sup id) hz
      let g : ∀ p, V p := fun p =>
        if h : p ∈ K ∪ u.sup id then y ⟨p, h⟩ else Classical.choice (hne p)
      have hgy : ∀ p (h : p ∈ K ∪ u.sup id), g p = y ⟨p, h⟩ := fun p h => dif_pos h
      refine ⟨g, ?_, ?_⟩
      · show res (W K) g = z
        funext ⟨p, hp⟩
        exact (hgy p (Finset.subset_union_left hp)).trans (hyz p hp)
      · simp only [Set.mem_iInter]
        intro F hF
        have hFF : F ⊆ K ∪ u.sup id := fun q hq =>
          Finset.mem_union_right _ (Finset.mem_sup.2 ⟨F, hF, hq⟩)
        obtain ⟨w, hw, hwy⟩ := sub_mem hc hFF hy
        have : res (W F) g = w := by
          funext ⟨p, hp⟩
          exact (hgy p (hFF hp)).trans (hwy p hp).symm
        show res (W F) g ∈ e F
        rw [this]; exact hw)
  exact ⟨g, fun F => Set.mem_iInter.1 hg F, hgK⟩

theorem realized_canon_univ_finite [∀ p, Finite (V p)] (e : ∀ F : Finset Q, Set (∀ p : W F, V p))
    (hc : PairwiseCompatible W e) : Realized Set.univ W e (canon Set.univ W e) := by
  refine ⟨Set.subset_univ _, fun K => Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact hs.2 K
  · intro z hz
    obtain ⟨g, hg, hgz⟩ := extend_finite hc K z hz
    exact ⟨g, ⟨trivial, hg⟩, hgz⟩

theorem free_finite [∀ p, Finite (V p)] (S : Set (∀ p, V p)) : FreeRealization S (W (Q := Q)) :=
  fun e _ hc => ⟨_, realized_canon_univ_finite e hc⟩

/-- **Finite value types: gluing is the join dependency on all finite windows of any type.** -/
theorem glue_iff_jd_finite [∀ p, Finite (V p)] (S : Set (∀ p, V p)) :
    Glue S (W (Q := Q)) ↔ JD S W := by
  classical
  rw [glue_iff_jd_and_free W_cover]
  exact ⟨fun h => h.1, fun h => ⟨h, free_finite S⟩⟩

/-- Instance: Boolean values on the uncountable `ℝ` (contrast `Uncountable.real_univ_not_glue`). -/
theorem real_bool_univ_glue : Glue (V := fun _ : ℝ => Bool) Set.univ W :=
  (glue_iff_jd_finite Set.univ).2 fun g _ => ⟨g, trivial, fun _ _ => rfl⟩

end Compact

end Research.B026.Critic

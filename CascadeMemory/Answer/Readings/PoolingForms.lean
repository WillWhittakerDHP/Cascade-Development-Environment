import Cascade.Sufficiency
import Cascade.Observation
import CascadeMemory.Answer.Readings.Pooling
import CascadeMemory.Family.Expansion.ConsequentialRefinement

open Cascade.Sufficiency.PointDetermination (ext)
open Cascade.Family.Expansion.Refinement (resolves_pair_iff_kernel)
open Cascade.Observation (Resolves)


/-!
# Quantifier forms under pooling, and when a coarsest retained description exists

A description `r` kept together with `ι` supports a correction `L` when the pair `(ι, r)` resolves `L`
(`Cascade.Observation.Resolves`).

1. *Pooled versus robust.*  For a conclusion `Φ` about evidence, "robust" is `∀ r ∈ A, Φ (J r)` and
   "pooled" is `Φ (ext J A)`.  Per-case (∀) forms: equal.  Existential forms: pooled is weaker, if some reading is
   admitted (`exists_pool_iff`).  Pairwise forms: pooled is stronger.  Common-witness forms
   `∃ v, ∀ x, φ v x` (location by a single valve): pooled is stronger (`robust_of_located_pool`,
   `two_valve_robust_not_pooled`), and under unique location and nonempty evidence the form *is* pairwise
   (`located_iff_pairwise`, and for a pool `located_pool_iff_cross`).
2. *Coarsest retained description.*  A coarsest description supporting the correction exists iff
   the identification already resolves the corrected answers or is constant on the family (`exists_coarsest_iff`).
   `three_state_no_coarsest` has none, with one merged pair separated by `L` and one further state.
-/

namespace Cascade.Answer.Readings.Pooling.Located

variable {R S V : Type}


/-! ## 1. Common-witness (location) forms -/

/-- Location by one valve: some `v` locates every case. -/
def LocatedBy (loc : V → S → Prop) (J : Set S) : Prop := ∃ v, ∀ x ∈ J, loc v x

theorem robust_of_located_pool {A : Set R} {J : R → Set S} {loc : V → S → Prop}
    (h : LocatedBy loc (ext J A)) : ∀ r ∈ A, LocatedBy loc (J r) := by
  obtain ⟨v, hv⟩ := h
  exact fun r hr => ⟨v, (unary_pool_iff A J (loc v)).1 hv r hr⟩

theorem two_valve_robust_not_pooled :
    let J : Bool → Set Bool := fun r => {r}
    let loc : Bool → Bool → Prop := fun v x => x = v
    (∀ r ∈ (Set.univ : Set Bool), LocatedBy loc (J r)) ∧ ¬ LocatedBy loc (ext J Set.univ) := by
  intro J loc
  refine ⟨fun r _ => ⟨r, fun x hx => hx⟩, fun ⟨v, hv⟩ => ?_⟩
  have h0 : false = v := hv false ⟨false, trivial, rfl⟩
  have h1 : true = v := hv true ⟨true, trivial, rfl⟩
  exact absurd (h0.trans h1.symm) (by decide)

theorem located_iff_pairwise (f : S → V) {J : Set S} (hJ : J.Nonempty) :
    LocatedBy (fun v x => f x = v) J ↔ ∀ x ∈ J, ∀ y ∈ J, f x = f y := by
  constructor
  · rintro ⟨v, hv⟩ x hx y hy; exact (hv x hx).trans (hv y hy).symm
  · intro h
    obtain ⟨x₀, hx₀⟩ := hJ
    exact ⟨f x₀, fun x hx => h x hx x₀ hx₀⟩

theorem located_pool_iff_cross (A : Set R) (J : R → Set S) (f : S → V)
    (hne : (ext J A).Nonempty) :
    LocatedBy (fun v x => f x = v) (ext J A) ↔
      ∀ r ∈ A, ∀ t ∈ A, ∀ x ∈ J r, ∀ y ∈ J t, f x = f y :=
  (located_iff_pairwise f hne).trans (pairwise_pool_iff A J _)

/-! ## 2. When a coarsest retained description exists -/

section Coarsest

variable {Ω T Y : Type}

/-- `r` is a coarsest supporting description: it supports, and every supporting description
(valued in any type in `Type`) refines it on `Γ`. -/
def Coarsest {D : Type} (Γ : Set Ω) (ι : Ω → T) (r : Ω → D) (L : Ω → Y) : Prop :=
  Resolves Γ (fun σ => (ι σ, r σ)) L ∧
    ∀ (D' : Type) (r' : Ω → D'), Resolves Γ (fun σ => (ι σ, r' σ)) L →
      ∀ σ ∈ Γ, ∀ σ' ∈ Γ, r' σ = r' σ' → r σ = r σ'

theorem exists_coarsest_iff (Γ : Set Ω) (ι : Ω → T) (L : Ω → Y) :
    (∃ (D : Type) (r : Ω → D), Coarsest Γ ι r L) ↔
      Resolves Γ ι L ∨ ∀ σ ∈ Γ, ∀ σ' ∈ Γ, ι σ = ι σ' := by
  classical
  constructor
  · rintro ⟨D, r, hsup, hco⟩
    by_contra hcon
    push_neg at hcon
    obtain ⟨hns, σa, hσa, σb, hσb, hab⟩ := hcon
    -- a fibre on which `L` varies
    have : ∃ σ₀ ∈ Γ, ∃ σ₁ ∈ Γ, ι σ₀ = ι σ₁ ∧ L σ₀ ≠ L σ₁ := by
      unfold Resolves at hns; push_neg at hns
      obtain ⟨σ₀, h₀, σ₁, h₁, he, hne⟩ := hns
      exact ⟨σ₀, h₀, σ₁, h₁, he, hne⟩
    obtain ⟨σ₀, h₀, σ₁, h₁, he, hne⟩ := this
    -- a state outside that fibre
    have : ∃ τ ∈ Γ, ι τ ≠ ι σ₀ := by
      by_cases h : ι σa = ι σ₀
      · exact ⟨σb, hσb, fun h' => hab (h.trans h'.symm)⟩
      · exact ⟨σa, hσa, h⟩
    obtain ⟨τ, hτ, hτne⟩ := this
    have hτ0 : τ ≠ σ₀ := fun h => hτne (h ▸ rfl)
    have hτ1 : τ ≠ σ₁ := fun h => hτne (h ▸ he.symm)
    -- two supporting descriptions: `τ` joins the class of `σ₀`, or of `σ₁`
    let mk : Ω → Ω → Option T × Y := fun σc σ =>
      if σ = τ then (none, L σc) else if ι σ = ι σ₀ then (none, L σ) else (some (ι σ), L σ)
    have supp : ∀ σc, Resolves Γ (fun σ => (ι σ, mk σc σ)) L := by
      intro σc
      refine resolves_pair_iff_kernel.2 fun σ hσ σ' hσ' hι hr => ?_
      simp only [mk] at hr
      by_cases e : σ = τ <;> by_cases e' : σ' = τ
      · subst e; subst e'; rfl
      · subst e
        rw [if_pos rfl, if_neg e'] at hr
        by_cases f' : ι σ' = ι σ₀
        · exact absurd (hι.trans f') hτne
        · rw [if_neg f'] at hr; exact absurd (congrArg Prod.fst hr) (by simp)
      · subst e'
        rw [if_pos rfl, if_neg e] at hr
        by_cases f : ι σ = ι σ₀
        · exact absurd (hι.symm.trans f) hτne
        · rw [if_neg f] at hr; exact absurd (congrArg Prod.fst hr) (by simp)
      · rw [if_neg e, if_neg e'] at hr
        by_cases f : ι σ = ι σ₀ <;> by_cases f' : ι σ' = ι σ₀
        · rw [if_pos f, if_pos f'] at hr; exact congrArg Prod.snd hr
        · rw [if_pos f, if_neg f'] at hr; exact absurd (congrArg Prod.fst hr) (by simp)
        · rw [if_neg f, if_pos f'] at hr; exact absurd (congrArg Prod.fst hr) (by simp)
        · rw [if_neg f, if_neg f'] at hr; exact congrArg Prod.snd hr
    have e0 : r τ = r σ₀ := hco _ (mk σ₀) (supp σ₀) τ hτ σ₀ h₀ (by
      simp [mk, Ne.symm hτ0])
    have e1 : r τ = r σ₁ := hco _ (mk σ₁) (supp σ₁) τ hτ σ₁ h₁ (by
      simp [mk, Ne.symm hτ1, he.symm])
    exact hne (resolves_pair_iff_kernel.1 hsup σ₀ h₀ σ₁ h₁ he (e0.symm.trans e1))
  · rintro (hres | hconst)
    · refine ⟨Unit, fun _ => (), resolves_pair_iff_kernel.2 fun σ hσ σ' hσ' hι _ =>
        hres σ hσ σ' hσ' hι, fun _ _ _ _ _ _ _ _ => rfl⟩
    · refine ⟨Y, L, resolves_pair_iff_kernel.2 fun _ _ _ _ _ hr => hr, ?_⟩
      intro D' r' hs σ hσ σ' hσ' hr'
      exact resolves_pair_iff_kernel.1 hs σ hσ σ' hσ' (hconst σ hσ σ' hσ') hr'

theorem three_state_no_coarsest :
    let ι : Fin 3 → ℕ := fun i => if i.val < 2 then 0 else 1
    let L : Fin 3 → ℕ := fun i => if i.val = 1 then 1 else 0
    ¬ ∃ (D : Type) (r : Fin 3 → D), Coarsest Set.univ ι r L := by
  intro ι L h
  rcases (exists_coarsest_iff Set.univ ι L).1 h with hs | hc
  · exact absurd (hs 0 trivial 1 trivial (by decide)) (by decide)
  · exact absurd (hc 0 trivial 2 trivial) (by decide)

end Coarsest

end Cascade.Answer.Readings.Pooling.Located

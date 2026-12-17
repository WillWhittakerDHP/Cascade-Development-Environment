import Cascade.Sufficiency
import Cascade.Observation
import Research.B022.Readings
import Research.B022.Correction

open CascadeResearch.Wholes (pool)
open B003.Refinement (resolves_pair_iff_kernel)
open Cascade.Observation (Resolves)


/-!
# Quantifier forms under pooling, and when a coarsest retained description exists

Review witnesses for yhe47h94 / dck7fe3z / p627qttr (B022, critic-2).  Definitions `pool` and
supporting a correction (the pair `(ι, r)` resolves `L`) are those of Research/B022/{Readings,Correction}.lean;
stability of a readout is the release's `Cascade.Observation.Resolves`.

1. *Pooled versus robust.*  For a conclusion `Φ` about evidence, "robust" is `∀ r ∈ A, Φ (J r)` and
   "pooled" is `Φ (pool A J)`.  Per-case (∀) forms: equal.  Existential forms: pooled is weaker.
   Pairwise forms: pooled is stronger.  Common-witness forms `∃ v, ∀ x, φ v x` (location by a single
   valve): pooled is stronger, and under unique location the form *is* pairwise.
2. *Coarsest retained description.*  A coarsest description supporting the correction exists iff
   the identification already resolves the corrected answers or is constant on the family.
3. *Shared numbering.*  When the whole domain is declared once for every supplier, a question
   asked within one supplier that quantifies over the declared wholes separates
   "one whole" from "two wholes under one number".
-/

namespace CascadeResearch.B022Critic2

variable {R S V : Type}


/-! ## 1. Common-witness (location) forms -/

/-- Location by one valve: some `v` locates every case. -/
def LocatedBy (loc : V → S → Prop) (J : Set S) : Prop := ∃ v, ∀ x ∈ J, loc v x

/-- Pooled location needs one valve working for every admitted reading (uniform witness). -/
theorem located_pool_iff (A : Set R) (J : R → Set S) (loc : V → S → Prop) :
    LocatedBy loc (pool A J) ↔ ∃ v, ∀ r ∈ A, ∀ x ∈ J r, loc v x := by
  constructor
  · rintro ⟨v, hv⟩; exact ⟨v, fun r hr x hx => hv x ⟨r, hr, hx⟩⟩
  · rintro ⟨v, hv⟩; exact ⟨v, fun x ⟨r, hr, hx⟩ => hv r hr x hx⟩

/-- Pooled location implies robust location (each reading located). -/
theorem robust_of_located_pool {A : Set R} {J : R → Set S} {loc : V → S → Prop}
    (h : LocatedBy loc (pool A J)) : ∀ r ∈ A, LocatedBy loc (J r) := by
  obtain ⟨v, hv⟩ := (located_pool_iff A J loc).1 h
  exact fun r hr => ⟨v, hv r hr⟩

/-- The two-valve pattern: each admitted reading is located (by a different valve), the pool is
not.  So location-by-some-valve is *not* pool-invariant: pooling is strictly stronger than
robustness, as for pairwise conclusions. -/
theorem two_valve_robust_not_pooled :
    let J : Bool → Set Bool := fun r => {r}
    let loc : Bool → Bool → Prop := fun v x => x = v
    (∀ r ∈ (Set.univ : Set Bool), LocatedBy loc (J r)) ∧ ¬ LocatedBy loc (pool Set.univ J) := by
  intro J loc
  refine ⟨fun r _ => ⟨r, fun x hx => hx⟩, fun ⟨v, hv⟩ => ?_⟩
  have h0 : false = v := hv false ⟨false, trivial, rfl⟩
  have h1 : true = v := hv true ⟨true, trivial, rfl⟩
  exact absurd (h0.trans h1.symm) (by decide)

/-- Under unique location (`loc v x ↔ f x = v`) and nonempty evidence, location by one valve is a
pairwise conclusion: all cases co-located. -/
theorem located_iff_pairwise (f : S → V) {J : Set S} (hJ : J.Nonempty) :
    LocatedBy (fun v x => f x = v) J ↔ ∀ x ∈ J, ∀ y ∈ J, f x = f y := by
  constructor
  · rintro ⟨v, hv⟩ x hx y hy; exact (hv x hx).trans (hv y hy).symm
  · intro h
    obtain ⟨x₀, hx₀⟩ := hJ
    exact ⟨f x₀, fun x hx => h x hx x₀ hx₀⟩

/-- Hence pooled location (nonempty pool) is co-location across every *cross* pair of readings. -/
theorem located_pool_iff_cross (A : Set R) (J : R → Set S) (f : S → V)
    (hne : (pool A J).Nonempty) :
    LocatedBy (fun v x => f x = v) (pool A J) ↔
      ∀ r ∈ A, ∀ t ∈ A, ∀ x ∈ J r, ∀ y ∈ J t, f x = f y := by
  rw [located_iff_pairwise f hne]
  constructor
  · intro h r hr t ht x hx y hy; exact h x ⟨r, hr, hx⟩ y ⟨t, ht, hy⟩
  · rintro h x ⟨r, hr, hx⟩ y ⟨t, ht, hy⟩; exact h r hr t ht x hx y hy


/-- Existential forms go the other way: robust nonemptiness gives pooled nonemptiness
(for nonempty `A`), and the converse fails. -/
theorem exists_pool_of_robust {A : Set R} {J : R → Set S} (hA : A.Nonempty)
    (h : ∀ r ∈ A, (J r).Nonempty) : (pool A J).Nonempty := by
  obtain ⟨r, hr⟩ := hA
  obtain ⟨x, hx⟩ := h r hr
  exact ⟨x, r, hr, hx⟩

/-! ## 2. When a coarsest retained description exists -/

section Coarsest

variable {Ω T Y : Type}

/-- `r` is a coarsest supporting description: it supports, and every supporting description
(valued in any type in `Type`) refines it on `Γ`. -/
def Coarsest {D : Type} (Γ : Set Ω) (ι : Ω → T) (r : Ω → D) (L : Ω → Y) : Prop :=
  Resolves Γ (fun σ => (ι σ, r σ)) L ∧
    ∀ (D' : Type) (r' : Ω → D'), Resolves Γ (fun σ => (ι σ, r' σ)) L →
      ∀ σ ∈ Γ, ∀ σ' ∈ Γ, r' σ = r' σ' → r σ = r σ'

/-- **Exact criterion.**  A coarsest supporting description exists iff the identification already
resolves the corrected answers on `Γ`, or it is constant on `Γ`. -/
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

/-- A three-state instance: one merged pair separated by `L`, one further state.  No coarsest
supporting description, although only one fibre needs separating (no crossed fibres needed). -/
theorem three_state_no_coarsest :
    let ι : Fin 3 → ℕ := fun i => if i.val < 2 then 0 else 1
    let L : Fin 3 → ℕ := fun i => if i.val = 1 then 1 else 0
    ¬ ∃ (D : Type) (r : Fin 3 → D), Coarsest Set.univ ι r L := by
  intro ι L h
  rcases (exists_coarsest_iff Set.univ ι L).1 h with hs | hc
  · exact absurd (hs 0 trivial 1 trivial (by decide)) (by decide)
  · exact absurd (hc 0 trivial 2 trivial) (by decide)

end Coarsest

/-! ## 3. Shared numbering: a within-supplier question that quantifies over declared wholes -/

/-- Within supplier 1: every declared whole has a member. -/
def AllInhabited {M W : Type} (I : M → W → Prop) : Prop := ∀ w, ∃ m, I m w

/-- Reading "one whole": one declared whole; supplier 1 reports member `0` in it.
Reading "two wholes": two declared wholes (the second is supplier 2's), supplier 1 reports
member `0` in whole `0` and nothing about whole `1`.  Supplier 1's own incidence answers
"every declared whole is inhabited" differently under the two readings. -/
theorem shared_declaration_separates :
    let I₁one : Fin 2 → Fin 1 → Prop := fun m _ => m = 0
    let I₁two : Fin 2 → Fin 2 → Prop := fun m w => m = 0 ∧ w = 0
    AllInhabited I₁one ∧ ¬ AllInhabited I₁two := by
  intro I₁one I₁two
  refine ⟨fun _ => ⟨0, rfl⟩, fun h => ?_⟩
  obtain ⟨m, -, hw⟩ := h 1
  exact absurd hw (by decide)

end CascadeResearch.B022Critic2

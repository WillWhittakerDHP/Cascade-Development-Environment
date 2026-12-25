import CascadeMemory.Choice.Describability.AgreeSets
import CascadeMemory.Choice.Describability.Obstructions
import CascadeMemory.Choice.Transversal.Compactness

/-!
# How many readings make bounded settleability describable

Obstructions describe a family of sufficient menus only when it contains every sufficient menu.  With a
response available, `n` readings settle with every sufficient menu once the tests give at most `n + 1`
joint profiles on `Γ`, so bounded settleability is then describable.  For `n ≥ 2` the
limit `n + 1` cannot be raised, even for Boolean tests: with all of them, for naming the situation among at
most `2 ^ n`, the menus settling within `n` readings are describable exactly when there are at most `n + 1`
situations.
-/

set_option autoImplicit false

namespace Cascade.Choice.Describability

open Transversal Settling _root_.Inquiry.Resolution Inquiry.Issues.MentionSome

variable {X Y ι O : Type}

theorem obsDescribable_iff_eq_sufficient {I : Issue X} (hI : IsLowerSet I) {t : ι → X → O} {Γ : Set X}
    {F : Set (Set ι)} (hF : F ⊆ {J | Sufficient I t J Γ}) :
    ObsDescribable I t Γ F ↔ F = {J | Sufficient I t J Γ} := by
  constructor
  · rintro ⟨E, hE, h⟩
    refine hF.antisymm fun J hJ => (h J).2 fun S hS => ?_
    exact (sufficient_iff_hits hI).1 hJ S (hE S hS).1 (hE S hS).2.1 (hE S hS).2.2
  · rintro rfl
    refine ⟨{S | S ⊆ Γ ∧ S.Nonempty ∧ S ∉ I}, fun _ h => h, fun J => ?_⟩
    rw [Set.mem_setOf_eq, sufficient_iff_hits hI]
    exact ⟨fun h S hS => h S hS.1 hS.2.1 hS.2.2, fun h S h1 h2 h3 => h S ⟨h1, h2, h3⟩⟩

theorem sufficient_of_settleable {R : X → Y → Prop} {t : ι → X → O} {J : Set ι} {n : ℕ} {Γ : Set X}
    (h : Settleable R t J n Γ) : Sufficient (mentionSome R) t J Γ :=
  (Compactness.locallyCertified_of_settleable R t J n Γ h).sufficient (mentionSome_down R)

theorem settleable_of_profiles_le [Nonempty Y] {R : X → Y → Prop} {t : ι → X → O} {J : Set ι} {n : ℕ}
    {Γ : Set X} (hc : ((fun x i => t i x) '' Γ).encard ≤ n + 1)
    (hJ : Sufficient (mentionSome R) t J Γ) : Settleable R t J n Γ := by
  induction n generalizing Γ with
  | zero =>
    rw [settleable_zero_iff]
    by_contra hΓ
    obtain ⟨i, -, x, hx, y, hy, hne⟩ := (sufficient_iff_hits (mentionSome_down R)).1 hJ Γ subset_rfl
      (Set.nonempty_iff_ne_empty.2 fun h => hΓ (h ▸ ⟨Classical.arbitrary Y, by simp⟩)) hΓ
    have h1 := Set.encard_le_one_iff_subsingleton.1 (by simpa using hc)
    exact hne (congrFun (h1 (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)) i)
  | succ n ih =>
    rw [settleable_succ_iff]
    refine or_iff_not_imp_left.2 fun hΓ => ?_
    obtain ⟨i, hi, x, hx, y, hy, hne⟩ := (sufficient_iff_hits (mentionSome_down R)).1 hJ Γ subset_rfl
      (Set.nonempty_iff_ne_empty.2 fun h => hΓ (h ▸ ⟨Classical.arbitrary Y, by simp⟩)) hΓ
    refine ⟨i, hi, fun o => ih ?_ fun z hz =>
      mentionSome_down R (jointCell t J Γ z) _ (fun w hw => ⟨hw.1.1, hw.2⟩) (hJ z hz.1)⟩
    obtain ⟨z, hz, hzo⟩ : ∃ z ∈ Γ, t i z ≠ o := by
      by_contra h; push Not at h; exact hne ((h x hx).trans (h y hy).symm)
    have hss : (fun x i => t i x) '' cell t Γ i o ⊂ (fun x i => t i x) '' Γ := by
      refine (Set.ssubset_iff_of_subset (Set.image_mono (Set.sep_subset ..))).2 ⟨_, ⟨z, hz, rfl⟩, ?_⟩
      rintro ⟨w, hw, he⟩
      exact hzo ((congrFun he i).symm.trans hw.2)
    have hfin : ((fun x i => t i x) '' Γ).Finite :=
      Set.finite_of_encard_le_coe (k := n + 1 + 1) (by exact_mod_cast hc)
    have := (hfin.subset hss.subset).encard_lt_encard hss
    exact ENat.lt_add_one_iff (by simp) |>.1 (this.trans_le (by exact_mod_cast hc))

theorem obsDescribable_of_profiles_le [Nonempty Y] {R : X → Y → Prop} {t : ι → X → O} {n : ℕ} {Γ : Set X}
    (hc : ((fun x i => t i x) '' Γ).encard ≤ n + 1) :
    ObsDescribable (mentionSome R) t Γ {J | Settleable R t J n Γ} :=
  (obsDescribable_iff_eq_sufficient (mentionSome_down R) fun _ => sufficient_of_settleable).2
    (Set.ext fun _ => ⟨sufficient_of_settleable, settleable_of_profiles_le hc⟩)

section AllBoolean

theorem settleable_allBool [Nonempty X] {n : ℕ} {S : Finset X} (h : S.card ≤ 2 ^ n) :
    Settleable Eq (fun (p : X → Bool) x => p x) Set.univ n (S : Set X) := by
  classical
  induction n generalizing S with
  | zero =>
    rw [settleable_zero_iff]
    obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.1 (by simpa using h)
    exact ⟨a, fun x hx => Finset.mem_singleton.1 (ha hx)⟩
  | succ n ih =>
    obtain ⟨A, hA, hc⟩ := Finset.exists_subset_card_eq (Nat.div_le_self S.card 2)
    refine (settleable_succ_iff ..).2 (.inr ⟨fun x => decide (x ∈ A), trivial, fun o => ?_⟩)
    have h1 : A.card ≤ 2 ^ n := by omega
    have h2 : (S \ A).card ≤ 2 ^ n := by rw [Finset.card_sdiff_of_subset hA]; omega
    cases o
    · exact settleable_mono _ _ subset_rfl le_rfl (fun x hx => by simpa [cell] using hx) (ih h2)
    · exact settleable_mono _ _ subset_rfl le_rfl (fun x hx => by simpa using hx.2) (ih h1)

open Classical in
theorem not_settleable_indicators {n : ℕ} {S : Finset X} (h : n + 1 < S.card) :
    ¬ Settleable Eq (fun (p : X → Bool) x => p x) (Set.range fun a x => decide (x = a)) n (S : Set X) := by
  have key : ∀ T : Finset X, 1 < T.card → (T : Set X) ∉ mentionSome (Eq : X → X → Prop) := by
    rintro T hT ⟨y, hy⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hT
    exact hab ((hy a ha).trans (hy b hb).symm)
  induction n generalizing S with
  | zero => rw [settleable_zero_iff]; exact key S h
  | succ n ih =>
    rw [settleable_succ_iff]
    rintro (h0 | ⟨_, ⟨a, rfl⟩, h1⟩)
    · exact key S (by omega) h0
    · refine ih (S := S.erase a) (by have := Finset.pred_card_le_card_erase (s := S) (a := a); omega)
        (settleable_mono _ _ subset_rfl le_rfl (fun x hx => ?_) (h1 «false»))
      simpa [cell, and_comm] using hx

theorem describable_allBool_iff [Fintype X] [Nonempty X] {n : ℕ} (h : Fintype.card X ≤ 2 ^ n) :
    Describable (fun (p : X → Bool) x => p x) Set.univ
        {M | Settleable Eq (fun (p : X → Bool) x => p x) M n Set.univ} ↔ Fintype.card X ≤ n + 1 := by
  classical
  constructor
  · intro hD
    by_contra hlt
    have hall := settleable_allBool (S := Finset.univ) (n := n) h
    have hind := not_settleable_indicators (S := Finset.univ) (n := n) (not_le.1 hlt)
    rw [Finset.coe_univ] at hall hind
    refine hind (Describable.mem_of_breaks hD hall ?_)
    rintro S - p - ⟨x, hx, y, hy, hne⟩
    exact ⟨_, ⟨x, rfl⟩, x, hx, y, hy, by simp [show y ≠ x from fun e => hne (e ▸ rfl)]⟩
  · intro hn
    refine describable_of_obsDescribable (obsDescribable_of_profiles_le ?_)
    refine (Set.encard_image_le _ _).trans ?_
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
    exact_mod_cast hn

end AllBoolean

end Cascade.Choice.Describability

import CascadeMemory.MinimalFailure.Fit.Basic

/-!
# When a minimal failure is as large as the witness sizes allow

Give each of finitely many hypotheses a witness size.  A minimal failure has at most as many rounds as these add up to.
It has that many exactly when every hypothesis fails and the rounds split into blocks, one of the full witness size for
each hypothesis, such that deleting any round of its own block rescues the hypothesis (`minFail_card_eq_sum_iff`).

The parameters that rescue a hypothesis from its critical rounds are distinct and lie in the constraint of every
non-critical round (`exists_injective_rescue`).  So the sum is not attained when some one hypothesis is left fewer
parameters than its witness size by every round and another hypothesis has positive witness size
(`exists_le_encard_of_card_eq_sum`).
-/

set_option autoImplicit false

namespace Cascade.MinimalFailure

open Finset

variable {ι P X : Type*} [DecidableEq ι] {C : P → ι → Set X} {S : Finset ι}

theorem exists_injective_rescue (p : P) (S : Finset ι) :
    ∃ f : {r // r ∈ crit C p S} → X, f.Injective ∧ ∀ a, ∀ i ∈ S, i ≠ a.1 → f a ∈ C p i := by
  choose f hf using fun a : {r // r ∈ crit C p S} => (mem_crit.1 a.2).2.2
  refine ⟨f, fun a b hab => by_contra fun hne => (mem_crit.1 a.2).2.1 ⟨f a, fun i hi => ?_⟩,
    fun a i hi hia => hf a i (mem_erase.2 ⟨hia, hi⟩)⟩
  by_cases hia : i = a.1
  · rw [hab]
    exact hf b i (mem_erase.2 ⟨fun hib => hne (Subtype.ext (hia.symm.trans hib)), hi⟩)
  · exact hf a i (mem_erase.2 ⟨hia, hi⟩)

theorem crit_card_le_encard {p : P} {t : ι} (ht : t ∈ S) (htc : t ∉ crit C p S) :
    ((crit C p S).card : ℕ∞) ≤ (C p t).encard := by
  obtain ⟨f, hf, h⟩ := exists_injective_rescue (C := C) p S
  calc ((crit C p S).card : ℕ∞) = (Set.range f).encard := by
        rw [← Set.image_univ, hf.encard_image, Set.encard_univ]; simp
    _ ≤ _ := Set.encard_le_encard (Set.range_subset_iff.2 fun a => h a t ht fun e => htc (e ▸ a.2))

theorem minFail_card_eq_sum_iff [Fintype P] {h : P → ℕ} (hH : ∀ p, HellyWitness C p (h p)) :
    MinFail C S ∧ S.card = ∑ p, h p ↔ (∀ p, ¬ PFits C p S) ∧ S = univ.biUnion (crit C · S) ∧
      Pairwise (fun p q => Disjoint (crit C p S) (crit C q S)) ∧ ∀ p, (crit C p S).card = h p := by
  classical
  constructor
  · rintro ⟨hS, hc⟩
    have hle p := crit_card_le_of_helly (hH p) S
    have hsum := le_antisymm (sum_le_sum fun p _ => hle p) (hc ▸ card_le_sum_crit hS)
    have hU : S = univ.biUnion (crit C · S) :=
      (subset_biUnion_crit hS).antisymm (biUnion_subset.2 fun p _ r hr => (mem_crit.1 hr).1)
    refine ⟨fun p hp => hS.1 ⟨p, hp⟩, hU, ?_, fun p => (sum_eq_sum_iff_of_le fun p _ => hle p).1 hsum p (mem_univ p)⟩
    intro p q hpq
    let U := (univ.erase p).biUnion (crit C · S)
    have hpU : S = crit C p S ∪ U := by
      conv_lhs => rw [hU, ← insert_erase (mem_univ p), biUnion_insert]
    have hUle : U.card ≤ ∑ q ∈ univ.erase p, (crit C q S).card := card_biUnion_le
    have hsp := add_sum_erase univ (fun q => (crit C q S).card) (mem_univ p)
    have hSc := congrArg card hpU
    have := card_union_eq_card_add_card.1 (le_antisymm (card_union_le (crit C p S) U) (by omega))
    exact this.mono_right (subset_biUnion_of_mem (crit C · S) (mem_erase.2 ⟨hpq.symm, mem_univ q⟩))
  · rintro ⟨hn, hU, hd, hc⟩
    refine ⟨⟨fun ⟨p, hp⟩ => hn p hp, fun r hr => ?_⟩, ?_⟩
    · obtain ⟨p, -, hp⟩ := mem_biUnion.1 (hU ▸ hr : r ∈ univ.biUnion (crit C · S))
      exact ⟨p, (mem_crit.1 hp).2.2⟩
    · calc S.card = _ := congrArg card hU
        _ = _ := (card_biUnion fun p _ q _ hpq => hd hpq).trans (sum_congr rfl fun p _ => hc p)

theorem exists_le_encard_of_card_eq_sum [Fintype P] {h : P → ℕ} (hH : ∀ p, HellyWitness C p (h p))
    (hS : MinFail C S) (hc : S.card = ∑ p, h p) {p q : P} (hpq : p ≠ q) (hq : 0 < h q) :
    ∃ t ∈ S, (h p : ℕ∞) ≤ (C p t).encard := by
  obtain ⟨-, -, hd, hcard⟩ := (minFail_card_eq_sum_iff hH).1 ⟨hS, hc⟩
  obtain ⟨t, ht⟩ := card_pos.1 (hcard q ▸ hq)
  have htS := (mem_crit.1 ht).1
  exact ⟨t, htS, hcard p ▸ crit_card_le_encard htS fun hp => disjoint_left.1 (hd hpq) hp ht⟩

end Cascade.MinimalFailure

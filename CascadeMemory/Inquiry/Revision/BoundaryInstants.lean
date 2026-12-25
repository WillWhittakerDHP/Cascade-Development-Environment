import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice

/-!
# How many answers a query about dates can have

Let `B` be a finite set of dates in a linear order.  A query about a date `t` that depends only on how `t` stands to
the dates of `B` (before, at or after each) has at most `2 |B| + 1` answers (`encard_range_le`).  In a nonempty dense
order without ends the query that reports the place of `t` attains this bound (`encard_range_place`).  If the query
depends only on which dates of `B` have been reached, the bound is `|B| + 1` (`encard_range_le_of_reached`), and it is
attained if the order is nonempty and has no least element (`encard_range_reached`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.BoundaryInstants

open Finset

variable {T A : Type*} [LinearOrder T] (B : Finset T)

private theorem encard_range_le_of_factors {f : T → A} {i : T → ℕ} {n : ℕ} (hi : ∀ t, i t ≤ n)
    (h : ∀ t t', t ≤ t' → i t = i t' → f t = f t') : (Set.range f).encard ≤ n + 1 := by
  have h' : f.FactorsThrough i := fun t t' e => (le_total t t').elim (h t t' · e) fun ht => (h t' t ht e.symm).symm
  rcases isEmpty_or_nonempty T with _ | ⟨⟨t₀⟩⟩
  · simp [Set.range_eq_empty]
  · calc _ ≤ (i.extend f (fun _ => f t₀) '' ↑(range (n + 1))).encard := Set.encard_le_encard <| by
          rintro _ ⟨t, rfl⟩
          exact ⟨i t, by simpa [Nat.lt_succ_iff] using hi t, h'.extend_apply _ t⟩
      _ ≤ _ := (Set.encard_image_le _ _).trans (by rw [Set.encard_coe_eq_coe_finsetCard, card_range]; rfl)

theorem encard_range_le {f : T → A}
    (hf : ∀ t t', (∀ b ∈ B, (t < b ↔ t' < b) ∧ (b < t ↔ b < t')) → f t = f t') :
    (Set.range f).encard ≤ 2 * #B + 1 := by
  refine (encard_range_le_of_factors (i := fun t => #{b ∈ B | b < t} + #{b ∈ B | b ≤ t}) (n := 2 * #B)
    (fun t => ?_) fun t t' ht e => hf t t' fun b hb => ?_).trans (by simp)
  · have := card_filter_le B (· < t); have := card_filter_le B (· ≤ t); lia
  · have h1 : {b ∈ B | b < t} ⊆ {b ∈ B | b < t'} := monotone_filter_right _ fun b _ h => h.trans_le ht
    have h2 : {b ∈ B | b ≤ t} ⊆ {b ∈ B | b ≤ t'} := monotone_filter_right _ fun b _ h => h.trans ht
    have := card_le_card h1
    have := card_le_card h2
    have := Finset.ext_iff.1 (eq_of_subset_of_card_le h1 (by lia)) b
    have := Finset.ext_iff.1 (eq_of_subset_of_card_le h2 (by lia)) b
    grind

theorem encard_range_le_of_reached {f : T → A} (hf : ∀ t t', (∀ b ∈ B, b ≤ t ↔ b ≤ t') → f t = f t') :
    (Set.range f).encard ≤ #B + 1 :=
  encard_range_le_of_factors (i := fun t => #{b ∈ B | b ≤ t}) (fun t => card_filter_le _ _) fun t t' ht e =>
    hf t t' fun b hb => by
      have := Finset.ext_iff.1 (eq_of_subset_of_card_le
        (monotone_filter_right B fun b _ (h : b ≤ t) => h.trans ht) e.ge) b
      grind

/-- The sets of dates reached: none, or those up to a date of `B`. -/
private def reached : Finset (Finset T) := insert ∅ (B.image fun b => {c ∈ B | c ≤ b})

private theorem card_reached : #(reached B) = #B + 1 := by
  rw [reached, card_insert_of_notMem, card_image_of_injOn]
  · intro b hb c hc e
    have h1 := Finset.ext_iff.1 e b
    have h2 := Finset.ext_iff.1 e c
    simp_all [le_antisymm_iff]
  · simp only [mem_image, not_exists, not_and]
    intro b hb e
    simpa [hb] using Finset.ext_iff.1 e b

theorem encard_range_reached [Nonempty T] [NoMinOrder T] :
    (Set.range fun t => {b ∈ B | b ≤ t}).encard = #B + 1 := by
  refine (encard_range_le_of_reached B fun t t' h => filter_congr h).antisymm ?_
  rw [← Nat.cast_one, ← Nat.cast_add, ← card_reached, ← Set.encard_coe_eq_coe_finsetCard]
  refine Set.encard_le_encard fun S hS => ?_
  simp only [reached, coe_insert, coe_image, Set.mem_insert_iff, Set.mem_image] at hS
  obtain rfl | ⟨b, -, rfl⟩ := hS
  · obtain ⟨m, hm⟩ := B.finite_toSet.bddBelow
    obtain ⟨t, ht⟩ := exists_lt m
    exact ⟨t, filter_eq_empty_iff.2 fun b hb => (ht.trans_le (hm hb)).not_ge⟩
  · exact ⟨b, rfl⟩

theorem encard_range_place [Nonempty T] [DenselyOrdered T] [NoMinOrder T] [NoMaxOrder T] :
    (Set.range fun t => (({b ∈ B | b < t} : Finset T), ({b ∈ B | b ≤ t} : Finset T))).encard = 2 * #B + 1 := by
  refine (encard_range_le B fun t t' h => Prod.ext (filter_congr fun b hb => (h b hb).2)
    (filter_congr fun b hb => by simpa using not_congr (h b hb).1)).antisymm ?_
  let gaps := (reached B).image fun S => (S, S)
  let dates := B.image fun b => (({c ∈ B | c < b} : Finset T), ({c ∈ B | c ≤ b} : Finset T))
  have hd : Disjoint gaps dates := by
    simp only [gaps, dates, disjoint_left, mem_image, not_exists, not_and]
    rintro _ ⟨S, -, rfl⟩ b hb e
    simp only [Prod.mk.injEq] at e
    simpa [hb] using Finset.ext_iff.1 (e.1.trans e.2.symm) b
  have hc : #(gaps ∪ dates) = 2 * #B + 1 := by
    rw [card_union_of_disjoint hd, card_image_of_injective _ fun S S' e => (Prod.ext_iff.1 e).1, card_reached,
      card_image_of_injOn]
    · lia
    · intro b hb c hc e
      have h1 := Finset.ext_iff.1 (Prod.ext_iff.1 e).2 b
      have h2 := Finset.ext_iff.1 (Prod.ext_iff.1 e).2 c
      simp_all [le_antisymm_iff]
  have : (2 * #B + 1 : ℕ∞) = ((gaps ∪ dates : Finset _) : Set (Finset T × Finset T)).encard := by
    rw [Set.encard_coe_eq_coe_finsetCard, hc]; norm_cast
  rw [this]
  refine Set.encard_le_encard fun p hp => ?_
  simp only [gaps, dates, coe_union, Set.mem_union, mem_coe, mem_image] at hp
  obtain ⟨S, hS, rfl⟩ | ⟨b, -, rfl⟩ := hp
  · have hS' : S ⊆ B ∧ ∀ x ∈ S, ∀ y ∈ B \ S, x < y := by
      simp only [reached, mem_insert, mem_image] at hS
      grind
    obtain ⟨t, h1, h2⟩ := Order.exists_between_finsets S (B \ S) hS'.2
    exact ⟨t, Prod.ext (by ext b; have := h1 b; have := h2 b; have := @hS'.1 b; grind)
      (by ext b; have := h1 b; have := h2 b; have := @hS'.1 b; grind)⟩
  · exact ⟨b, rfl⟩

end Cascade.Inquiry.Revision.BoundaryInstants

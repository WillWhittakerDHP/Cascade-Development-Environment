import CascadeMemory.Withdrawal.LayeredPaths.OneWayMessages
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset

/-!
# Left sides that no permitted continuation separates

Under the promise that every table entry extends to a whole, a continuation is permitted for two left sides only if they
use the same interface values.  So no permitted continuation separates two left sides, on whether both valves can be
open, iff equal supports imply equal open rows (`unseparated_iff`).  This relation fails to be transitive at two sides
with one support and different open rows, through any side of another support, and `card_nontransitive` counts these
triples among the nonempty left sides, each given by its columns: with the first and third side in either order there
are 432 for two interface values and 31536 for three.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.LayeredPaths.Messages.OneWayCut

open Finset

variable {T : Type*}

theorem unseparated_iff {L L' : Bool → T → Prop} :
    (∀ (C : T → T → Prop) (R : T → Bool → Prop), AllExtend L C R → AllExtend L' C R →
        (BothOpen L C R ↔ BothOpen L' C R)) ↔
      ((∀ s, (∃ u, L u s) ↔ ∃ u, L' u s) → ∀ s, L true s ↔ L' true s) := by
  constructor
  · intro h e t
    have ext (M : Bool → T → Prop) (hM : ∀ s, (∃ u, L u s) ↔ ∃ u, M u s) (ht : ∃ u, L u t) :
        AllExtend M (fun s s' => s = s' ∧ ∃ u, L u s) (fun s r => (∃ u, L u s) ∧ (r = false ∨ s = t)) :=
      ⟨fun u s hs => ⟨s, false, ⟨rfl, (hM s).2 ⟨u, hs⟩⟩, (hM s).2 ⟨u, hs⟩, .inl rfl⟩,
        fun s _ ⟨e, hs⟩ => ⟨(hM s).1 hs, false, e ▸ hs, .inl rfl⟩,
        fun s _ ⟨hs, _⟩ => let ⟨u, hu⟩ := (hM s).1 hs; ⟨u, s, hu, rfl, hs⟩⟩
    by_cases ht : ∃ u, L u t
    · have := h _ _ (ext L (fun _ => .rfl) ht) (ext L' e ht)
      simp only [BothOpen] at this
      constructor
      · exact fun hL => let ⟨_, _, h', ⟨rfl, _⟩, _, h''⟩ := this.1 ⟨t, t, hL, ⟨rfl, ht⟩, ht, .inr rfl⟩
          (h''.resolve_left (by simp)) ▸ h'
      · exact fun hL => let ⟨_, _, h', ⟨rfl, _⟩, _, h''⟩ := this.2 ⟨t, t, hL, ⟨rfl, ht⟩, ht, .inr rfl⟩
          (h''.resolve_left (by simp)) ▸ h'
    · exact iff_of_false (fun h => ht ⟨_, h⟩) fun h => ht ((e t).2 ⟨_, h⟩)
  · intro h C R h₁ h₂
    have e := h fun s => ⟨fun ⟨u, hu⟩ => let ⟨s', _, hC, _⟩ := h₁.1 u s hu; (h₂.2.1 s s' hC).1,
      fun ⟨u, hu⟩ => let ⟨s', _, hC, _⟩ := h₂.1 u s hu; (h₁.2.1 s s' hC).1⟩
    simp only [BothOpen, e]

theorem card_nontransitive [Fintype T] :
    let near : (T → Bool → Bool) → (T → Bool → Bool) → Prop := fun c d => ∀ (C : T → T → Prop) (R : T → Bool → Prop),
      AllExtend (fun u t => c t u) C R → AllExtend (fun u t => d t u) C R →
        (BothOpen (fun u t => c t u) C R ↔ BothOpen (fun u t => d t u) C R)
    {p : (T → Bool → Bool) × (T → Bool → Bool) × (T → Bool → Bool) | (∃ t u, p.1 t u) ∧ (∃ t u, p.2.1 t u) ∧
      (∃ t u, p.2.2 t u) ∧ near p.1 p.2.1 ∧ near p.2.1 p.2.2 ∧ ¬ near p.1 p.2.2}.ncard =
    ∑ s ∈ range (Fintype.card T + 1), (Fintype.card T).choose s *
      ((9 ^ s - 5 ^ s) * (4 ^ Fintype.card T - 1 - 3 ^ s)) := by
  classical
  intro near
  let support (c : T → Bool → Bool) : Finset T := {t | c t ≠ fun _ => false}
  have mem (c : T → Bool → Bool) (t) : t ∈ support c ↔ ∃ u, c t u := by
    cases h : c t true <;> cases h' : c t false <;> simp [support, funext_iff, h, h']
  have near_iff c d : near c d ↔ (support c = support d → ∀ t, c t true = d t true) := by
    simp only [near, unseparated_iff, ← mem, Finset.ext_iff, Bool.eq_iff_iff (b := d _ _)]
  have ne (c : T → Bool → Bool) : (∃ t u, c t u) ↔ support c ≠ ∅ := by
    simp only [← mem, ← nonempty_iff_ne_empty]; rfl
  have pi {β : Type} [DecidableEq β] (W : Finset β) (d : β) (S : Finset T) :
      #(Fintype.piFinset fun t => if t ∈ S then W else {d}) = #W ^ #S := by
    simp only [Fintype.card_piFinset, apply_ite Finset.card, card_singleton, prod_ite_mem, univ_inter, prod_const]
  let A (S : Finset T) : Finset (T → Bool → Bool) := {c | support c = S}
  have hA (S : Finset T) : #(A S) = 3 ^ #S := by
    rw [show 3 = #({fun _ => false}ᶜ : Finset (Bool → Bool)) from rfl, ← pi _ (fun _ : Bool => false)]
    congr 1
    ext c
    simp only [A, mem_filter, mem_univ, true_and, Finset.ext_iff, Fintype.mem_piFinset]
    refine forall_congr' fun t => ?_
    by_cases h : t ∈ S <;> simp [h, support]
  let B (S : Finset T) : Finset ((T → Bool → Bool) × (T → Bool → Bool)) :=
    {p ∈ A S ×ˢ A S | ∀ t, p.1 t true = p.2 t true}
  have hB (S : Finset T) : #(B S) = 5 ^ #S := by
    let W : Finset ((Bool → Bool) × (Bool → Bool)) :=
      {p | p.1 ≠ (fun _ => false) ∧ p.2 ≠ (fun _ => false) ∧ p.1 true = p.2 true}
    rw [show 5 = #W by decide, ← pi _ ((fun _ => false, fun _ => false) : (Bool → Bool) × (Bool → Bool))]
    refine card_equiv (Equiv.arrowProdEquivProdArrow T (fun _ => Bool → Bool) fun _ => Bool → Bool).symm fun p => ?_
    simp only [B, A, mem_filter, mem_product, mem_univ, true_and, Finset.ext_iff, Fintype.mem_piFinset, ← forall_and]
    refine forall_congr' fun t => ?_
    by_cases h : t ∈ S <;> simp [h, support, W, Prod.ext_iff, and_assoc]
    exact fun h h' => by rw [h, h']
  have hY (S : Finset T) (hS : S ≠ ∅) : #((A ∅)ᶜ \ A S) = 4 ^ Fintype.card T - 1 - 3 ^ #S := by
    rw [card_sdiff_of_subset, card_compl, hA, hA]
    · simp
    · intro c hc; simp only [A, mem_filter, mem_univ, true_and, mem_compl] at hc ⊢; rwa [hc]
  rw [Set.ncard_eq_toFinset_card', card_eq_sum_card_fiberwise (f := fun p => support p.1) (t := univ.powerset)
    (by simp),
    ← card_univ (α := T)]
  simp only [← smul_eq_mul ((#(univ : Finset T)).choose _)]
  rw [← sum_powerset_apply_card fun s => (9 ^ s - 5 ^ s) * (4 ^ #(univ : Finset T) - 1 - 3 ^ s)]
  refine sum_congr rfl fun S _ => ?_
  rcases eq_or_ne S ∅ with rfl | hS
  · simp only [card_empty, pow_zero, Nat.sub_self, zero_mul, card_eq_zero, filter_eq_empty_iff, Set.mem_toFinset]
    exact fun p hp => (ne _).1 hp.1
  rw [card_univ, ← hY S hS, show 9 ^ #S - 5 ^ #S = #((A S ×ˢ A S) \ B S) by
    rw [card_sdiff_of_subset (filter_subset _ _), card_product, hA, hB, ← mul_pow]; norm_num, ← card_product]
  refine card_nbij' (fun p => ((p.1, p.2.2), p.2.1)) (fun p => (p.1.1, p.2, p.1.2)) ?_ ?_
    (fun _ _ => rfl) fun _ _ => rfl
  · rintro ⟨x, y, z⟩ h
    simp only [coe_filter, Set.mem_toFinset, Set.mem_setOf_eq, ne, near_iff] at h
    simp [A, B]
    grind
  · rintro ⟨⟨x, z⟩, y⟩ h
    simp [A, B] at h
    simp only [coe_filter, Set.mem_toFinset, Set.mem_setOf_eq, ne, near_iff]
    grind

end Cascade.Withdrawal.LayeredPaths.Messages.OneWayCut

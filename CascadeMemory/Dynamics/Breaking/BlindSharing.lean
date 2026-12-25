import CascadeMemory.Dynamics.Breaking.Damage
import CascadeMemory.Matching.RoutableDemands

/-!
# Connections used blindly

Each source divides its demand equally among those of its carriers that remain, and a carrier gives way when its load
exceeds its capacity (`sharing`).

* What intact connections under the demand `w` can take on besides is known carrier by carrier from their margins
  (`sharing_margin`).
* If no source with a demand has lost all its carriers when nothing further gives way, the surviving carriers can carry
  the demand (`sharing_routable`).  So what equal division survives without stranding a source, a free division of the
  demands survives as well.
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Breaking

open Matching.Transportation

variable {A B : Type*} [DecidableEq B]

open Classical in
/-- The carriers of source `a` still there once `F` is gone. -/
noncomputable def surviving (N : A → Finset B) (F : Set B) (a : A) : Finset B := (N a).filter (· ∉ F)

omit [DecidableEq B] in
theorem mem_surviving {N : A → Finset B} {F : Set B} {a : A} {b : B} :
    b ∈ surviving N F a ↔ b ∈ N a ∧ b ∉ F := by
  classical exact Finset.mem_filter

/-- The load on carrier `b` when each source splits its demand equally among its surviving carriers; a source with none
left is stranded and loads nothing. -/
noncomputable def share [Fintype A] (N : A → Finset B) (w : A → ℕ) (F : Set B) (b : B) : ℚ :=
  ∑ a with b ∈ N a, (w a : ℚ) / (surviving N F a).card

/-- The same connections used blindly: a carrier gives way when its `share` exceeds its capacity. -/
noncomputable def sharing [Fintype A] (N : A → Finset B) (cap : B → ℕ) : Breaking (A → ℕ) B :=
  Breaking.ofLoad (share N) (fun b => (cap b : ℚ))
    (fun _ _ h _ _ => Finset.sum_le_sum fun a _ =>
      div_le_div_of_nonneg_right (by exact_mod_cast h a) (Nat.cast_nonneg _))
    (fun w F G h b hb => Finset.sum_le_sum fun a ha => by
      have sub : surviving N G a ⊆ surviving N F a := fun c hc =>
        mem_surviving.2 ⟨(mem_surviving.1 hc).1, fun hF => (mem_surviving.1 hc).2 (h hF)⟩
      have hb' : b ∈ surviving N G a := mem_surviving.2 ⟨(Finset.mem_filter.1 ha).2, hb⟩
      refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) ?_ ?_
      · exact_mod_cast Finset.card_pos.2 ⟨b, hb'⟩
      · exact_mod_cast Finset.card_le_card sub)

theorem sharing_stable_iff [Fintype A] (N : A → Finset B) (cap : B → ℕ) (w : A → ℕ) (F : Set B) :
    (sharing N cap).Stable w F ↔ ∀ b ∉ F, share N w F b ≤ cap b := by
  refine forall_congr' fun b => ?_
  show ((cap b : ℚ) < share N w F b → b ∈ F) ↔ (b ∉ F → share N w F b ≤ cap b)
  rw [← not_imp_not, not_lt]

theorem sharing_margin [Fintype A] (N : A → Finset B) (cap : B → ℕ) (w v : A → ℕ) :
    (sharing N cap).Stable (w + v) ∅ ↔ ∀ b, share N v ∅ b ≤ cap b - share N w ∅ b := by
  have add : ∀ b, share N (w + v) ∅ b = share N w ∅ b + share N v ∅ b := fun b => by
    simp [share, add_div, Finset.sum_add_distrib]
  simp [sharing_stable_iff, add, le_sub_iff_add_le']

theorem sharing_routable [Fintype A] (N : A → Finset B) (cap : B → ℕ) (w : A → ℕ) (F : Set B)
    (hF : (sharing N cap).Stable w F) (hns : ∀ a, w a ≠ 0 → ∃ b ∈ N a, b ∉ F) :
    Routable (surviving N F) cap w := by
  rw [Routable, transport_iff_hall]
  intro s
  set M : A → Finset B := surviving N F with hM
  have e : ∀ a, (w a : ℚ) = ∑ _b ∈ M a, (w a : ℚ) / (M a).card := fun a => by
    rcases eq_or_ne (w a) 0 with h | h
    · simp [h]
    obtain ⟨b, hb, hbF⟩ := hns a h
    have : (M a).card ≠ 0 := Finset.card_ne_zero.2 ⟨b, mem_surviving.2 ⟨hb, hbF⟩⟩
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀]
    exact_mod_cast this
  have : ((∑ a ∈ s, w a : ℕ) : ℚ) ≤ ((∑ b ∈ s.biUnion M, cap b : ℕ) : ℚ) := by
    push_cast
    calc ∑ a ∈ s, (w a : ℚ) = ∑ a ∈ s, ∑ _b ∈ M a, (w a : ℚ) / (M a).card :=
          Finset.sum_congr rfl fun a _ => e a
      _ = ∑ b ∈ s.biUnion M, ∑ a ∈ s with b ∈ M a, (w a : ℚ) / (M a).card :=
          Finset.sum_comm' fun a b => by
            simp only [Finset.mem_filter, Finset.mem_biUnion]
            exact ⟨fun h => ⟨h, a, h⟩, fun h => h.1⟩
      _ ≤ ∑ b ∈ s.biUnion M, (cap b : ℚ) := Finset.sum_le_sum fun b hb => by
          obtain ⟨_, _, hb⟩ := Finset.mem_biUnion.1 hb
          refine le_trans ?_ ((sharing_stable_iff N cap w F).1 hF b (mem_surviving.1 hb).2)
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun a ha => Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_surviving.1 (Finset.mem_filter.1 ha).2).1⟩)
            fun a _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast this

end Cascade.Dynamics.Breaking

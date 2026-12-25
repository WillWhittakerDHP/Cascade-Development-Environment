import CascadeMemory.Withdrawal.LayeredPaths.LayeredProfiles

/-!
# Relaxed links, and binary chains with given blocker sets

When both ends open separately, dropping all that link `i` requires makes the whole available with nothing withdrawn
(`Layered.relax_avail`).  In a direction chain withdrawing the report on link `i` does so only if the link points up
(`Messages.avail_single`).

Every monotone `f` of finitely many reports that fails at `∅` is the availability of a binary layered path with one link
for each minimal set (`exists_layered_of_monotone`), with internal layers of two values; as `M m 2 = m`, the bound
`minimal_encard_le` is attained there.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.LayeredPaths

open Finset

variable {n : ℕ} {ρ : Type*}

/-- `S` with every transition of link `i` possible and free. -/
def Layered.relax (S : Layered n ρ) (i : Fin n) : Layered n ρ :=
  { S with
    poss := fun j x y => j = i ∨ S.poss j x y
    B := fun j x y => if j = i then ∅ else S.B j x y }

theorem Layered.relax_avail {S : Layered n ρ} (h1 : S.H1) (h2 : S.H2) (i : Fin n) (W : Finset ρ) :
    (S.relax i).Avail W := by
  obtain ⟨p, hp, h0⟩ := h1
  obtain ⟨q, hq, hn⟩ := h2
  refine ⟨S.splice p q i.castSucc, fun j => ?_, by simp [splice, relax, h0], ?_⟩
  · by_cases hj : j = i
    · simp [relax, hj]
    · suffices S.poss j (S.splice p q i.castSucc j.castSucc) (S.splice p q i.castSucc j.succ) ∧
          S.B j (S.splice p q i.castSucc j.castSucc) (S.splice p q i.castSucc j.succ) ⊆ ∅ from
        ⟨.inr this.1, by simpa [relax, hj] using this.2.trans (empty_subset W)⟩
      rcases lt_or_gt_of_ne hj with h | h
      · have a : j.castSucc ≤ i.castSucc := h.le
        have b : j.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.2 h
        simpa only [splice, a, b, if_true] using hp j
      · have a : ¬ j.castSucc ≤ i.castSucc := not_le.2 h
        have b : ¬ j.succ ≤ i.castSucc := not_le.2 (lt_trans (Fin.castSucc_lt_castSucc_iff.2 h) j.castSucc_lt_succ)
        simpa only [splice, a, b, if_false] using hq j
  · simp [splice, relax, hn, (Fin.castSucc_lt_last i).not_ge]

theorem Messages.chain_relax_avail (d : Fin n → Bool) (i : Fin n) (W : Finset (Fin n)) :
    ((chain n d).relax i).Avail W :=
  Layered.relax_avail ⟨fun _ => false, fun i => (table_empty d i _ _).2 rfl, rfl⟩
    ⟨fun _ => true, fun i => (table_empty d i _ _).2 rfl, rfl⟩ i W

/-- The binary path that may change from `false` to `true` at link `i` once `C i` is withdrawn. -/
abbrev blockerChain (C : Fin n → Finset ρ) : Layered n ρ :=
  ofTable (fun i x y => if x = y then some ∅ else if y then some (C i) else none) false true

theorem blockerChain_avail_iff (C : Fin n → Finset ρ) (W : Finset ρ) : (blockerChain C).Avail W ↔ ∃ i, C i ⊆ W := by
  constructor
  · rintro ⟨q, hq, h0, hn⟩
    by_contra hne
    have : ∀ l, q l = false := fun l => by
      induction l using Fin.induction with
      | zero => exact h0
      | succ j ih =>
        have hj := hq j
        rw [ih] at hj
        by_contra hs
        rw [Bool.not_eq_false] at hs
        rw [hs] at hj
        exact hne ⟨j, by simpa using hj⟩
    exact absurd (hn.symm.trans (this _)) (by simp)
  · rintro ⟨i, hi⟩
    refine ⟨fun l => decide ((i : ℕ) < l), fun j => ?_, by simp, by simp⟩
    rcases lt_trichotomy (j : ℕ) i with h | h | h
    · simp [show ¬ (i : ℕ) < j by omega, show ¬ (i : ℕ) < j + 1 by omega]
    · obtain rfl : j = i := Fin.ext h
      simp [hi]
    · simp [h, show (i : ℕ) < j + 1 by omega]

theorem exists_layered_of_monotone [Finite ρ] {f : Finset ρ → Prop} (hf : Monotone f) (h0 : ¬ f ∅) :
    ∃ S : Layered {W | Minimal f W}.ncard ρ, S.H1 ∧ S.H2 ∧ ¬ S.Avail ∅ ∧ S.InternalCardLe 2 ∧ ∀ W, S.Avail W ↔ f W := by
  let C := (Finite.equivFin {W | Minimal f W}).symm
  have h W : (blockerChain fun i => (C i).1).Avail W ↔ f W := by
    rw [blockerChain_avail_iff]
    refine ⟨fun ⟨i, hi⟩ => hf hi (C i).2.1, fun hW => ?_⟩
    obtain ⟨m, hm, hmin⟩ := exists_minimal_le_of_wellFoundedLT f W hW
    exact ⟨C.symm ⟨m, hmin⟩, by rwa [Equiv.apply_symm_apply]⟩
  exact ⟨_, ⟨fun _ => false, fun _ => by simp, rfl⟩, ⟨fun _ => true, fun _ => by simp, rfl⟩, (h ∅).not.2 h0,
    fun _ _ _ => by simp, h⟩

end Cascade.Withdrawal.LayeredPaths

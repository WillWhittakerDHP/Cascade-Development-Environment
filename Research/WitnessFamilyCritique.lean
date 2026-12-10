import WitnessFamilyExtremes

/-! # Critique of yf3q6x7e (B017, critic-2)

1. A fresh witness family of `G ∩ e` survives withdrawal of `e` exactly when `e` preserved
   the profile (`fresh_survives_withdrawal_iff`). So the card's "a fresh family does not
   survive withdrawal" is the profile-loss phenomenon and nothing more; on the card's own
   `CapExample` question class (where the cap preserves the profile) the fresh family
   `{{a},{b}}` does survive (`CapFresh.survives`).
2. The prose "a translation serves both negation readings only when the inapplicable region
   misses the carrier" fails as a statement about witness families: one family can be a
   witness family for both readings while `G ∩ un ≠ ∅` (`BothReadings.serves_both`).
3. The argued step of §2: intersections of signed-join-closed sets are signed-join-closed,
   and every signed up-set is signed-join-closed (`sjoinClosed_inter`, `signedUp_sjoinClosed`).
4. The n5kb9nx2 reading of the cap: two families with the same profile on {contains a,
   contains b} whose cap restrictions have different profiles (`CapUndetermined.undetermined`).
-/

namespace WitnessExtremes.Critique

open Set

section General
variable {M Q : Type*} {sat : M → Q → Prop} {Qs : Set Q}

/-- A witness family of `G ∩ e` is a witness family of `G` iff `e` preserved the profile. -/
theorem fresh_survives_withdrawal_iff {G e W : Set M} (hW : Witness sat Qs (G ∩ e) W) :
    Witness sat Qs G W ↔ Same sat Qs (G ∩ e) G := by
  constructor
  · intro h q hq
    exact (hW.2 q hq).symm.trans (h.2 q hq)
  · intro h
    exact ⟨hW.1.trans inter_subset_left, fun q hq => (hW.2 q hq).trans (h q hq)⟩

end General

/-! On the card's own cap question class, the fresh family survives withdrawal. -/
namespace CapFresh
open CapExample

theorem fresh : Witness sat univ (G ∩ cap) {{0}, {1}} := by
  rw [G_inter_cap]; exact ⟨subset_rfl, fun _ _ => Iff.rfl⟩

theorem survives : Witness sat univ G {{0}, {1}} :=
  (fresh_survives_withdrawal_iff fresh).2 cap_same_profile

end CapFresh

/-! One family serving both negation readings although the inapplicable region meets the
carrier: the report of `NegationExample` with the questions "contains i" only. -/
namespace BothReadings
open NegationExample

def sat' (x : Finset (Fin 2)) (i : Fin 2) : Prop := i ∈ x

theorem un_meets : G ∩ R.un ≠ ∅ := by
  intro h
  have : (∅ : Finset (Fin 2)) ∈ G ∩ R.un := ⟨mem_univ _, rfl⟩
  rw [h] at this; exact this

theorem weak_carrier : weakNeg R G = {∅, {0, 1}} := by
  ext x
  simp only [weakNeg, R, G, mem_inter_iff, mem_univ, true_and, mem_union, mem_setOf_eq,
    mem_singleton_iff, mem_insert_iff]
  revert x; decide

theorem serves_both :
    G ∩ R.un ≠ ∅ ∧ strongNeg R G ≠ weakNeg R G ∧
      Witness sat' univ (strongNeg R G) {{0, 1}} ∧
      Witness sat' univ (weakNeg R G) {{0, 1}} := by
  refine ⟨un_meets, readings_differ, ?_, ?_⟩
  · rw [strong_carrier]; exact ⟨subset_rfl, fun _ _ => Iff.rfl⟩
  · rw [weak_carrier]
    refine (witness_iff (by intro x hx; simp at hx; simp [hx])).2 ?_
    rintro i - -
    exact ⟨{0, 1}, rfl, by fin_cases i <;> simp [sat']⟩

end BothReadings

section Signed
variable {ι : Type*} {α : ι → Type*} [∀ i, LinearOrder (α i)]

theorem sjoinClosed_inter {σ : ι → Bool} {A B : Set (∀ i, α i)}
    (hA : SJoinClosed σ A) (hB : SJoinClosed σ B) : SJoinClosed σ (A ∩ B) :=
  fun x hx y hy => ⟨hA x hx.1 y hy.1, hB x hx.2 y hy.2⟩

theorem signedUp_sjoinClosed {σ : ι → Bool} {U : Set (∀ i, α i)}
    (hU : ∀ x y, sle σ x y → x ∈ U → y ∈ U) : SJoinClosed σ U :=
  fun x hx _ _ => hU x _ sle_sjoin_left hx

end Signed

/-! n5kb9nx2's determination fails for the cap on {contains a, contains b}. -/
namespace CapUndetermined
open CapExample

theorem undetermined :
    Same sat univ ({{0, 1}} : Set (Finset (Fin 2))) G ∧
      ¬ Same sat univ (({{0, 1}} : Set (Finset (Fin 2))) ∩ cap) (G ∩ cap) := by
  constructor
  · intro q _
    constructor
    · exact Poss.mono (by intro x hx; simp only [mem_singleton_iff] at hx; simp [hx, G])
    · rintro -; exact ⟨{0, 1}, rfl, by fin_cases q <;> simp [sat]⟩
  · intro h
    have hp : Poss sat (G ∩ cap) (0 : Fin 2) := by
      rw [G_inter_cap]; exact ⟨{0}, by simp, by simp [sat]⟩
    obtain ⟨x, ⟨hx, hc⟩, -⟩ := (h 0 (mem_univ _)).2 hp
    simp only [mem_singleton_iff] at hx
    subst hx
    exact top_not_in_cap hc

end CapUndetermined

end WitnessExtremes.Critique

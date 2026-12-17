import Research.WitnessFamilyExtremes

open Cascade.Research.Representatives (Poss)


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
      Witness WitnessExtremes.CapExample.sat univ (strongNeg R G) {{0, 1}} ∧
      Witness WitnessExtremes.CapExample.sat univ (weakNeg R G) {{0, 1}} := by
  refine ⟨un_meets, readings_differ, ?_, ?_⟩
  · rw [strong_carrier]; exact ⟨subset_rfl, fun _ _ => Iff.rfl⟩
  · rw [weak_carrier]
    refine (witness_iff (by intro x hx; simp at hx; simp [hx])).2 ?_
    rintro i - -
    exact ⟨{0, 1}, rfl, by fin_cases i <;> simp [WitnessExtremes.CapExample.sat]⟩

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

/-! Nested histories do not give `reuse = max fresh`: members u = 0, v = 1, w = 2; questions
q0 = {u, w}, q1 = {v, w}, q2 = {w}; histories E false = {u, v} ⊆ E true = {u, v, w}.
fresh(E false) ≤ 2, fresh(E true) ≤ 1, but reuse ≥ 3 (so reuse = 3 = Σ fresh). -/
namespace NestedGap

def sat (x q : Fin 3) : Prop :=
  (x, q) ∈ ({(0, 0), (2, 0), (1, 1), (2, 1), (2, 2)} : Finset (Fin 3 × Fin 3))

instance (x q : Fin 3) : Decidable (sat x q) := by unfold sat; infer_instance

def Ef : Bool → Finset (Fin 3)
  | false => {0, 1}
  | true => Finset.univ

def E (j : Bool) : Set (Fin 3) := ↑(Ef j)

def G : Finset (Fin 3) := Finset.univ

def J : Finset Bool := Finset.univ

theorem nested : E false ⊆ E true := by intro x _; simp [E, Ef]

theorem fresh_small_le : fresh sat univ E G false ≤ 2 := by
  have hw : Witness sat univ ((↑G : Set (Fin 3)) ∩ E false) ↑({0, 1} : Finset (Fin 3)) := by
    refine (witness_iff ?_).2 ?_
    · intro y hy; exact ⟨by simp [G], hy⟩
    · rintro q - ⟨x, ⟨-, hx⟩, hq⟩
      have key : ∀ x q : Fin 3, x ∈ Ef false → sat x q →
          ∃ y ∈ ({0, 1} : Finset (Fin 3)), sat y q := by decide
      obtain ⟨y, hy, hyq⟩ := key x q hx hq
      exact ⟨y, by exact_mod_cast hy, hyq⟩
  exact Nat.sInf_le ⟨_, hw, rfl⟩

theorem fresh_large_le : fresh sat univ E G true ≤ 1 := by
  have hw : Witness sat univ ((↑G : Set (Fin 3)) ∩ E true) ↑({2} : Finset (Fin 3)) := by
    refine (witness_iff ?_).2 ?_
    · intro y _; exact ⟨by simp [G], by simp [E, Ef]⟩
    · rintro q - ⟨x, ⟨-, hx⟩, hq⟩
      have key : ∀ x q : Fin 3, x ∈ Ef true → sat x q →
          ∃ y ∈ ({2} : Finset (Fin 3)), sat y q := by decide
      obtain ⟨y, hy, hyq⟩ := key x q hx hq
      exact ⟨y, by exact_mod_cast hy, hyq⟩
  exact Nat.sInf_le ⟨_, hw, rfl⟩

theorem reuse_ge : 3 ≤ reuse sat univ E G J := by
  refine le_csInf (reuse_nonempty G J) ?_
  rintro n ⟨W, hW, rfl⟩
  have h := (serves_iff hW.1).1 hW
  have mem : ∀ (j : Bool) (q x : Fin 3), x ∈ Ef j → sat x q →
      (∀ y, y ∈ Ef j → sat y q → y = x) → x ∈ W := by
    intro j q x hx hq huniq
    obtain ⟨y, hyW, hyE, hyq⟩ :=
      h j (Finset.mem_univ _) q (mem_univ _) ⟨x, Finset.mem_univ _, hx, hq⟩
    exact huniq y hyE hyq ▸ hyW
  have h0 : (0 : Fin 3) ∈ W := mem false 0 0 (by decide) (by decide) (by decide)
  have h1 : (1 : Fin 3) ∈ W := mem false 1 1 (by decide) (by decide) (by decide)
  have h2 : (2 : Fin 3) ∈ W := mem true 2 2 (by decide) (by decide) (by decide)
  have hsub : (Finset.univ : Finset (Fin 3)) ⊆ W := by
    intro x _; fin_cases x <;> assumption
  simpa using Finset.card_le_card hsub

/-- Nested histories, yet reuse exceeds the largest fresh value. -/
theorem nested_gap :
    E false ⊆ E true ∧ fresh sat univ E G false ≤ 2 ∧ fresh sat univ E G true ≤ 1 ∧
      3 ≤ reuse sat univ E G J :=
  ⟨nested, fresh_small_le, fresh_large_le, reuse_ge⟩

end NestedGap

end WitnessExtremes.Critique

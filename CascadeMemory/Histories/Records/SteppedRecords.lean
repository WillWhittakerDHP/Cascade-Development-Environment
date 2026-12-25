import CascadeMemory.Histories.Records.Retention
import Mathlib.Order.Preorder.Finite

/-!
# The joint record under further steps

Let `P` hold the histories up to some date, `τ` extend one by a step, `v` read its last state and `Ψ n` hold the grounds
that can be accepted once `n` steps have passed, each such ground being unaffected by further steps.  Two sets of
histories give the same readings after all steps and acceptances exactly when, for every `n`, their extensions by `n`
steps have the same joint record `D` (`readings_eq_iff_joint_records`).

Over the histories in a set `A`, the reading determines the joint record exactly when it decides every ground on `A`
(`D_congr_iff`).  For finitely many grounds the joint record is given by the largest combinations satisfied at each
reading (`D_eq_iff_maximal`).  For pairs of a past and a present, the relation `K` between past and reading is not
determined by the reading and the set of presents, and does not determine that set (`K_separations`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Records

open Set
open _root_.Organization.Incidence (exImg img_gc)
open scoped Classical

variable {P Y : Type*}

section Steps
variable {P Y : Type}

/-- The histories left after `n` steps, the grounds `F j` being accepted after step `j`.  Every sequence of steps and
acceptances has this form, since acceptances between two steps commute (`restrictWord_congr`). -/
def afterSteps (τ : P → P → Prop) (F : ℕ → Finset (Set P)) (H : Set P) : ℕ → Set P
  | 0 => {p ∈ H | ∀ ψ ∈ F 0, p ∈ ψ}
  | n + 1 => {p ∈ exImg τ (afterSteps τ F H n) | ∀ ψ ∈ F (n + 1), p ∈ ψ}

variable {τ : P → P → Prop} {A : Set P} {Ψ : ℕ → Set (Set P)}

theorem image_afterSteps (hΨ : Monotone Ψ)
    (hτ : ∀ n, ∀ ψ ∈ Ψ n, ∀ p ∈ (exImg τ)^[n] A, ∀ p', τ p p' → (p ∈ ψ ↔ p' ∈ ψ)) (v : P → Y) {H : Set P} (hH : H ⊆ A)
    {F : ℕ → Finset (Set P)} (hF : ∀ j, ↑(F j) ⊆ Ψ j) (n : ℕ) :
    v '' afterSteps τ F H n = surv v ((exImg τ)^[n] H) ((Finset.range (n + 1)).biUnion F) := by
  have hr : ∀ n, (exImg τ)^[n] H ⊆ (exImg τ)^[n] A := fun n => Monotone.iterate
    (img_gc τ).monotone_l n hH
  rw [surv]
  congr 1
  induction n with
  | zero => ext p; simp [afterSteps]
  | succ n ih =>
    ext p'
    simp only [afterSteps, ih, exImg, Function.iterate_succ_apply', Finset.mem_biUnion, Finset.mem_range, mem_ofPred_eq,
      Nat.lt_succ_iff, Nat.le_succ_iff]
    have key : ∀ p ∈ (exImg τ)^[n] H, τ p p' → ∀ j ≤ n, ∀ ψ ∈ F j, p ∈ ψ ↔ p' ∈ ψ := fun p hp hpp j hj ψ hψ =>
      hτ n ψ (hΨ hj (hF j hψ)) p (hr n hp) p' hpp
    constructor
    · rintro ⟨⟨p, ⟨hp, hs⟩, hpp⟩, h⟩
      refine ⟨⟨p, hp, hpp⟩, ?_⟩
      rintro ψ ⟨j, hj | rfl, hψ⟩
      · exact (key p hp hpp j hj ψ hψ).1 (hs ψ ⟨j, hj, hψ⟩)
      · exact h ψ hψ
    · rintro ⟨⟨p, hp, hpp⟩, h⟩
      exact ⟨⟨p, ⟨hp, fun ψ ⟨j, hj, hψ⟩ => (key p hp hpp j hj ψ hψ).2 (h ψ ⟨j, .inl hj, hψ⟩)⟩, hpp⟩,
        fun ψ hψ => h ψ ⟨_, .inr rfl, hψ⟩⟩

theorem readings_eq_iff_joint_records (hΨ : Monotone Ψ)
    (hτ : ∀ n, ∀ ψ ∈ Ψ n, ∀ p ∈ (exImg τ)^[n] A, ∀ p', τ p p' → (p ∈ ψ ↔ p' ∈ ψ)) (v : P → Y) {H H' : Set P}
    (hH : H ⊆ A) (hH' : H' ⊆ A) :
    (∀ F : ℕ → Finset (Set P), (∀ j, ↑(F j) ⊆ Ψ j) → ∀ n, v '' afterSteps τ F H n = v '' afterSteps τ F H' n) ↔
      ∀ n, D v (Ψ n) ((exImg τ)^[n] H) = D v (Ψ n) ((exImg τ)^[n] H') := by
  constructor
  · intro h n
    refine (D_eq_iff_surv v (Ψ n) _ _).2 fun G hG => ?_
    have hF : ∀ j, ↑(if j = n then G else ∅) ⊆ Ψ j := fun j => by split_ifs with hj <;> simp [hj, hG]
    have e : (Finset.range (n + 1)).biUnion (fun j => if j = n then G else ∅) = G := by
      ext ψ
      simp only [Finset.mem_biUnion, Finset.mem_range]
      exact ⟨fun ⟨j, _, h⟩ => by split_ifs at h <;> simp_all, fun h => ⟨n, n.lt_succ_self, by simpa using h⟩⟩
    simpa only [image_afterSteps hΨ hτ v hH hF, image_afterSteps hΨ hτ v hH' hF, e] using h _ hF n
  · intro h F hF n
    rw [image_afterSteps hΨ hτ v hH hF, image_afterSteps hΨ hτ v hH' hF]
    refine (D_eq_iff_surv v (Ψ n) _ _).1 (h n) _ fun ψ hψ => ?_
    obtain ⟨j, hj, hψ⟩ := Finset.mem_biUnion.1 hψ
    exact hΨ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) (hF j hψ)

end Steps

theorem D_congr_iff (v : P → Y) (Ψ : Set (Set P)) (A : Set P) :
    (∀ H H', H ⊆ A → H' ⊆ A → v '' H = v '' H' → D v Ψ H = D v Ψ H') ↔
      ∀ ψ ∈ Ψ, ∀ p ∈ A, ∀ p' ∈ A, v p = v p' → (p ∈ ψ ↔ p' ∈ ψ) := by
  refine ⟨fun h => ?_, fun h H H' hH hH' e => ?_⟩
  swap
  · funext y
    rw [D_collapse v Ψ A h H hH, D_collapse v Ψ A h H' hH', e]
  have key : ∀ ψ ∈ Ψ, ∀ p ∈ A, ∀ p' ∈ A, v p = v p' → p ∈ ψ → p' ∈ ψ := fun ψ hψ p hp p' hp' e hpψ => by
    have hm : {ψ} ∈ D v Ψ {p} (v p) := ⟨by simpa using hψ, p, rfl, rfl, by simpa using hpψ⟩
    rw [h {p} {p'} (singleton_subset_iff.2 hp) (singleton_subset_iff.2 hp')
      (by rw [image_singleton, image_singleton, e])] at hm
    obtain ⟨-, _, rfl, -, hs⟩ := hm
    exact hs ψ (Finset.mem_singleton_self ψ)
  exact fun ψ hψ p hp p' hp' e => ⟨key ψ hψ p hp p' hp' e, key ψ hψ p' hp' p hp e.symm⟩

theorem mem_D_iff_maximal {v : P → Y} {Ψ : Set (Set P)} (hΨ : Ψ.Finite) {H : Set P} {y : Y} {F : Finset (Set P)} :
    F ∈ D v Ψ H y ↔ ∃ M, F ⊆ M ∧ Maximal (· ∈ D v Ψ H y) M :=
  ⟨fun hF => (hΨ.toFinset.powerset.finite_toSet.subset fun F h => by simpa using h.1).exists_le_maximal hF,
    fun ⟨_, hFM, hM⟩ => D_downward v Ψ H y hFM hM.prop⟩

theorem D_eq_iff_maximal {v : P → Y} {Ψ : Set (Set P)} (hΨ : Ψ.Finite) {H H' : Set P} :
    D v Ψ H = D v Ψ H' ↔ ∀ y M, Maximal (· ∈ D v Ψ H y) M ↔ Maximal (· ∈ D v Ψ H' y) M :=
  ⟨fun h y M => by rw [h], fun h => funext fun y => Set.ext fun F => by
    rw [mem_D_iff_maximal hΨ, mem_D_iff_maximal hΨ]; simp only [h]⟩

theorem K_separations :
    (let v : Unit → Unit := id
      let H : Set (Bool × Unit) := {(false, ())}
      let H' : Set (Bool × Unit) := {(true, ())}
      Prod.snd '' H = Prod.snd '' H' ∧ R v H = R v H' ∧ K v H ≠ K v H' ∧
        ∀ ψ ∈ ({univ} : Set (Set Bool)), R v (adm ψ H) = R v (adm ψ H')) ∧
    (let v : Bool → Unit := fun _ => ()
      let H : Set (Unit × Bool) := {((), false)}
      let H' : Set (Unit × Bool) := {((), true)}
      K v H = K v H' ∧ Prod.snd '' H ≠ Prod.snd '' H') := by
  refine ⟨⟨by simp, by simp [R], fun h => ?_, by simp [R, adm]⟩, by ext; simp [K], by simp⟩
  simpa [K] using Set.ext_iff.1 h (true, ())

end Cascade.Histories.Records

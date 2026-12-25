import CascadeMemory.Agreement.CommonQuestion.ActsAsWords
import CascadeMemory.Correspondence.Presentations.Transfer
import CascadeMemory.Organization.Occupancy.Replacement

/-!
# Translating an operation by a word that depends on the state

Agreement after every translated word, compared at the ends of the words `ω s o`, is agreement at one operation
followed by translated words (`transfer_translateFrom_iff`).  Two operations are given by no fixed word: a press of the
selector, expressed on its switches (`no_fixed_word_for_press`, where the letter `(true, b)` sets the first switch to
`b` and `(false, b)` the second), and a repair addressed to one of several roles, expressed on constituents whose
places and conditions may vary (`no_fixed_word_for_repairRole`).
-/

set_option autoImplicit false

namespace Cascade.Correspondence.Presentations.Transfer

open Withdrawal.Ledgers.EntryLedger (runOps runOps_nil runOps_cons runOps_append)

variable {S₁ S₂ Op₁ Op₂ Q₁ Q₂ A₁ A₂ : Type*}

/-- The translation of a source word run from `s`, when the word `ω s o` for an operation is chosen at the source
state where the operation is performed. -/
def translateFrom (act₁ : S₁ → Op₁ → S₁) (ω : S₁ → Op₁ → List Op₂) : S₁ → List Op₁ → List Op₂
  | _, [] => []
  | s, o :: w => ω s o ++ translateFrom act₁ ω (act₁ s o) w

theorem transfer_translateFrom_iff (act₁ : S₁ → Op₁ → S₁) (act₂ : S₂ → Op₂ → S₂) (obs₁ : S₁ → Q₁ → A₁)
    (obs₂ : S₂ → Q₂ → A₂) (σ : Q₁ → Q₂) (ρ : A₁ → A₂) (ω : S₁ → Op₁ → List Op₂) (τ : S₁ → S₂) :
    (∀ s w q, obs₂ (runOps act₂ (τ s) (translateFrom act₁ ω s w)) (σ q) = ρ (obs₁ (runOps act₁ s w) q)) ↔
      HObs obs₁ obs₂ σ ρ τ ∧ ∀ s o w q,
        obs₂ (runOps act₂ (τ (act₁ s o)) (translateFrom act₁ ω (act₁ s o) w)) (σ q) =
          obs₂ (runOps act₂ (runOps act₂ (τ s) (ω s o)) (translateFrom act₁ ω (act₁ s o) w)) (σ q) := by
  refine ⟨fun h => ⟨fun s q => h s [] q, fun s o w q => ?_⟩, fun ⟨h0, h⟩ s w q => ?_⟩
  · rw [h, ← runOps_append]
    exact (h s (o :: w) q).symm
  · induction w generalizing s with
    | nil => exact h0 s q
    | cons o w ih => rw [translateFrom, runOps_append, ← h, ih, runOps_cons]

open Agreement.CommonQuestion in
theorem no_fixed_word_for_press (w : Wiring) (u : List (Bool × Bool)) :
    ¬ ∀ s, runOps (fun p l => bif l.1 then setX l.2 p else setY l.2 p) (switches w s) u =
      switches w (press s) := by
  have key : ∀ p p' : Bool × Bool,
      (p.1 = p'.1 → (runOps (fun p l => bif l.1 then setX l.2 p else setY l.2 p) p u).1 =
        (runOps (fun p l => bif l.1 then setX l.2 p else setY l.2 p) p' u).1) ∧
      (p.2 = p'.2 → (runOps (fun p l => bif l.1 then setX l.2 p else setY l.2 p) p u).2 =
        (runOps (fun p l => bif l.1 then setX l.2 p else setY l.2 p) p' u).2) := by
    induction u with
    | nil => exact fun _ _ => ⟨id, id⟩
    | cons l u ih =>
      obtain ⟨_ | _, b⟩ := l
      exacts [fun p p' => ⟨fun h => (ih _ _).1 h, fun _ => (ih _ _).2 rfl⟩,
        fun p p' => ⟨fun _ => (ih _ _).1 rfl, fun h => (ih _ _).2 h⟩]
  intro h
  have := key (switches w .off) (switches w .two)
  rw [h, h] at this
  cases w
  exacts [absurd (this.1 rfl) (by decide), absurd (this.2 rfl) (by decide)]

open Organization.Occupancy.Replacement in
theorem no_fixed_word_for_repairRole {R K V : Type} [DecidableEq R] [DecidableEq K] [Nontrivial K]
    [Nontrivial V] {r r' : R} (hr : r' ≠ r) (v : V) (u : List (RIOp R K V)) :
    ¬ ∀ σ : Config R K V, roleState (runRI σ u) = roleState (repairRole r v σ) := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne K
  obtain ⟨x, hx⟩ := exists_ne v
  have h1 := congrFun (h ⟨fun _ => b, fun _ => x⟩) r'
  have h2 := congrFun (h ⟨Function.update (fun _ => b) r a, fun _ => x⟩) r'
  simp only [roleState, Function.comp_apply, runRI_occ, runRI_cond, repairRole, repair, ne_eq, hr,
    not_false_eq_true, Function.update_of_ne, Function.update_self, hab.symm] at h1 h2
  exact hx (h2.symm.trans h1)

end Cascade.Correspondence.Presentations.Transfer

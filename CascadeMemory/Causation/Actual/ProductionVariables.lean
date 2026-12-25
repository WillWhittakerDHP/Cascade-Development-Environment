import CascadeMemory.Causation.Actual.BarrierPreemption
import CascadeMemory.Causation.Actual.RootModels

/-!
# What the stopped-at variables add to the barrier model

The model with the variables `S0`, `S1` ("stopped at barrier 0, 1") has the stop profile of the flat accounts, and
these variables name the arresting barrier (`vals_none`).  With both barriers closed, modified and updated
Halpern–Pearl causation in the model name that barrier alone (`cause_iff_arrester`), while the minimal defeating edits
of the barriers, with the other variables recomputed, name both, and neither barrier is a modified cause at the level
of the barriers, that is, in every minimal exact certificate (`updatedCause_roots`).  So neither correspondence
survives the added variables.  What separates the updated notions is the restoring of actual values in the updated
clause: restoring nothing, both barriers pass, and restoring only the candidate's own stopped-at variable leaves the
arrester alone (`updHPRestoring_iff`).  No intervention on the four variables separates the two orders by the stop bit;
reading a stopped-at variable does (`stopOf_eq`, `stoppedAt_differs`).  With `Stop` itself among the variables that can
be set (`sol`), the modified and updated clauses of `StructuralModel` give the same verdicts on `B0`, `B1`, `S0`, `S1`
(`modified_sol_iff`, `updated_sol_iff`).
-/

set_option autoImplicit false

namespace Cascade.Causation.Actual.BarrierPreemption

open Inquiry.Attribution.InterventionEquivalence MinimalEdits

theorem vals_none (o : Order) (s : Settings) :
    stopOf o (s 0) (s 1) (fun _ => none) = stops o s ∧
      ∀ k : Fin 2, get (vals o (s 0) (s 1) fun _ => none) (k + 2) = true ↔ arrester o s = some k := by
  cases o <;> cases h0 : s 0 <;> cases h1 : s 1 <;>
    simp [stopOf, vals, stops, arrester, h0, h1, Fin.forall_fin_two, get]

theorem cause_iff_arrester (o : Order) (k : Fin 2) :
    (modHP o k = true ↔ arrester o bothClosed = some k) ∧ (updHP o k = true ↔ arrester o bothClosed = some k) := by
  revert o k
  rintro (_ | _) <;> decide +kernel

theorem updatedCause_roots (o : Order) (k : Fin 2) :
    let f : Settings → Prop := fun s => stopOf o (s 0) (s 1) (fun _ => none) = true
    UpdatedCause (α := fun _ => Bool) f bothClosed k ∧ ¬ ModifiedCause (α := fun _ => Bool) f bothClosed k := by
  simp only [(vals_none o _).1]
  refine ⟨⟨by cases o <;> rfl, fun j => decide (j = k), false, by simp [bothClosed], ?_, fun S hS => ?_⟩, ?_⟩
  · cases o <;> fin_cases k <;> decide
  · have hk : k ∉ S := fun h => by simpa [bothClosed] using hS h
    cases o <;> fin_cases k <;> simp_all [stops, bothClosed]
  · rintro ⟨-, x, hx⟩
    cases o <;> fin_cases k <;> simp [stops, bothClosed] at hx

/-- Updated Halpern–Pearl causation as in `updHP`, with the sets `Z'` restored to actual values taken from `zs` only. -/
def updHPRestoring (zs : List V4) (o : Order) (k : Nat) : Bool :=
  stopOf o true true (fun _ => none) &&
  all4.any fun m => !(get m k) && all4.any fun w => bools.any fun x =>
    !(stopOf o true true (iv o k x m w none4)) &&
    all4.all fun m' => zs.all fun z =>
      if idx.all (fun j => (!(get m' j) || get m j) && (!(get z j) || (!(get m j) && j != k)))
      then stopOf o true true (iv o k (get (actual o) k) m' w z)
      else true

theorem updHPRestoring_iff (o : Order) (k : Fin 2) :
    updHPRestoring all4 o k = updHP o k ∧ updHPRestoring [none4] o k = true ∧
      (updHPRestoring [none4, (false, false, k == 0, k == 1)] o k = true ↔ arrester o bothClosed = some k) := by
  refine ⟨rfl, ?_⟩
  revert o k
  rintro (_ | _) <;> decide +kernel

theorem stopOf_eq (s0 s1 : Bool) (I : Nat → Option Bool) :
    stopOf .firstThenSecond s0 s1 I = stopOf .secondThenFirst s0 s1 I := by
  simp only [stopOf, vals]
  cases I 2 <;> cases I 3 <;> cases (I 0).getD s0 <;> cases (I 1).getD s1 <;> simp

theorem stoppedAt_differs (x : Bool) :
    let I : Nat → Option Bool := fun j => if j = 2 then some x else none
    get (vals .firstThenSecond true true I) 3 = !x ∧ get (vals .secondThenFirst true true I) 3 = true := by
  cases x <;> decide

/-- The values of `B0, B1, S0, S1, Stop`, indexed 0..4, under an intervention that may set any of them, with both
barriers closed when not set. -/
def sol (o : Order) (I : Fin 5 → Option Bool) : Fin 5 → Bool :=
  let J : Nat → Option Bool := fun j => if h : j < 5 then I ⟨j, h⟩ else none
  fun v => if v = 4 then (I 4).getD (stopOf o true true J) else get (vals o true true J) v

theorem modified_sol_iff (o : Order) (k : Fin 4) :
    StructuralModel.Modified (β := fun _ => Bool) (sol o) (· 4 = true) {k.castSucc} ↔ modHP o k = true := by
  unfold StructuralModel.Modified
  revert o k
  rintro (_ | _) <;> decide +kernel

theorem updated_sol_iff (o : Order) (k : Fin 4) :
    StructuralModel.Updated (β := fun _ => Bool) (sol o) (· 4 = true) {k.castSucc} ↔ updHP o k = true := by
  -- `z` is the stopped-at variable of the barrier reached second
  have no (z : Fin 5) (hk : ∀ (J : Fin 5 → Option Bool) (x : Bool),
      sol o (fun v => if v = k.castSucc then some x else J v) 4 = false →
        sol o (fun v => if v = k.castSucc then some (sol o (fun _ => none) v) else
          (J v).or (if v = z then some (sol o (fun _ => none) v) else none)) 4 = false) :
      ¬ StructuralModel.Updated (β := fun _ => Bool) (sol o) (· 4 = true) {k.castSucc} := by
    rintro ⟨-, W, -, x, w, h, hall⟩
    have h1 := hall W subset_rfl ({z} \ ({k.castSucc} ∪ W)) Finset.sdiff_disjoint
    have h2 := hk (fun v => if v ∈ W then some (w v) else none) (x k.castSucc) (by
      rw [← Bool.not_eq_true]
      convert h using 4 with v
      by_cases hv : v = k.castSucc
      · subst hv; simp [StructuralModel.setTo]
      · simp [StructuralModel.setTo, hv])
    rw [← Bool.not_eq_true] at h2
    apply h2
    convert h1 using 3 with v
    by_cases hv : v = k.castSucc <;> by_cases hw : v ∈ W <;> by_cases hz : v = z <;>
      simp_all [StructuralModel.setTo, StructuralModel.actual]
  have yes (z : Fin 5) (hz : Disjoint {k.castSucc} ({z} : Finset (Fin 5)))
      (h : sol o (fun _ => none) 4 = true ∧
        ¬ sol o (StructuralModel.setTo (β := fun _ => Bool) {k.castSucc} (fun _ => false)
          (StructuralModel.setTo {z} (fun _ => false) fun _ => none)) 4 = true ∧
        ∀ W' ⊆ ({z} : Finset (Fin 5)), ∀ Z, Disjoint Z ({k.castSucc} ∪ {z}) →
          sol o (StructuralModel.setTo (β := fun _ => Bool) {k.castSucc} (sol o fun _ => none)
            (StructuralModel.setTo W' (fun _ => false)
              (StructuralModel.setTo Z (sol o fun _ => none) fun _ => none))) 4 = true) :
      StructuralModel.Updated (β := fun _ => Bool) (sol o) (· 4 = true) {k.castSucc} :=
    ⟨h.1, {z}, hz, fun _ => false, fun _ => false, h.2.1, h.2.2⟩
  cases o <;> fin_cases k
  · exact iff_of_true (yes 3 (by decide) (by decide +kernel)) (by decide +kernel)
  · exact iff_of_false (no 3 (by decide +kernel)) (by decide +kernel)
  · exact iff_of_true (yes 3 (by decide) (by decide +kernel)) (by decide +kernel)
  · exact iff_of_false (no 3 (by decide +kernel)) (by decide +kernel)
  · exact iff_of_false (no 2 (by decide +kernel)) (by decide +kernel)
  · exact iff_of_true (yes 2 (by decide) (by decide +kernel)) (by decide +kernel)
  · exact iff_of_false (no 2 (by decide +kernel)) (by decide +kernel)
  · exact iff_of_true (yes 2 (by decide) (by decide +kernel)) (by decide +kernel)

end Cascade.Causation.Actual.BarrierPreemption

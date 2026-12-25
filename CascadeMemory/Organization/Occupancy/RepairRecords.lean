import CascadeMemory.Organization.Occupancy.EvictingWords
import CascadeMemory.Organization.Occupancy.OperationClasses

/-!
# What repairs require a configuration record to keep

With at least two conditions, constituent repairs under evicting occupancy require the occupancy and the conditions
of the occupied constituents (`Evicting.fut_reps_iff`), as under total occupancy (`repairs_future_equiv_iff`).
Under total occupancy, with a role, two constituents and two conditions, repairs addressed to roles and
installations require together more than the records of each (`exists_fut_roles_inss_not_joint`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy

variable {R K V : Type} [DecidableEq R] [DecidableEq K] [Nontrivial V]

namespace Replacement.Evicting

open TargetTraces.Letter
open Cascade.Inquiry.Revision
open Withdrawal.Ledgers.EntryLedger (Fut le_fut fut_act)

theorem fut_reps_iff (σ σ' : ECfg R K V) :
    Fut act roleState reps σ σ' ↔ σ.occ = σ'.occ ∧ ∀ r k, σ.occ r = some k → σ.cond k = σ'.cond k := by
  constructor
  · intro h
    have h0 := congrFun (fut_obs h)
    have ho : σ.occ = σ'.occ := funext fun r => by
      have h0 := h0 r
      rcases e : σ.occ r with _ | k <;> rcases e' : σ'.occ r with _ | k' <;> simp only [roleState, e, e'] at h0
      · rfl
      · cases h0
      · cases h0
      · by_contra hk
        have hk : k' ≠ k := fun h => hk (h ▸ rfl)
        obtain ⟨v, hv⟩ := exists_ne (σ.cond k)
        have := congrFun (fut_obs (fut_act h ⟨k, v, rfl⟩)) r
        simp_all [roleState, act, repair]
    exact ⟨ho, fun r k e => by simpa [roleState, ← ho, e] using h0 r⟩
  · refine le_fut (fun σ σ' : ECfg R K V => σ.occ = σ'.occ ∧ ∀ r k, σ.occ r = some k → σ.cond k = σ'.cond k) ?_ ?_
    · rintro σ σ' ⟨ho, hc⟩
      funext r
      rcases e : σ.occ r with _ | k
      · simp [roleState, ← ho, e]
      · simp [roleState, ← ho, e, hc r k e]
    · rintro σ σ' _ ⟨j, v, rfl⟩ ⟨ho, hc⟩
      refine ⟨ho, fun r k e => ?_⟩
      by_cases hk : k = j
      · simp [act, repair, hk]
      · simpa [act, repair, hk] using hc r k e

end Replacement.Evicting

namespace OperationClasses

open Replacement
open Withdrawal.Ledgers

theorem exists_fut_roles_inss_not_joint [Nonempty R] [Nontrivial K] :
    ∃ σ σ' : Config R K V, (Fut rrAct σ σ' ∧ Fut insAct σ σ') ∧ ¬ Fut (Sum.elim rrAct insAct) σ σ' := by
  obtain ⟨r⟩ := ‹Nonempty R›
  obtain ⟨k, k', hk⟩ := exists_pair_ne K
  obtain ⟨v, v', hv⟩ := exists_pair_ne V
  let σ (k : K) : Config R K V := ⟨fun _ => k, fun _ => v⟩
  refine ⟨σ k, σ k',
    ⟨fun w _ => (roleRepairs_future_equiv_iff (σ k) (σ k')).2 ⟨rfl, by simp [σ]⟩ w,
      fun w _ => (installs_future_equiv_iff (σ k) (σ k')).2 ⟨rfl, rfl⟩ w⟩, fun h => ?_⟩
  have := congrFun (h [.inl (r, v'), .inr (r, k)] (by simp)) r
  simp [σ, EntryLedger.runOps, rrAct, insAct, repairRole, repair, install, roleState, hk, hv.symm] at this

end OperationClasses

end Cascade.Organization.Occupancy

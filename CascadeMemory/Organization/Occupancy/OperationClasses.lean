import CascadeMemory.Organization.Occupancy.Replacement
import CascadeMemory.Withdrawal.Ledgers.EntryLedgers

open Cascade.Organization.Occupancy.Replacement (Config install repair repairRole roleState)

/-!
# Composition of future equivalences across operation classes

For an alphabet `A` acting by `act : A → Config → Config`, `Fut act σ σ'` is agreement of
`roleState` after every word (left to right): the future equivalence `EntryLedger.Fut` for the observation
`roleState` and all letters, so an invariant relation gives it by `EntryLedger.le_fut`.  The union of two alphabets is
`Sum.elim f g`.

* The joint relation is always contained in each pure one (`fut_union_le`).
* Without a role or without two conditions every relation is total (`fut_trivial`).
* For constituent repairs and installations the joint relation is the intersection, with no hypotheses
  (`fut_rep_ins_classes` in `OverwriteComposition.lean`).
* Role-addressed repairs add nothing to a class that contains every constituent repair, again with no hypotheses
  (`fut_union_rr_iff`): with two conditions, configurations equivalent under such a class have the same occupants, so
  a role repair acts on both as a repair of one constituent.
* Role-addressed repairs and installations do not compose: with a role, two constituents and two conditions some
  configurations are equivalent under each class and not under both (`exists_fut_roles_inss_not_joint` in
  `RepairRecords.lean`).
* With a role and two conditions, future equivalence under constituent repairs and installations is equality of
  configurations (`fut_union_le`, `occ_eq_of_fut_rep`, `cond_eq_of_fut_ins`), and so it is under role repairs and
  installations (`Replacement.roleInstall_future_equiv_iff`).  `Replacement.Evicting.fut_eq_iff` states this for
  evicting occupancy.
* Acting on one component only is not sufficient for composition (`Examples.SwapWitness.strict`): the alphabets
  {repair 1 false}, which reads nothing and writes conditions, and {swap the occupant}, which reads and writes
  occupancy, have a joint future equivalence strictly finer than the intersection.
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.OperationClasses

open Replacement
open Withdrawal.Ledgers

variable {R K V : Type}

/-- Future equivalence under an alphabet, observed at role level. -/
def Fut {A : Type} (act : A → Config R K V → Config R K V) (σ σ' : Config R K V) : Prop :=
  EntryLedger.Fut (fun σ a => act a σ) roleState Set.univ σ σ'

theorem fut_union_le {A B : Type} (f : A → Config R K V → Config R K V)
    (g : B → Config R K V → Config R K V) (σ σ' : Config R K V)
    (h : Fut (Sum.elim f g) σ σ') : Fut f σ σ' ∧ Fut g σ σ' := by
  refine ⟨fun w _ => ?_, fun w _ => ?_⟩
  · simpa only [EntryLedger.runOps, List.foldl_map, Sum.elim_inl] using h (w.map Sum.inl) (by simp)
  · simpa only [EntryLedger.runOps, List.foldl_map, Sum.elim_inr] using h (w.map Sum.inr) (by simp)

theorem fut_trivial {A : Type} (act : A → Config R K V → Config R K V)
    (h : IsEmpty R ∨ Subsingleton V) (σ σ' : Config R K V) : Fut act σ σ' := by
  intro w _; funext r
  rcases h with h | h
  · exact (IsEmpty.false r).elim
  · exact Subsingleton.elim _ _

def repAct [DecidableEq K] : K × V → Config R K V → Config R K V :=
  fun kv σ => repair kv.1 kv.2 σ
def insAct [DecidableEq R] : R × K → Config R K V → Config R K V :=
  fun rk σ => install rk.1 rk.2 σ
def rrAct [DecidableEq K] : R × V → Config R K V → Config R K V :=
  fun rv σ => repairRole rv.1 rv.2 σ

theorem occ_eq_of_fut_rep [DecidableEq K] [Nontrivial V] (σ σ' : Config R K V)
    (h : Fut (repAct (R := R)) σ σ') : σ.occ = σ'.occ :=
  ((repairs_future_equiv_iff σ σ').1 fun w => h w fun _ _ => trivial).1

theorem cond_eq_of_fut_ins [DecidableEq R] (r₀ : R) (σ σ' : Config R K V)
    (h : Fut (insAct (V := V)) σ σ') : σ.cond = σ'.cond :=
  have : Nonempty R := ⟨r₀⟩
  ((installs_future_equiv_iff σ σ').1 fun w => h w fun _ _ => trivial).1

theorem fut_union_rr_iff [DecidableEq K] {A : Type} (f : A → Config R K V → Config R K V)
    (hf : ∀ k v, ∃ a, f a = repair k v) (σ σ' : Config R K V) :
    Fut (Sum.elim f rrAct) σ σ' ↔ Fut f σ σ' := by
  refine ⟨fun h => (fut_union_le _ _ σ σ' h).1, fun h => ?_⟩
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact fut_trivial _ (.inr hV) σ σ'
  have step {τ τ' : Config R K V} (h : Fut f τ τ') (a : A) : Fut f (f a τ) (f a τ') :=
    fun w _ => h (a :: w) (by simp)
  refine EntryLedger.le_fut (Fut f) (fun _ _ h => h [] (by simp)) ?_ h
  rintro σ σ' (a | ⟨r, v⟩) _ h
  · exact step h a
  · have ho : σ.occ = σ'.occ := occ_eq_of_fut_rep σ σ' <|
      EntryLedger.le_fut (Fut f) (fun _ _ h => h [] (by simp)) (fun {τ τ'} kv _ h => by
        obtain ⟨a, ha⟩ := hf kv.1 kv.2; exact (ha ▸ step h a : Fut f (repair _ _ _) _)) h
    obtain ⟨a, ha⟩ := hf (σ.occ r) v
    show Fut f (repair (σ.occ r) v σ) (repair (σ'.occ r) v σ')
    rw [← ho, ← ha]; exact step h a

/-! ## Letters that act on one component -/

namespace Examples.SwapWitness

/-- Swap the occupant of the single role: reads and writes occupancy only. -/
def swap (σ : Examples.Pump.Cfg) : Examples.Pump.Cfg := ⟨fun r => if σ.occ r = 0 then 1 else 0, σ.cond⟩

/-- Repair constituent 1 to `false`: reads nothing, writes conditions only. -/
def rep1 (σ : Examples.Pump.Cfg) : Examples.Pump.Cfg := repair 1 false σ

def swapAct : Unit → Examples.Pump.Cfg → Examples.Pump.Cfg := fun _ => swap
def rep1Act : Unit → Examples.Pump.Cfg → Examples.Pump.Cfg := fun _ => rep1

theorem swap_swap (σ : Examples.Pump.Cfg) : swap (swap σ) = σ := by
  refine Config.ext' (funext fun r => ?_) rfl
  simp only [swap]
  have key : ∀ k : Fin 2, (if (if k = 0 then (1 : Fin 2) else 0) = 0 then (1 : Fin 2) else 0) = k := by
    decide
  exact key _

theorem rep1_rep1 (σ : Examples.Pump.Cfg) : rep1 (rep1 σ) = rep1 σ := by
  refine Config.ext' rfl ?_
  simp [rep1, repair]

/-- Occupant 1, conditions (true, false), against `Pump.start` with occupant 0, conditions (false, true). -/
def b : Examples.Pump.Cfg := ⟨fun _ => 1, ![true, false]⟩

theorem fut_rep1 : Fut rep1Act Examples.Pump.start b := by
  refine EntryLedger.le_fut
    (fun σ σ' => roleState σ = roleState σ' ∧ roleState (rep1 σ) = roleState (rep1 σ'))
    (fun _ _ h => h.1) ?_ ⟨?_, ?_⟩
  · rintro σ σ' _ _ ⟨_, h2⟩
    exact ⟨h2, by simp only [rep1Act, rep1_rep1]; exact h2⟩
  · funext u; rfl
  · funext u; cases u; decide

theorem fut_swap : Fut swapAct Examples.Pump.start b := by
  refine EntryLedger.le_fut
    (fun σ σ' => roleState σ = roleState σ' ∧ roleState (swap σ) = roleState (swap σ'))
    (fun _ _ h => h.1) ?_ ⟨?_, ?_⟩
  · rintro σ σ' _ _ ⟨h1, h2⟩
    exact ⟨h2, by simp only [swapAct, swap_swap]; exact h1⟩
  · funext u; rfl
  · funext u; cases u; decide

theorem not_fut_joint : ¬ Fut (Sum.elim rep1Act swapAct) Examples.Pump.start b := by
  intro h
  have := congrFun (h [Sum.inr (), Sum.inl ()] (by simp)) ()
  revert this
  decide

theorem strict : (Fut rep1Act Examples.Pump.start b ∧ Fut swapAct Examples.Pump.start b) ∧
    ¬ Fut (Sum.elim rep1Act swapAct) Examples.Pump.start b :=
  ⟨⟨fut_rep1, fut_swap⟩, not_fut_joint⟩

end Examples.SwapWitness

end Cascade.Organization.Occupancy.OperationClasses

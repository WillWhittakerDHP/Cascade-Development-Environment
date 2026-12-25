import CascadeMemory.Organization.Occupancy.Replacement
import CascadeMemory.Organization.Occupancy.TargetTraces

/-!
# Mixed words of repairs and installations: occupancy upstream of conditions

Under total occupancy a word changes the occupancy without reading the conditions, and what it writes on the conditions
depends on the occupancy it starts from.  So it acts by a pair: a map `occAfter w` of occupancies and, for each
occupancy, the last writes `lastWrite w o`.  Pairs compose as in a wreath (cascade) product (`occAfter_append`,
`lastWrite_append`), and with two conditions words act equally iff their pairs are equal (`run_eq_iff`): the monoid
of actions embeds in the wreath product.  Without constituent repairs this is the monoid of role repairs and
installations.

Translating a word into constituent repairs and installations keeps the target of every letter
(`targetTrace_translate`).  Role states and targets are different observations: after a known word neither the role
states of all continuations nor the targets of all continuations determine the other
(`roleState_targetTrace_independent`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.TargetTraces

open Replacement (Config roleState)
open Letter

variable {R K V : Type} [DecidableEq R] [DecidableEq K]

omit [DecidableEq K] in
theorem occAfter_append (w w' : List (Letter R K V)) (o : R → K) :
    occAfter (w ++ w') o = occAfter w' (occAfter w o) := by
  induction w generalizing o with
  | nil => rfl
  | cons a w ih => exact ih _

theorem lastWriteAux_eq (w : List (Letter R K V)) (o : R → K) (m : K → Option V) (k : K) :
    lastWriteAux w o m k = (lastWrite w o k).or (m k) := by
  induction w generalizing o m with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨j, v⟩ | ⟨r, j⟩ | ⟨r, v⟩ <;> simp only [lastWrite, lastWriteAux]
    · rw [ih, ih _ (Function.update _ _ _), Option.or_assoc]
      by_cases h : k = j <;> simp [h]
    · exact ih _ _
    · rw [ih, ih _ (Function.update _ _ _), Option.or_assoc]
      by_cases h : k = o r <;> simp [h]

theorem lastWrite_append (w w' : List (Letter R K V)) (o : R → K) (k : K) :
    lastWrite (w ++ w') o k = (lastWrite w' (occAfter w o) k).or (lastWrite w o k) := by
  have (m : K → Option V) : lastWriteAux (w ++ w') o m = lastWriteAux w' (occAfter w o) (lastWriteAux w o m) := by
    induction w generalizing o m with
    | nil => rfl
    | cons a w ih => cases a <;> exact ih _ _
  rw [lastWrite, this, lastWriteAux_eq]; rfl

theorem run_eq_iff [Nontrivial V] (w w' : List (Letter R K V)) :
    (∀ σ : Config R K V, run w σ = run w' σ) ↔ occAfter w = occAfter w' ∧ lastWrite w = lastWrite w' := by
  refine ⟨fun h => ⟨funext fun o => ?_, funext fun o => funext fun k => Replacement.option_eq_of_getD_eq fun v => ?_⟩,
    fun ⟨h, h'⟩ σ => Replacement.Config.ext' (by rw [run_occ, run_occ, h]) (funext fun k => ?_)⟩
  · obtain ⟨v⟩ := (inferInstance : Nonempty V)
    simpa only [run_occ] using congrArg Config.occ (h ⟨o, fun _ => v⟩)
  · simpa only [run_cond_eq] using congrFun (congrArg Config.cond (h ⟨o, fun _ => v⟩)) k
  · rw [run_cond_eq, run_cond_eq, h']

theorem targetTrace_translate (w : List (Letter R K V)) (σ : Config R K V) :
    targetTrace (translate w σ.occ) σ = targetTrace w σ := by
  induction w generalizing σ with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨k, v⟩ | ⟨r, k⟩ | ⟨r, v⟩
    exacts [congrArg _ (ih (Letter.act (rep k v) σ)), congrArg _ (ih (Letter.act (ins r k) σ)),
      congrArg _ (ih (Letter.act (role r v) σ))]

omit [DecidableEq R] [DecidableEq K] in
theorem Examples.roleState_targetTrace_independent :
    (∃ (w : List (Letter Unit Bool Bool)) (σ σ' : Config Unit Bool Bool),
      (∀ u, targetTrace (w ++ u) σ = targetTrace (w ++ u) σ') ∧ roleState (run w σ) ≠ roleState (run w σ')) ∧
    ∃ (w : List (Letter Unit Bool Bool)) (σ σ' : Config Unit Bool Bool),
      run w σ = run w σ' ∧ targetTrace w σ ≠ targetTrace w σ' :=
  ⟨⟨[], ⟨fun _ => true, fun _ => true⟩, ⟨fun _ => true, fun _ => false⟩, fun _ => targetTrace_cond_indep _ _ _ rfl,
      by decide⟩,
    [role () true, ins () true], ⟨fun _ => true, fun _ => true⟩, ⟨fun _ => false, fun _ => true⟩,
    Replacement.Config.ext' rfl (by decide), by decide⟩

end Cascade.Organization.Occupancy.TargetTraces

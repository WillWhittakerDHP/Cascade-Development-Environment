import CascadeMemory.Observation.Calibration.EitherAndBoth
import CascadeMemory.Inquiry.Menus.SufficientPartitions

/-!
# Which calibrations the available tests can realize

Let `f m` be all that the available deterministic tests, read on references of known value, answer in mode `m`.

* The graph of `f` refines `R'` iff the modes with a given `f`-value have a common possible outcome under `R'`, which is
  assumed to have some outcome (`fun_refines_iff`); between two deterministic calibrations this is refinement of
  partitions (`fun_refines_fun_iff`).  With `R' = flip wins` it says when the tests suffice.
* The graph of `f` exactly refines those `R'` that have the same possible outcomes at modes with the same `f`-value
  (`exactRefines_fun_iff`).
* A free choice among calibrations refines `T` iff each of them does (`any_refines_iff`).
* In the three-mode example, reading either instrument on a reference known to be `true` realizes `P1` or `P2`
  (`reading_true`).  No deterministic calibration is equivalent to the canonical one (`canonical_not_deterministic`),
  while one reading of a freely chosen instrument realizes it (`free_instrument_canonical`).
* There, no sufficient calibration, deterministic or not, is exactly refined by both `P1` and `P2`, if it has an outcome
  in every mode (`no_common_exact_coarsening`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Calibration

open Inquiry.Menus

section
variable {M O O' Q : Type*}

theorem fun_refines_iff [Nonempty O'] (f : M → O) (R' : M → O' → Prop) :
    Refines (fun m o => o = f m) R' ↔ SufficientPartitions.Sufficient (fun o' => {m | R' m o'}) (Setoid.ker f) := by
  classical
  refine ⟨fun ⟨g, h⟩ m => ⟨g (f m), fun m' e => h m' _ e⟩, fun h => ?_⟩
  choose g hg using h
  refine ⟨fun o => if ho : ∃ m, f m = o then g ho.choose else Classical.arbitrary O', ?_⟩
  rintro m _ rfl
  have ho : ∃ m', f m' = f m := ⟨m, rfl⟩
  simpa only [dif_pos ho, Set.mem_ofPred_eq] using hg ho.choose ho.choose_spec

theorem fun_refines_fun_iff [Nonempty O'] (f : M → O) (f' : M → O') :
    Refines (fun m o => o = f m) (fun m o => o = f' m) ↔ Setoid.ker f ≤ Setoid.ker f' := by
  rw [fun_refines_iff]
  exact ⟨fun h m m' e => (h m).elim fun _ ho => (ho (show f m = f m from rfl)).symm.trans (ho e),
    fun h m => ⟨f' m, fun _ e => h e⟩⟩

theorem exactRefines_fun_iff (f : M → O) (R' : M → O' → Prop) :
    ExactRefines (fun m o => o = f m) R' ↔ ∀ m m', f m = f m' → R' m = R' m' :=
  ⟨fun h m m' e => h.same_outcomes (by simp only [e]), fun h => ⟨fun o o' => ∃ m, f m = o ∧ R' m o', fun m o' =>
    ⟨fun hm => ⟨_, rfl, m, rfl, hm⟩, by rintro ⟨_, rfl, m', e, hm'⟩; exact h _ _ e ▸ hm'⟩⟩⟩

theorem any_refines_iff {ι : Type*} {O : ι → Type*} (R : ∀ i, M → O i → Prop) (T : M → Q → Prop) :
    Refines (fun m (o : Σ i, O i) => R o.1 m o.2) T ↔ ∀ i, Refines (R i) T :=
  ⟨fun ⟨g, h⟩ i => ⟨fun o => g ⟨i, o⟩, fun m o => h m ⟨i, o⟩⟩, fun h => by
    choose g hg using h
    exact ⟨fun o => g o.1 o.2, fun m o => hg o.1 m o.2⟩⟩

end

theorem no_common_exact_coarsening {O : Type*} {W : Fin 3 → O → Prop} (hW : ∀ m, ∃ o, W m o)
    (h1 : ExactRefines (graph P1) W) (h2 : ExactRefines (graph P2) W) : ¬ Sufficient wins3 W := by
  rintro ⟨σ, hσ⟩
  obtain ⟨o, ho⟩ := hW 0
  have e : W 0 = W 2 := (h1.same_outcomes (m := 0) (m' := 1) rfl).trans (h2.same_outcomes (m := 1) (m' := 2) rfl)
  exact no_joint_0_2 (σ o) ⟨hσ 0 o ho, hσ 2 o (e ▸ ho)⟩

theorem reading_true : ∀ m, reading m false true = !P1 m ∧ reading m true true = !P2 m := by decide

theorem canonical_not_deterministic {O : Type*} (f : Fin 3 → O) (h : Refines (flip wins3) (graph f)) :
    ¬ Refines (graph f) (flip wins3) :=
  no_common_coarsening f (sufficient_of_refines (flip (graph f)) P1_refines_canonical h)
    (sufficient_of_refines (flip (graph f)) P2_refines_canonical h)

theorem free_instrument_canonical :
    ∀ m π, (∃ i, π = (if reading m i true then i else !i, id)) ↔ wins3 π m := by decide

theorem unknown_reference_refines_iff {M Z O O' : Type*} (f : M → Z → O) (R' : M → O' → Prop) :
    Refines (fun m o => ∃ z, o = f m z) R' ↔
      Refines (fun p : M × Z => fun o => o = f p.1 p.2) (fun p => R' p.1) :=
  ⟨fun ⟨g, h⟩ => ⟨g, fun p _ e => h p.1 _ ⟨p.2, e⟩⟩, fun ⟨g, h⟩ => ⟨g, fun m _ ⟨z, e⟩ => h (m, z) _ e⟩⟩

theorem unknown_reference_exactRefines_ne :
    let f : Bool → Bool → Bool := fun m z => m || z
    let R' : Bool → Bool → Prop := fun m o => ∃ z, o = f m z
    ExactRefines (fun m o => ∃ z, o = f m z) R' ∧
      ¬ ExactRefines (fun p : Bool × Bool => fun o => o = f p.1 p.2) (fun p => R' p.1) := by
  refine ⟨⟨Eq, fun m o' => by simp⟩, fun h => ?_⟩
  have := congrFun (h.same_outcomes (m := (false, true)) (m' := (true, true)) rfl) false
  simp at this

end Cascade.Observation.Calibration

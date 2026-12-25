import CascadeMemory.Dynamics.Courses.ConditionTraces
import CascadeMemory.Dynamics.FutureEquivalence.Counterexamples

/-!
# Limits: traces of a condition, permission, forcing and simulation

* `Examples.BranchingLaw`: two presents with equal traces (`condTrace_eq`), so that they permit and force the same
  words, while no simulation relates the first to the second (`no_plain_sim`).  Both force the passage (`forces_both`),
  and only the first does when blocked courses count (`forcesMax_separates`).  So `ForcesMax` is not determined by the
  traces.
* `Examples.Shortcut`: under a total deterministic law two presents permit the same nonempty set of passages, yet the
  traces of one are not included in those of the other and `FutC` fails.
* `NoSimulation.plain_sim`: a simulation inside inclusion of permitted words relates two presents that no simulation
  respecting the condition relates (`NoSimulation.no_sim`).
* `Examples.endpoints_not_forces`: a word can fail to force the passage although its every endpoint is in `C` and is
  reached by some run through a present outside `C`.
* `Examples.futC_not_refl`: without determinism `FutC` can fail between a present and itself.
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Courses
open Runs
open Bisimulation (LTS)

/-! `0`: a, then b or c (via `4`); `1`: a to `2` (then only b)
or to `3` (then only c).  b leads out of the condition to `5`, d leads back to `6`, c to `7`.  The
condition is `≠ 5`.  Labels: 0 = a, 1 = b, 2 = c, 3 = d. -/
namespace Examples.BranchingLaw

def edges : List (Fin 8 × Fin 4 × Fin 8) :=
  [(0, 0, 4), (4, 1, 5), (4, 2, 7), (1, 0, 2), (1, 0, 3), (2, 1, 5), (3, 2, 7), (5, 3, 6)]

def S : LTS (Fin 8) (Fin 4) := ⟨fun l x y => (x, l, y) ∈ edges⟩
def C : Fin 8 → Prop := fun x => x ≠ 5

instance (x : Fin 8) (l : Fin 4) (y : Fin 8) : Decidable (S.step l x y) :=
  inferInstanceAs (Decidable ((x, l, y) ∈ edges))

theorem succ_1_a : ∀ z : Fin 8, (1, (0 : Fin 4), z) ∈ edges → z = 2 ∨ z = 3 := by decide
theorem no_c_from_2 : ∀ y : Fin 8, ((2 : Fin 8), (2 : Fin 4), y) ∉ edges := by decide
theorem no_b_from_3 : ∀ y : Fin 8, ((3 : Fin 8), (1 : Fin 4), y) ∉ edges := by decide

theorem no_plain_sim : ¬ ∃ r, IsSim S (fun _ => True) r ∧ r 0 1 := by
  rintro ⟨r, hr, h⟩
  obtain ⟨z, hz, h⟩ := hr.2 0 1 0 4 h (by decide)
  rcases succ_1_a z hz with rfl | rfl
  · obtain ⟨y, hy, -⟩ := hr.2 4 2 2 7 h (by decide); exact no_c_from_2 y hy
  · obtain ⟨y, hy, -⟩ := hr.2 4 3 1 5 h (by decide); exact no_b_from_3 y hy

theorem condTrace_eq : CondTrace S C 0 = CondTrace S C 1 := by
  have e {x z : Fin 8} (hx : C x) (hz : C z) : C x = C z := propext ⟨fun _ => hz, fun _ => hx⟩
  have h01 := e (x := 0) (z := 1) (by simp [C]) (by simp [C])
  refine le_antisymm (fun w v h => ?_) ?_
  · cases h with
    | nil => rw [h01]; exact .nil 1
    | cons hs h =>
      obtain rfl := (by decide : ∀ a y, S.step a 0 y → a = 0) _ _ hs
      obtain rfl := (by decide : ∀ y, S.step 0 0 y → y = 4) _ hs
      rw [h01]
      cases h with
      | nil => rw [e (x := 4) (z := 2) (by simp [C]) (by simp [C])]; exact .cons (by decide) (.nil 2)
      | cons hs h =>
        rcases (by decide : ∀ a y, S.step a 4 y → S.step a 2 y ∨ S.step a 3 y) _ _ hs with hs | hs
        · rw [e (x := 4) (z := 2) (by simp [C]) (by simp [C])]; exact .cons (y := 2) (by decide) (.cons hs h)
        · rw [e (x := 4) (z := 3) (by simp [C]) (by simp [C])]; exact .cons (y := 3) (by decide) (.cons hs h)
  · refine condTrace_of_sim (r := fun x z => x = z ∨ (x, z) ∈ [((1 : Fin 8), (0 : Fin 8)), (2, 4), (3, 4)])
      ⟨by simp only [C]; decide, fun x z a x' h hs => ?_⟩ (by decide)
    rcases h with rfl | h
    · exact ⟨x', hs, .inl rfl⟩
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨rfl, h⟩ := (by decide : ∀ a y, S.step a 1 y → a = 0 ∧ (y = 2 ∨ y = 3)) _ _ hs
        rcases h with rfl | rfl <;> exact ⟨4, by decide, by simp⟩
      · exact ⟨x', (by decide : ∀ a y, S.step a 2 y → S.step a 4 y) _ _ hs, .inl rfl⟩
      · exact ⟨x', (by decide : ∀ a y, S.step a 3 y → S.step a 4 y) _ _ hs, .inl rfl⟩

theorem forcesMax_separates : ForcesMax S C 0 [0, 1, 3] ∧ ¬ ForcesMax S C 1 [0, 1, 3] := by
  constructor
  · intro v h
    cases h with
    | block h => exact (h 4 (by decide)).elim
    | cons hs h =>
      obtain rfl := (by decide : ∀ y, S.step 0 0 y → y = 4) _ hs
      cases h with
      | block h => exact (h 5 (by decide)).elim
      | cons hs h =>
        obtain rfl := (by decide : ∀ y, S.step 1 4 y → y = 5) _ hs
        cases h with
        | block h => exact (h 6 (by decide)).elim
        | cons hs h =>
          obtain rfl := (by decide : ∀ y, S.step 3 5 y → y = 6) _ hs
          cases h; exact ⟨⟨_, by simp, fun h : C 5 => h rfl⟩, by simp [C]⟩
  · intro h
    simpa [Passes, C] using h _ (.cons (y := 3) (by decide) (.block (by decide)))

theorem forces_both : Forces S C 0 [0, 1, 3] ∧ Forces S C 1 [0, 1, 3] := by
  have h : Forces S C 0 [0, 1, 3] := forcesMax_separates.1.forces (z := 6)
    (.cons (y := 4) (by decide) (.cons (y := 5) (by decide) (.cons (by decide) (.nil _))))
  exact ⟨h, by rw [forces_iff, ← condTrace_eq, ← forces_iff]; exact h⟩

end Examples.BranchingLaw

namespace Examples.Shortcut

/-- `0 → 1 → 2 → 3` and `4 → 5 → 2`, with `3` staying put.  The condition fails at `2` and `5`. -/
def S : LTS (Fin 6) Unit := ⟨fun _ x y => y = (![1, 2, 3, 3, 5, 2] : Fin 6 → Fin 6) x⟩
def C : Fin 6 → Prop := fun x => x ≠ 2 ∧ x ≠ 5

theorem total_deterministic : Total S ∧ Deterministic S :=
  ⟨fun _ _ => ⟨_, rfl⟩, fun _ _ _ _ h h' => h.trans h'.symm⟩

theorem permits_eq_not_condTrace_le :
    Permits S C 0 = Permits S C 4 ∧ Permits S C 0 [(), (), ()] ∧ ¬ FutC S C 0 4 ∧
      ¬ CondTrace S C 0 ≤ CondTrace S C 4 := by
  have h3 : ∀ w, Run S 3 w 3 := fun w => by
    induction w with
    | nil => exact .nil 3
    | cons _ _ ih => exact .cons rfl ih
  have p0 : ∀ w, Permits S C 0 w ↔ 3 ≤ w.length := fun w => by
    constructor
    · rintro ⟨u, u', y, z, rfl, hu, hy, hv, hz⟩
      match u, u', hu, hv with
      | [], _, .nil _, _ => simp [C] at hy
      | [_], _, .cons rfl (.nil _), _ => simp [C] at hy
      | [_, _], [], _, .nil _ => exact (hy hz).elim
      | [_, _], _ :: _, _, _ => simp
      | _ :: _ :: _ :: _, _, _, _ => simp
    · match w with
      | _ :: _ :: _ :: w => exact fun _ => ⟨[(), ()], () :: w, 2, 3, rfl, .cons rfl (.cons rfl (.nil _)), by simp [C],
          .cons rfl (h3 w), by simp [C]⟩
      | [] | [_] | [_, _] => simp
  have p4 : ∀ w, Permits S C 4 w ↔ 3 ≤ w.length := fun w => by
    constructor
    · rintro ⟨u, u', y, z, e, hu, hy, hv, hz⟩
      have hr := hu.append hv
      rw [← e] at hr
      match w, hr with
      | [], .nil _ =>
        obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.1 e.symm
        cases hu
        exact (hy hz).elim
      | [_], .cons rfl (.nil _) => simp [C] at hz
      | [_, _], hr =>
        obtain rfl := run_unique total_deterministic.2 hr (.cons rfl (.cons rfl (.nil _)))
        simp [C] at hz
      | _ :: _ :: _ :: _, _ => simp
    · match w with
      | _ :: _ :: _ :: w => exact fun _ => ⟨[()], () :: () :: w, 5, 3, rfl, .cons rfl (.nil _), by simp [C],
          .cons rfl (.cons rfl (h3 w)), by simp [C]⟩
      | [] | [_] | [_, _] => simp
  have h0 : Run S 0 [()] 1 := .cons rfl (.nil _)
  have h4 : Run S 4 [()] 5 := .cons rfl (.nil _)
  refine ⟨funext fun w => propext ((p0 w).trans (p4 w).symm), (p0 _).2 le_rfl, fun h => ?_, fun h => ?_⟩
  · simpa [C] using h _ _ _ h0 h4
  · obtain ⟨v, hv, -, hl⟩ := exists_condTrace (C := C) (.nil 0) h0
    obtain ⟨z, hz, hl', -⟩ := (h _ _ hv).exists_run
    obtain rfl := run_unique total_deterministic.2 h4 hz
    simp [hl, C] at hl'

end Examples.Shortcut

theorem Examples.endpoints_not_forces :
    ∃ (S : LTS Bool Bool) (C : Bool → Prop) (x : Bool) (w : List Bool), (∃ z, Run S x w z) ∧
      (∀ z, Run S x w z → C z ∧ ∃ u u' y, w = u ++ u' ∧ Run S x u y ∧ ¬ C y ∧ Run S y u' z) ∧ ¬ Forces S C x w := by
  refine ⟨⟨fun a x y => if a then y = true else x = true⟩, (· = true), true, [false, true],
    ⟨true, .cons (y := true) rfl (.cons rfl (.nil _))⟩, fun z h => ?_, fun h => h.2.2 ⟨true, ?_⟩⟩
  · obtain ⟨y, -, h⟩ := Run.cons_iff.1 h
    obtain ⟨z, rfl, h⟩ := Run.cons_iff.1 h
    cases h
    exact ⟨rfl, [false], [true], false, rfl, .cons rfl (.nil _), by simp, .cons rfl (.nil _)⟩
  · exact .cons rfl (y := true) rfl (.cons rfl (y := true) rfl (.nil rfl))

theorem Examples.futC_not_refl : ∃ (S : LTS Bool Unit) (C : Bool → Prop),
    ¬ FutC S C true true :=
  ⟨⟨fun _ _ _ => True⟩, (· = true), fun h => by
    simpa using h [()] true false (.cons trivial (.nil _)) (.cons trivial (.nil _))⟩

end Cascade.Dynamics.Courses

namespace Cascade.Dynamics.FutureEquivalence.Counterexamples
open Courses

theorem NoSimulation.plain_sim :
    ∃ r, IsSim S (fun _ => True) r ∧ (r ≤ fun x z => Permits S C x ≤ Permits S C z) ∧ r 0 4 := by
  refine ⟨fun x z => (x, z) ∈ [((0 : Fin 6), (4 : Fin 6)), (1, 5), (2, 2), (3, 2)],
    ⟨fun _ _ _ => Iff.rfl, ?_⟩, ?_, by simp⟩
  · intro x z a x' h hs
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain rfl := step0 hs; exact ⟨5, by simp [S], by simp⟩
    · rcases step1 hs with rfl | rfl <;> exact ⟨2, by simp [S], by simp⟩
    · exact (dead2 _ _ hs).elim
    · exact (dead3 _ _ hs).elim
  · intro x z h w hw
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact permits_incl w hw
    · obtain ⟨u, v, y, z, rfl, hu, hy, hv, hz⟩ := hw
      have := perm0 ⟨() :: u, v, y, z, rfl, .cons (by simp [S]) hu, hy, hv, hz⟩
      rw [show u ++ v = [()] from (List.cons.inj this).2]
      exact ⟨[], [()], 5, 2, rfl, .nil _, by simp [C], .cons (by simp [S]) (.nil _), by simp [C]⟩
    · exact hw
    · obtain ⟨u, v, y, z, -, hu, -, hv, hz⟩ := hw
      obtain ⟨-, rfl⟩ := run_dead dead3 hu
      obtain ⟨-, rfl⟩ := run_dead dead3 hv
      simp [C] at hz

end Cascade.Dynamics.FutureEquivalence.Counterexamples

import CascadeMemory.Inquiry.DisturbingTests.DisturbingSteps
import Mathlib.Basic.Rel

/-!
# Grounds admitted, withdrawn and corrected among steps

A relation `H` of originals and current states changes by composition with a relation of states, for a test with its
reading (`step_eq_comp`) and for a whole run (`run_eq_comp`). A ground about the original commutes with all such
compositions (`adm_comp`), so in any history its place does not matter (`replay_insert`), and the relation after a
history is the one computed from its steps alone, restricted to the originals that satisfy all its grounds
(`replay_eq`).

A ground about the current state moves back across a test as the condition that the test's effect makes it true
(`filtCur_step`). It can be exchanged for one about the original exactly when what is known of each original settles
whether the ground holds (`filtCur_eq_adm_iff`). Under deterministic tests started from the diagonal the ground is
pulled back through the tests performed before it (`run_filtCur_run`).

The relation after a step does not determine the relation recomputed under a revised reading law: that depends on the
performed tests, their readings and the relation before them (`Examples.recompute_needs`). Read with laws `r'` and `T'`,
the logs of tests and readings admit every course of `r` and `T` exactly when `r' = r` and `T' = T`
(`DisturbingSteps.account_iff`). A command that makes a condition true and one that leaves it alone can give the same
readings of a flag; learning that the condition holds now adds nothing in the first model, and in the second shows that
it held originally (`Examples.command_and_flag`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests

open Histories.Records (adm)
open scoped SetRel

namespace GroundStep

variable {F X Y : Type*}

theorem step_eq_comp (r : X → Y) (T : X → X) (y : Y) (H : SetRel F X) :
    step r T y H = H ○ {p : X × X | r p.1 = y ∧ p.2 = T p.1} := by
  ext ⟨f, x⟩
  simp only [step, SetRel.mem_comp, Set.mem_ofPred_eq, Prod.exists, Prod.mk.injEq]
  exact ⟨fun ⟨_, x, h, hy, hf, hx⟩ => ⟨x, hf ▸ h, hy, hx⟩, fun ⟨x, h, hy, hx⟩ => ⟨f, x, h, hy, rfl, hx⟩⟩

theorem adm_comp (G : Set F) (H : SetRel F X) (ρ : SetRel X X) : adm G (H ○ ρ) = SetRel.comp (adm G H) ρ := by
  ext ⟨f, x⟩
  simp only [adm, SetRel.mem_comp, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨x, h, hx⟩, hf⟩ => ⟨x, ⟨h, hf⟩, hx⟩, fun ⟨x, ⟨h, hf⟩, hx⟩ => ⟨⟨x, h, hx⟩, hf⟩⟩

/-- Go through a history of grounds about the original (`inl`) and steps (`inr`), starting from `H`. -/
def replay (H : SetRel F X) (l : List (Set F ⊕ SetRel X X)) : SetRel F X :=
  l.foldl (fun K e => e.elim (adm · K) (K ○ ·)) H

theorem adm_replay (G : Set F) (H : SetRel F X) (l : List (Set F ⊕ SetRel X X)) :
    adm G (replay H l) = replay (adm G H) l := by
  induction l generalizing H with
  | nil => rfl
  | cons e l ih =>
    cases e with
    | inl G' => exact (ih _).trans (congrArg (replay · l) (Set.ext fun _ => and_right_comm))
    | inr ρ => exact (ih _).trans (congrArg (replay · l) (adm_comp G H ρ))

theorem replay_insert (H : SetRel F X) (l₁ l₂ : List (Set F ⊕ SetRel X X)) (G : Set F) :
    replay H (l₁ ++ .inl G :: l₂) = adm G (replay H (l₁ ++ l₂)) := by
  simp only [replay, List.foldl_append, List.foldl_cons]
  exact (adm_replay G _ l₂).symm

theorem replay_eq (H : SetRel F X) (l : List (Set F ⊕ SetRel X X)) :
    replay H l = {p ∈ (l.filterMap Sum.getRight?).foldl (· ○ ·) H | ∀ G, .inl G ∈ l → p.1 ∈ G} := by
  induction l generalizing H with
  | nil => simp [replay]
  | cons e l ih =>
    cases e with
    | inl G =>
      rw [← List.nil_append (.inl G :: l), replay_insert, List.nil_append, ih]
      ext p
      simp [adm, List.filterMap_cons, and_assoc, and_comm]
    | inr ρ => simpa [replay] using ih (H ○ ρ)

theorem filtCur_step (r : X → Y) (T : X → X) (G : Set X) (y : Y) (H : SetRel F X) :
    filtCur G (step r T y H) = step r T y (filtCur (T ⁻¹' G) H) := by
  ext p
  constructor
  · rintro ⟨⟨q, hq, hy, rfl⟩, hG⟩
    exact ⟨q, ⟨hq, hG⟩, hy, rfl⟩
  · rintro ⟨q, ⟨hq, hG⟩, hy, rfl⟩
    exact ⟨⟨q, hq, hy, rfl⟩, hG⟩

theorem filtCur_eq_adm_iff (H : SetRel F X) (G : Set X) :
    (∃ G', filtCur G H = adm G' H) ↔ ∀ f x x', (f, x) ∈ H → (f, x') ∈ H → x ∈ G → x' ∈ G := by
  constructor
  · rintro ⟨G', h⟩ f x x' hx hx' hG
    have h₁ : (f, x) ∈ adm G' H := h ▸ ⟨hx, hG⟩
    have h₂ : (f, x') ∈ filtCur G H := h ▸ ⟨hx', h₁.2⟩
    exact h₂.2
  · refine fun h => ⟨{f | ∃ x ∈ G, (f, x) ∈ H}, Set.ext fun ⟨f, x⟩ => ?_⟩
    exact ⟨fun ⟨hx, hG⟩ => ⟨hx, x, hG, hx⟩, fun ⟨hx, x', hG, hx'⟩ => ⟨hx, h f x' x hx' hx hG⟩⟩

end GroundStep

namespace DisturbingSteps
open GroundStep (filtCur adm_comp)
open AdaptivePlans (after)

variable {E X Y Z : Type*} (r : E → X → Y) (T : E → X → X)

theorem run_eq_comp {F : Type*} (es : List (E × Y)) (H : SetRel F X) :
    run r T es H =
      H ○ {p : X × X | reads r T (es.map Prod.fst) p.1 = es.map Prod.snd ∧ p.2 = after T (es.map Prod.fst) p.1} := by
  ext ⟨f, x⟩
  rw [mem_run_iff]
  exact ⟨fun ⟨⟨_, x⟩, h, hf, h'⟩ => ⟨x, by subst hf; exact h, h'⟩, fun ⟨x, h, h'⟩ => ⟨(f, x), h, rfl, h'⟩⟩

theorem run_filtCur_run (es es' : List (E × Y)) (G : Set X) :
    run r T es' (filtCur G (run r T es diag)) = adm (after T (es.map Prod.fst) ⁻¹' G) (run r T (es ++ es') diag) := by
  have happ : ∀ H : Set (X × X), run r T (es ++ es') H = run r T es' (run r T es H) := by
    induction es with
    | nil => exact fun _ => rfl
    | cons e es ih => exact fun H => ih _
  have h : filtCur G (run r T es diag) = adm (after T (es.map Prod.fst) ⁻¹' G) (run r T es diag) :=
    Set.ext fun ⟨a, x⟩ => and_congr_right fun hp => by simp [current_eq_eff r T hp]
  rw [h, happ, run_eq_comp r T es', run_eq_comp r T es', adm_comp]

theorem determined_adm_run_iff (es : List (E × Y)) (G : Set X) (f : X → Z) :
    Determined (adm G (run r T es diag)) (before f) ↔
      ∀ a ∈ G, ∀ b ∈ G, reads r T (es.map Prod.fst) a = es.map Prod.snd →
        reads r T (es.map Prod.fst) b = es.map Prod.snd → f a = f b := by
  constructor
  · intro h a ha b hb hra hrb
    exact h (a, _) ⟨(mem_run_diag_iff r T es a _).2 ⟨hra, rfl⟩, ha⟩
      (b, _) ⟨(mem_run_diag_iff r T es b _).2 ⟨hrb, rfl⟩, hb⟩
  · rintro h ⟨a, x⟩ ⟨hp, ha⟩ ⟨b, x'⟩ ⟨hq, hb⟩
    exact h a ha b hb ((mem_run_diag_iff r T es a x).1 hp).1 ((mem_run_diag_iff r T es b x').1 hq).1

theorem account_iff (r' : E → X → Y) (T' : E → X → X) :
    (∀ es x, (x, after T es x) ∈ run r' T' (es.zip (reads r T es x)) diag) ↔ r' = r ∧ T' = T := by
  constructor
  · intro h
    have h e x := (mem_run_diag_iff r' T' _ x _).1 (h [e] x)
    simp only [reads, AdaptivePlans.Model.run, AdaptivePlans.preset, List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, List.map_nil, after, List.cons.injEq,
      and_true] at h
    exact ⟨funext₂ fun e x => (h e x).1, funext₂ fun e x => (h e x).2.symm⟩
  · rintro ⟨rfl, rfl⟩ es x
    have hl := reads_length r' T' es x
    rw [mem_run_diag_iff, List.map_fst_zip (by omega), List.map_snd_zip (by omega)]
    exact ⟨rfl, rfl⟩

end DisturbingSteps

namespace Examples

theorem recompute_needs :
    let step := GroundStep.step (F := Bool) (X := Bool) (Y := Bool)
    let zero : Bool → Bool := fun _ => false
    (∃ H H' : Set (Bool × Bool), step id zero true H = step id zero true H' ∧
      step not zero true H ≠ step not zero true H') ∧
    (∃ H y y', step id zero y H = step id zero y' H ∧ step (fun _ => true) zero y H ≠ step (fun _ => true) zero y' H) ∧
    (∃ r r' : Bool → Bool → Bool, ∃ H, step (r true) zero true H = step (r false) zero true H ∧
      step (r' true) zero true H ≠ step (r' false) zero true H) ∧
    (∃ H, step id id true H = step id id true (step id id true H) ∧
      step not id true H ≠ step id id true (step not id true H)) ∧
    (∃ (r r' : Bool → Bool) (H : Set (Bool × Bool)), step r zero true H = step r' zero true H ∧
      {x | r x = true} ≠ {x | r' x = true}) ∧
    ∃ (l l' r' : Bool → Bool) (y y' : Bool), {x | l x = y} = {x | l' x = y'} ∧ {x | r' x = y} ≠ {x | r' x = y'} := by
  intro step zero
  have ne {S S' : Set (Bool × Bool)} (p) (h : p ∈ S) (h' : p ∉ S') : S ≠ S' := fun e => h' (e ▸ h)
  refine ⟨⟨{(true, true), (false, false)}, {(true, true)}, ?_, ne (false, false) ?_ ?_⟩,
    ⟨{(true, true), (true, false)}, true, false, ?_, ne (true, false) ?_ ?_⟩,
    ⟨fun _ => id, fun e => if e then id else not, {(true, true)}, rfl, ne (true, false) ?_ ?_⟩,
    ⟨{(true, true), (false, false)}, ?_, ne (false, false) ?_ ?_⟩,
    ⟨id, fun _ => true, {(true, true)}, ?_, fun h => ?_⟩,
    ⟨id, not, id, true, false, by ext x; cases x <;> simp, fun h => by simpa using Set.ext_iff.1 h true⟩⟩
  all_goals first
    | (ext ⟨a, b⟩; cases a <;> cases b <;> simp [step, zero, GroundStep.step])
    | simp [step, zero, GroundStep.step]
    | simpa using Set.ext_iff.1 h false

theorem command_and_flag :
    let r : Bool → Bool → Bool := fun e x => !e || x
    let T : Bool → Bool → Bool := fun e x => !e || x
    let r' : Bool → Bool → Bool := fun _ _ => true
    let T' : Bool → Bool → Bool := fun _ x => x
    (∀ x, DisturbingSteps.reads r T [false, true] x = DisturbingSteps.reads r' T' [false, true] x) ∧
    DisturbingSteps.run r T [(false, true), (true, true)] DisturbingSteps.diag = {p | p.2 = true} ∧
    DisturbingSteps.run r' T' [(false, true), (true, true)] DisturbingSteps.diag = DisturbingSteps.diag ∧
    GroundStep.filtCur {x | x = true} (DisturbingSteps.run r T [(false, true), (true, true)] DisturbingSteps.diag) =
      DisturbingSteps.run r T [(false, true), (true, true)] DisturbingSteps.diag ∧
    GroundStep.filtCur {x | x = true} (DisturbingSteps.run r' T' [(false, true), (true, true)] DisturbingSteps.diag) =
      {(true, true)} ∧
    DisturbingSteps.run r' T [(false, true), (true, true)] DisturbingSteps.diag = {p | p.2 = true} := by
  intro r T r' T'
  have h : DisturbingSteps.run r T [(false, true), (true, true)] DisturbingSteps.diag = {p | p.2 = true} := by
    ext ⟨a, b⟩
    rw [DisturbingSteps.mem_run_diag_iff]
    simp [r, T, DisturbingSteps.reads, AdaptivePlans.Model.run, AdaptivePlans.preset, AdaptivePlans.after]
  have h' : DisturbingSteps.run r' T' [(false, true), (true, true)] DisturbingSteps.diag = DisturbingSteps.diag := by
    ext ⟨a, b⟩
    rw [DisturbingSteps.mem_run_diag_iff]
    simp [r', T', DisturbingSteps.reads, AdaptivePlans.Model.run, AdaptivePlans.preset, AdaptivePlans.after,
      DisturbingSteps.diag]
  refine ⟨by decide, h, h', ?_, ?_, ?_⟩
  · rw [h]
    exact Set.ext fun _ => and_self_iff
  · rw [h']
    ext ⟨a, b⟩
    cases a <;> cases b <;> simp [GroundStep.filtCur, DisturbingSteps.diag]
  · ext ⟨a, b⟩
    rw [DisturbingSteps.mem_run_diag_iff]
    simp [r', T, DisturbingSteps.reads, AdaptivePlans.Model.run, AdaptivePlans.preset, AdaptivePlans.after]

end Examples

end Cascade.Inquiry.DisturbingTests

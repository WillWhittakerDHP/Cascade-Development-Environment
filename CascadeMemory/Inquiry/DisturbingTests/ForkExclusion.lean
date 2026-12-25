import CascadeMemory.Inquiry.DisturbingTests.DecisionCounts
import Mathlib.Data.List.ReduceOption

/-!
# When fixed lists replace strategies at every position

Finitely many tests that alter no reading exclude forks at every position
(`Model.fixed_of_pointwise_of_read_effect`). If only the effects are known, and
the readings may be anything, it is enough that one list of tests links, for each test and each two states,
whatever the test could meet after any other course (`fixed_of_linked`). This is also necessary once the states
may carry an inert mode that one more harmless test reads (`fixed_of_adaptive_iff_linked`). Without such a mode it
is not: two constant effects on two states exclude forks under all readings, and no list links
(`linked_not_necessary`).

On the states themselves the exact condition is `fixed_of_adaptive_iff_forced`. Give each list a pair of states it
is to leave together, and let each test join only what these failures force it to join. Forks are excluded iff,
for every such choice and every first test, some reading of that test leaves no list that separates all the pairs
still open.

A fork that can be reached need not make a strategy necessary at the start, even if the test that selects at the
fork would, performed first, spend every way of settling the question (`Display`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans

open Relation

variable {X E Y : Type}

namespace Model
variable (M : Model X E Y)

theorem run_preset_eq_iff (w : List E) (x x' : X) :
    M.run (preset w) x = M.run (preset w) x' ↔
      ∀ p e, p ++ [e] <+: w → M.read e (M.final p x) = M.read e (M.final p x') := by
  induction w generalizing x x' with
  | nil => simp [preset, run]
  | cons a w ih =>
    rw [run_preset_cons, run_preset_cons, List.cons.injEq, ih]
    constructor
    · rintro ⟨h0, h⟩ p e hp
      cases p with
      | nil => simp_all [final]
      | cons b p =>
        obtain rfl := (List.cons_prefix_cons.1 hp).1
        exact h p e (List.cons_prefix_cons.1 hp).2
    · intro h
      exact ⟨h [] a (by simp), fun p e hp => h (a :: p) e (List.cons_prefix_cons.2 ⟨rfl, hp⟩)⟩

theorem run_eq_of_read_final (t : Tree E Y) {x x' : X}
    (h : ∀ p e, M.read e (M.final p x) = M.read e (M.final p x')) : M.run t x = M.run t x' := by
  induction t generalizing x x' with
  | done => rfl
  | ask e k ih =>
    have h0 : M.read e x = M.read e x' := h [] e
    simp only [run, h0, ih _ fun p e' => h (e :: p) e']

end Model

/-- Tests with the effects `eff` and any readings, on states that carry a mode no test changes, together with one
harmless test `none` that reads the mode alone. -/
def withModes {I : Type} (eff : E → X → X) (mode : I → Y) (read : E → I × X → Y) : Model (I × X) (Option E) Y where
  read | none, z => mode z.1 | some e, z => read e z
  effect | none, z => z | some e, z => (z.1, eff e z.2)

/-- The states that test `e` meets when the list `w` is performed on `x` (left) and on `x'` (right), each time
joined to one another. Readings of `e` that do not tell `x` from `x'` during `w` are constant on what this links. -/
def Linked (eff : E → X → X) (w : List E) (e : E) (x x' : X) : X ⊕ X → X ⊕ X → Prop :=
  EqvGen fun a b => ∃ p, p ++ [e] <+: w ∧ a = .inl (after eff p x) ∧ b = .inr (after eff p x')

private theorem final_withModes {I : Type} (eff : E → X → X) (mode : I → Y) (read : E → I × X → Y) (p : List (Option E))
    (z : I × X) : (withModes eff mode read).final p z = (z.1, after eff p.reduceOption z.2) := by
  induction p generalizing z with
  | nil => rfl
  | cons a p ih => cases a <;> exact ih _

private theorem reduceOption_map_some (p : List E) : (p.map some).reduceOption = p := by simp [List.reduceOption]

theorem fixed_of_adaptive_iff_linked (eff : E → X → X) :
    (∀ (I Y : Type) (mode : I → Y) (read : E → I × X → Y) (D : Pairs (I × X)),
        (withModes eff mode read).adaptive D → (withModes eff mode read).fixed D) ↔
      ∃ w : List E, ∀ e p x x', Linked eff w e x x' (.inl (after eff p x)) (.inr (after eff p x')) := by
  constructor
  · intro H
    by_contra hn
    push Not at hn
    choose e p x x' h using hn
    let G (w : List E) := Linked eff w (e w) (x w) (x' w) (.inl (after eff (p w) (x w)))
    obtain ⟨v, hv⟩ := H (List E × Bool) (List E ⊕ Prop) (fun i => .inl i.1)
      (fun a z => .inr (a = e z.1.1 ∧ G z.1.1 (if z.1.2 then .inr z.2 else .inl z.2)))
      (fun a b => ∃ w, a = ((w, false), x w) ∧ b = ((w, true), x' w))
      ⟨.ask none (Sum.elim (fun w => preset ((p w ++ [e w]).map some)) fun _ => .done ()), by
        rintro _ _ ⟨w, rfl, rfl⟩ heq
        have := ((Model.run_preset_eq_iff _ _ _ _).1 (List.cons.inj heq).2) ((p w).map some) (some (e w)) (by simp)
        rw [final_withModes, final_withModes, reduceOption_map_some] at this
        have hg := (Sum.inr.inj this).mp ⟨rfl, EqvGen.refl _⟩
        exact h w hg.2⟩
    refine hv _ _ ⟨v.reduceOption, rfl, rfl⟩ ((Model.run_preset_eq_iff _ _ _ _).2 fun q a hq => ?_)
    rw [final_withModes, final_withModes]
    cases a with
    | none => rfl
    | some a =>
      refine congrArg Sum.inr (propext (and_congr_right fun ha => ?_))
      have hp : q.reduceOption ++ [e v.reduceOption] <+: v.reduceOption := by
        obtain ⟨s, rfl⟩ := hq
        exact ⟨s.reduceOption, by rw [← show a = e _ from ha]; simp [List.reduceOption_append]⟩
      have hl : Linked eff v.reduceOption (e v.reduceOption) (x v.reduceOption) (x' v.reduceOption) _ _ :=
        .rel _ _ ⟨q.reduceOption, hp, rfl, rfl⟩
      exact ⟨fun g => g.trans _ _ _ hl, fun g => g.trans _ _ _ (hl.symm _ _)⟩
  · rintro ⟨w, hw⟩ I Y mode read D ⟨t, ht⟩
    refine ⟨none :: w.map some, fun a b hd heq => ht a b hd (Model.run_eq_of_read_final _ t fun p e => ?_)⟩
    rw [Model.run_preset_eq_iff] at heq
    rw [final_withModes, final_withModes]
    cases e with
    | none => exact heq [] none (by simp)
    | some e =>
      have key : ∀ u v, Linked eff w e a.2 b.2 u v →
          Sum.elim (fun z => read e (a.1, z)) (fun z => read e (b.1, z)) u =
            Sum.elim (fun z => read e (a.1, z)) (fun z => read e (b.1, z)) v := by
        intro u v huv
        induction huv with
        | rel _ _ h =>
          obtain ⟨q, ⟨s, rfl⟩, rfl, rfl⟩ := h
          have := heq (none :: q.map some) (some e) ⟨s.map some, by simp⟩
          rw [final_withModes, final_withModes] at this
          rwa [List.reduceOption_cons_of_none, reduceOption_map_some] at this
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
      exact key _ _ (hw e p.reduceOption a.2 b.2)

private theorem run_mk_eq_iff (read : E → X → Y) (eff : E → X → X) (w : List E) (x x' : X) :
    (Model.mk read eff).run (preset w) x = (Model.mk read eff).run (preset w) x' ↔
      ∀ p e, p ++ [e] <+: w → read e (after eff p x) = read e (after eff p x') :=
  Model.run_preset_eq_iff _ w x x'

/-- What test `e` must fail to tell apart if every list `w` is to leave `x w` and `x' w` together. -/
def Forced (eff : E → X → X) (x x' : List E → X) (e : E) : X → X → Prop :=
  EqvGen fun a b => ∃ w p, p ++ [e] <+: w ∧ a = after eff p (x w) ∧ b = after eff p (x' w)

theorem fixed_of_adaptive_iff_forced (eff : E → X → X) :
    (∀ (Y : Type) (read : E → X → Y) (D : Pairs X),
        (Model.mk read eff).adaptive D → (Model.mk read eff).fixed D) ↔
      ∀ (x x' : List E → X) (a : E), ∃ u, ∀ v : List E, ∃ w,
        Forced eff x x' a u (x w) ∧ Forced eff x x' a u (x' w) ∧
          ∀ p e, p ++ [e] <+: v → Forced eff x x' e (after eff (a :: p) (x w)) (after eff (a :: p) (x' w)) := by
  constructor
  · intro H x x' a
    by_contra hn
    push Not at hn
    choose v hv using hn
    have hr : ∀ {e b c}, Forced eff x x' e b = Forced eff x x' e c ↔ Forced eff x x' e b c := fun {e b c} =>
      ⟨fun h => h ▸ EqvGen.refl _, fun h => funext fun _ => propext ⟨(h.symm _ _).trans _ _ _, h.trans _ _ _⟩⟩
    obtain ⟨w, hw⟩ := H (X → Prop) (Forced eff x x') (fun b c => ∃ w, b = x w ∧ c = x' w) (by
      classical
      refine ⟨.ask a fun y => if h : ∃ u, Forced eff x x' a u = y then preset (v h.choose) else .done (), ?_⟩
      refine (Model.ask_iff _ _ _ _).2 ?_
      rintro y _ _ ⟨_, _, ⟨w, rfl, rfl⟩, h1, h2, rfl, rfl⟩ heq
      have h : ∃ u, Forced eff x x' a u = y := ⟨_, h1⟩
      rw [dif_pos h, run_mk_eq_iff] at heq
      obtain ⟨p, e, hp, hne⟩ := hv h.choose w (hr.1 (h.choose_spec.trans h1.symm)) (hr.1 (h.choose_spec.trans h2.symm))
      exact hne (hr.1 (heq p e hp)))
    exact hw _ _ ⟨w, rfl, rfl⟩ ((run_mk_eq_iff _ _ _ _ _).2 fun p e hp =>
      hr.2 (.rel _ _ ⟨w, p, hp, rfl, rfl⟩))
  · intro H Y read D hD
    by_contra hf
    obtain ⟨C, -, hC, a, ha⟩ := (Model.mk read eff).last_choice hD hf
    have hn : ∀ w, ∃ b c, C b c ∧ (Model.mk read eff).run (preset w) b = (Model.mk read eff).run (preset w) c := by
      intro w
      by_contra h
      push Not at h
      exact hC ⟨w, h⟩
    choose x x' hx heq using hn
    have hr : ∀ {e b c}, Forced eff x x' e b c → read e b = read e c := by
      intro e b c h
      induction h with
      | rel _ _ h =>
        obtain ⟨w, p, hp, rfl, rfl⟩ := h
        exact (run_mk_eq_iff _ _ _ _ _).1 (heq w) p e hp
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
    obtain ⟨u, hu⟩ := H x x' a
    obtain ⟨v, hv⟩ := ha (read a u)
    obtain ⟨w, h1, h2, h3⟩ := hu v
    exact hv _ _ ⟨_, _, hx w, (hr h1).symm, (hr h2).symm, rfl, rfl⟩
      ((run_mk_eq_iff _ _ _ _ _).2 fun p e hp => hr (h3 p e hp))

theorem fixed_of_linked {eff : E → X → X} {w : List E}
    (hw : ∀ e p x x', Linked eff w e x x' (.inl (after eff p x)) (.inr (after eff p x')))
    (read : E → X → Y) {D : Pairs X} (hD : (Model.mk read eff).adaptive D) : (Model.mk read eff).fixed D := by
  refine (fixed_of_adaptive_iff_forced eff).2 (fun x x' a => ⟨x w, fun v => ⟨w, .refl _, ?_⟩⟩) Y read D hD
  have key : ∀ e b c, Linked eff w e (x w) (x' w) b c →
      Forced eff x x' e (Sum.elim id id b) (Sum.elim id id c) := by
    intro e b c h
    induction h with
    | rel _ _ h =>
      obtain ⟨p, hp, rfl, rfl⟩ := h
      exact .rel _ _ ⟨w, p, hp, rfl, rfl⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact ih.symm _ _
    | trans _ _ _ _ _ h1 h2 => exact h1.trans _ _ _ h2
  exact ⟨key _ _ _ (hw a [] _ _), fun p e _ => key _ _ _ (hw e (a :: p) _ _)⟩

theorem linked_not_necessary :
    (∀ (Y : Type) (read : Bool → Bool → Y) (D : Pairs Bool),
        (Model.mk read fun e _ => e).adaptive D → (Model.mk read fun e _ => e).fixed D) ∧
      ¬ ∃ w : List Bool, ∀ e p x x', Linked (fun e _ => e) w e x x'
        (.inl (after (fun e _ => e) p x)) (.inr (after (fun e _ => e) p x')) := by
  constructor
  · rintro Y read D ⟨t, ht⟩
    have nd : ∀ x x', D x x' → x ≠ x' := by rintro x _ hd rfl; exact ht x x hd rfl
    by_cases hs : ∃ e, read e true ≠ read e false
    · obtain ⟨e, he⟩ := hs
      refine ⟨[e], fun x x' hd heq => ?_⟩
      have := nd x x' hd
      cases x <;> cases x' <;> simp_all [Model.run, preset, eq_comm]
    · push Not at hs
      refine ⟨[], fun x x' hd _ => ht x x' hd ?_⟩
      have hr : ∀ e, read e x = read e x' := by intro e; cases x <;> cases x' <;> simp [hs]
      cases t with
      | done => rfl
      | ask e k => simp only [Model.run, hr e]
  · rintro ⟨w, hw⟩
    obtain ⟨e, he⟩ : ∃ e, w.head? ≠ some e := by
      cases h : w.head? with
      | none => exact ⟨true, by simp⟩
      | some a => exact ⟨!a, by simp⟩
    have inv : ∀ u v, Linked (fun e _ => e) w e false true u v → Sum.elim id id u = Sum.elim id id v := by
      intro u v huv
      induction huv with
      | rel _ _ h =>
        obtain ⟨p, ⟨s, hs⟩, rfl, rfl⟩ := h
        rcases List.eq_nil_or_concat p with rfl | ⟨q, a, rfl⟩
        · subst hs; simp at he
        · simp [after]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ a b => exact a.trans b
    simpa [after] using inv _ _ (hw e [] false true)

/-! ## A display that goes blank

A state is (display lit, mode, bit). The display shows the bit while lit, and every other test blanks it. `null`
does nothing else. `mode` reads the mode, and clears the bit if the display was still lit. `bit j` reads the bit
unless the mode is `j`, and clears it. The question is the bit. Performing `mode` first takes every lit state to an
unlit one, and after either reading no strategy settles the question (`mode_leaves_family_and_loses`). -/

namespace Display

inductive Test | display | null | mode | bit (j : Bool)

def model : Model (Bool × Bool × Bool) Test Bool where
  read
    | .display, (l, _, b) => l && b
    | .null, _ => false
    | .mode, (_, m, _) => m
    | .bit j, (_, m, b) => (m != j) && b
  effect
    | .display, x => x
    | .null, (_, m, b) => (false, m, b)
    | .mode, (l, m, b) => (false, m, !l && b)
    | .bit _, (_, m, _) => (false, m, false)

def start : Pairs (Bool × Bool × Bool) := disagreements (·.1 = true) (·.2.2)

theorem fixed_start : model.fixed start :=
  ⟨[.display], by simp [separates, start, disagreements, model, Model.run, preset]⟩

theorem mode_leaves_family_and_loses : (∀ x, x.1 = true → (model.effect .mode x).1 ≠ true) ∧
    ∀ y, ¬ model.adaptive (model.branch start .mode y) := by
  refine ⟨by simp [model], fun y => (model.no_adaptive_iff _).2 ⟨_, model.diagonal_trap, (false, y, false), ?_⟩⟩
  exact ⟨(true, y, true), (true, y, false), ⟨rfl, rfl, by simp⟩, rfl, rfl, rfl, rfl⟩

/-- A position is hard if both modes are open with either bit, or a distinction is already lost. -/
def Hard (D : Pairs (Bool × Bool × Bool)) : Prop := (∀ m, D (false, m, true) (false, m, false)) ∨ ∃ x, D x x

theorem Hard.branch {D : Pairs (Bool × Bool × Bool)} (h : Hard D) :
    ∀ e, e ≠ .mode → ∃ y, Hard (model.branch D e y) := by
  intro e he
  rcases h with h | ⟨x, hx⟩
  · refine ⟨false, ?_⟩
    cases e with
    | mode => exact (he rfl).elim
    | bit j => exact .inr ⟨(false, j, false), _, _, h j, by simp [model], by simp [model], rfl, rfl⟩
    | _ => exact .inl fun m => ⟨_, _, h m, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, .inr ⟨_, x, x, hx, rfl, rfl, rfl, rfl⟩⟩

theorem Hard.not_fixed {D : Pairs (Bool × Bool × Bool)} (h : Hard D) : ¬ model.fixed D := by
  refine (model.no_fixed_iff D).2 ⟨Hard, fun D h => ⟨?_, fun e => ?_⟩, h⟩
  · exact h.elim (fun h => ⟨_, _, h true⟩) fun ⟨x, hx⟩ => ⟨x, x, hx⟩
  · have sub : ∀ y, Hard (model.branch D e y) → Hard (model.pooled D e) := fun y =>
      Or.imp (fun h m => ⟨y, h m⟩) fun ⟨x, hx⟩ => ⟨x, y, hx⟩
    cases e with
    | mode =>
      exact h.elim (fun h => .inl fun m => ⟨m, _, _, h m, rfl, rfl, rfl, rfl⟩)
        fun ⟨x, hx⟩ => .inr ⟨_, _, x, x, hx, rfl, rfl, rfl, rfl⟩
    | _ => exact (h.branch _ (by simp)).elim sub

theorem fixed_start_of_fork : model.fixed start ∧ ∃ C, model.Reached start C ∧ model.fork C ∧
    ∀ e, (∀ y, model.fixed (model.branch C e y)) → ∀ y, ¬ model.adaptive (model.branch start e y) := by
  have hard : Hard (model.branch start .null false) :=
    .inl fun m => ⟨(true, m, true), (true, m, false), ⟨rfl, rfl, by simp⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨fixed_start, _, .step .start .null false, ⟨hard.not_fixed, .mode, fun y => ⟨[.bit (!y)], ?_⟩⟩, fun e he => ?_⟩
  · rintro _ _ ⟨_, _, ⟨⟨l, m, b⟩, ⟨l', m', b'⟩, ⟨-, -, hb⟩, -, -, rfl, rfl⟩, rfl, h, rfl, rfl⟩
    obtain rfl : m' = m := h
    simpa [model, Model.run, preset] using hb
  · cases e with
    | mode => exact mode_leaves_family_and_loses.2
    | _ => exact (hard.branch _ (by simp)).elim fun y hy => (hy.not_fixed (he y)).elim

end Display
end Cascade.Inquiry.DisturbingTests.AdaptivePlans

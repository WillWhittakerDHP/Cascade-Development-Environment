import CascadeMemory.Observation.Retention.InformationStates
import Mathlib.Computability.NFA

/-!
# Updating a view on a declared or a reached collection of families

On any collection of families a view updates exactly under a reading exactly when, for any two members with one view,
each successor compatible with the reading of a state of the first shows the same as some such successor of a state of
the second (`exists_view_update_iff`).

For a nondeterministic automaton that accepts the empty word and has a successor for every state and letter, over a
nonempty alphabet, the view of `endStep` updates exactly on the families reached from the start exactly when all words
are accepted (`view_update_reached_iff`).

A closed collection need not be reached from one start (`no_start_reaches_both`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Retention

open Cascade.Family Filtering
open _root_.Organization.Incidence (exImg)

theorem exists_view_update_iff {M O V : Type} (R : M → M → Prop) (Obs : M → O → Prop) (α : M → V) (y : O)
    (𝓕 : Set (Set M)) :
    (∃ Ψ : Set V → Set V, ∀ Γ ∈ 𝓕, Ψ (α '' Γ) = α '' condUpdate R Obs y Γ) ↔
      ∀ Γ ∈ 𝓕, ∀ Γ' ∈ 𝓕, α '' Γ = α '' Γ' → ∀ m ∈ Γ, ∀ n, R m n → Obs n y →
        ∃ m' ∈ Γ', ∃ n', R m' n' ∧ Obs n' y ∧ α n' = α n := by
  rw [summary_filter_iff 𝓕 (condUpdate R Obs y) (α '' ·)]
  constructor
  · intro h Γ hΓ Γ' hΓ' e m hm n hr ho
    obtain ⟨n', ⟨⟨m', hm', hr'⟩, ho'⟩, e'⟩ := (h Γ hΓ Γ' hΓ' e).subset ⟨n, ⟨⟨m, hm, hr⟩, ho⟩, rfl⟩
    exact ⟨m', hm', n', hr', ho', e'⟩
  · intro h
    have key : ∀ Γ ∈ 𝓕, ∀ Γ' ∈ 𝓕, α '' Γ = α '' Γ' → α '' condUpdate R Obs y Γ ⊆ α '' condUpdate R Obs y Γ' := by
      rintro Γ hΓ Γ' hΓ' e _ ⟨n, ⟨⟨m, hm, hr⟩, ho⟩, rfl⟩
      obtain ⟨m', hm', n', hr', ho', e'⟩ := h Γ hΓ Γ' hΓ' e m hm n hr ho
      exact ⟨n', ⟨⟨m', hm', hr'⟩, ho'⟩, e'⟩
    exact fun Γ hΓ Γ' hΓ' e => (key Γ hΓ Γ' hΓ' e).antisymm (key Γ' hΓ' Γ hΓ e.symm)

theorem no_start_reaches_both : ¬ ∃ (Γ : Set (Fin 4)) (ys ys' : List Unit),
    ys.foldl (fun Γ y => condUpdate sR sObs y Γ) Γ = {0} ∧
      ys'.foldl (fun Γ y => condUpdate sR sObs y Γ) Γ = {0, 1} := by
  have key (ys : List Unit) (Γ : Set (Fin 4)) (h : 0 ∈ ys.foldl (fun Γ y => condUpdate sR sObs y Γ) Γ) : ys = [] := by
    rcases List.eq_nil_or_concat ys with rfl | ⟨l, y, rfl⟩
    · rfl
    · simp [condUpdate, restrict, exImg, sR] at h
  rintro ⟨Γ, ys, ys', h, h'⟩
  obtain rfl := key ys Γ (by simp [h])
  obtain rfl := key ys' Γ (by simp [h'])
  exact absurd ((h'.symm.trans h).subset (Set.mem_insert_of_mem 0 rfl)) (by simp)

section Automaton
variable {A S : Type} (N : NFA A S)

/-- The states of an automaton with the letter just read, and one further state, `none`, entered from the accepting
states and without successors. -/
def endStep : Option (S × A) → Option (S × A) → Prop
  | some p, some p' => p'.1 ∈ N.step p.1 p'.2
  | some p, none => p.1 ∈ N.accept
  | none, _ => False

/-- The letter is read, or that the word has ended. -/
def endObs (m : Option (S × A)) (y : Option A) : Prop := m.map Prod.snd = y

/-- The start states, with any letter. -/
def endStart : Set (Option (S × A)) := {m | ∃ p, m = some p ∧ p.1 ∈ N.start}

/-- The families reached from the start under words of readings. -/
def endReached : Set (Set (Option (S × A))) :=
  Set.range fun ys : List (Option A) => ys.foldl (fun Γ y => condUpdate (endStep N) endObs y Γ) (endStart N)

theorem view_update_reached_iff [Nonempty A] (h0 : [] ∈ N.accepts) (hN : ∀ q a, (N.step q a).Nonempty) :
    (∀ y, ∃ Ψ : Set Bool → Set Bool, ∀ Γ ∈ endReached N,
        Ψ (Option.isSome '' Γ) = Option.isSome '' condUpdate (endStep N) endObs y Γ) ↔ N.accepts = Set.univ := by
  let P (Γ : Set (Option (S × A))) (T : Set S) := none ∉ Γ ∧ ∀ q, (∃ a, some (q, a) ∈ Γ) ↔ q ∈ T
  have view {Γ T} (h : P Γ T) (hT : T.Nonempty) : Option.isSome '' Γ = {true} := by
    obtain ⟨q, hq⟩ := hT
    obtain ⟨a, ha⟩ := (h.2 q).2 hq
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨_, ha, rfl⟩, ?_⟩
    rintro _ ⟨_ | _, hm, rfl⟩
    exacts [absurd hm h.1, rfl]
  have letter {Γ T} (h : P Γ T) (a : A) : P (condUpdate (endStep N) endObs (some a) Γ) (N.stepSet T a) := by
    refine ⟨fun hn => by simpa [endObs] using hn.2, fun q => ?_⟩
    rw [NFA.mem_stepSet]
    constructor
    · rintro ⟨b, ⟨⟨_ | ⟨p, c⟩, hm, hr⟩, ho⟩⟩
      · exact hr.elim
      · obtain rfl : b = a := by simpa [endObs] using ho
        exact ⟨p, (h.2 p).1 ⟨c, hm⟩, hr⟩
    · rintro ⟨p, hp, hr⟩
      obtain ⟨c, hc⟩ := (h.2 p).2 hp
      exact ⟨a, ⟨_, hc, hr⟩, rfl⟩
  have last {Γ T} (h : P Γ T) : false ∈ Option.isSome '' condUpdate (endStep N) endObs none Γ ↔
      ∃ q ∈ T, q ∈ N.accept := by
    constructor
    · rintro ⟨_ | _, ⟨⟨_ | ⟨p, c⟩, hm, hr⟩, ho⟩, e⟩
      exacts [hr.elim, ⟨p, (h.2 p).1 ⟨c, hm⟩, hr⟩, by simp at e, by simp at e]
    · rintro ⟨q, hq, ha⟩
      obtain ⟨c, hc⟩ := (h.2 q).2 hq
      exact ⟨none, ⟨⟨_, hc, ha⟩, rfl⟩, rfl⟩
  have start : P (endStart N) N.start := by simp [P, endStart]
  constructor
  · refine fun h => Set.eq_univ_of_forall fun w => ?_
    have reach (w : List A) : ∃ Γ ∈ endReached N, P Γ (N.eval w) ∧ (N.eval w).Nonempty := by
      induction w using List.reverseRecOn with
      | nil => obtain ⟨q, -, hq⟩ := h0; exact ⟨_, ⟨[], rfl⟩, start, q, hq⟩
      | append_singleton w a ih =>
        obtain ⟨_, ⟨ys, rfl⟩, hP, q, hq⟩ := ih
        obtain ⟨q', hq'⟩ := hN q a
        rw [NFA.eval_append_singleton]
        exact ⟨_, ⟨ys ++ [some a], by simp only [List.foldl_append]; rfl⟩, letter hP a,
          q', (NFA.mem_stepSet ..).2 ⟨q, hq, hq'⟩⟩
    obtain ⟨Ψ, hΨ⟩ := h none
    obtain ⟨Γ, hΓ, hP, hne⟩ := reach w
    obtain ⟨Γ', hΓ', hP', hne'⟩ := reach []
    obtain ⟨q, hq, hq'⟩ := h0
    obtain ⟨q, h1, h2⟩ := (last hP).1 (by
      rw [← hΨ Γ hΓ, view hP hne, ← view hP' hne', hΨ Γ' hΓ']; exact (last hP').2 ⟨q, hq', hq⟩)
    exact ⟨q, h2, h1⟩
  · intro h y
    have acc (w : List A) : ∃ q ∈ N.eval w, q ∈ N.accept := by
      obtain ⟨q, h1, h2⟩ := (h ▸ Set.mem_univ w : w ∈ N.accepts); exact ⟨q, h2, h1⟩
    have reach : ∀ Γ ∈ endReached N, (∃ w, P Γ (N.eval w)) ∨ Γ ⊆ {none} := by
      rintro _ ⟨ys, rfl⟩
      induction ys using List.reverseRecOn with
      | nil => exact .inl ⟨[], start⟩
      | append_singleton ys y ih =>
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        rcases ih, y with ⟨⟨w, hw⟩ | hn, _ | a⟩
        · exact .inr fun m hm => by simpa [endObs] using hm.2
        · exact .inl ⟨w ++ [a], by rw [NFA.eval_append_singleton]; exact letter hw a⟩
        all_goals exact .inr fun m ⟨⟨m', hm', hr⟩, _⟩ => by rw [hn hm'] at hr; exact hr.elim
    classical
    refine ⟨fun T => if true ∈ T then {y.isSome} else ∅, fun Γ hΓ => ?_⟩
    rcases reach Γ hΓ with ⟨w, hw⟩ | hn
    · obtain ⟨q, hq, ha⟩ := acc w
      rw [view hw ⟨q, hq⟩]; beta_reduce; rw [if_pos (Set.mem_singleton true)]
      cases y with
      | some a =>
        obtain ⟨q', hq'⟩ := hN q a
        exact (view (letter hw a) ⟨q', (NFA.mem_stepSet ..).2 ⟨q, hq, hq'⟩⟩).symm
      | none =>
        refine (Set.eq_singleton_iff_unique_mem.2 ⟨(last hw).2 ⟨q, hq, ha⟩, ?_⟩).symm
        rintro _ ⟨m, ⟨-, ho⟩, rfl⟩
        obtain rfl : m = none := by simpa [endObs] using ho
        rfl
    · beta_reduce
      rw [if_neg (by rintro ⟨m, hm, e⟩; rw [hn hm] at e; cases e), eq_comm, Set.image_eq_empty,
        Set.eq_empty_iff_forall_notMem]
      rintro m ⟨⟨m', hm', hr⟩, -⟩
      rw [hn hm'] at hr; exact hr

end Automaton

end Cascade.Observation.Retention

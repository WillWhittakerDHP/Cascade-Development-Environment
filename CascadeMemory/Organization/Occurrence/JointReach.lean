import CascadeMemory.Inquiry.Revision.Justification
import Mathlib.Data.Set.Image
import Mathlib.Logic.Relation

/-!
# Reach through occurrences that need or serve several participants

An occurrence may proceed only when all its sources are supplied, and then supplies all its targets.  A conjoining
occurrence has several sources, a distributing one several targets, and a hyperedge may have several of both.  What is
reached from a set of participants is the least set containing it and closed under the occurrences.

Distribution reduces to occurrences with one target each (`reach_split`), and with one source each to walks along
binary routes (`reach_iff_walk`).  Every hyperedge is a conjoining occurrence into a new node followed by binary
routes out of it (`reach_node`, where `.inr o` is the new node of `o`, `.inl o` conjoins the sources of `o` into it
and `.inr ⟨o, t⟩` is the route from it to the target `t`).  Conjoining reduces to binary routes, even with new nodes
allowed, only when each target is already reached from one source alone (`exists_routes_iff`), so in general it does
not (`conjoining_not_routes`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occurrence.JointReach

open Relation

variable {E O : Type} {src tgt : O → Set E} {S : Set E} {e : E}

/-- The participants reached from `S`: an occurrence `o` whose sources `src o` are all reached makes all its targets
`tgt o` reached.  This is the closure `Cascade.Inquiry.Revision.Justification.Derives`, indexed by occurrences
(`reach_iff_derives`); `Cascade.Organization.Containment.CoverDerives` is the same closure when names also carry an
order. -/
inductive Reach (src tgt : O → Set E) (S : Set E) : E → Prop
  | base {e : E} : e ∈ S → Reach src tgt S e
  | step {e : E} (o : O) : (∀ a ∈ src o, Reach src tgt S a) → e ∈ tgt o → Reach src tgt S e

theorem reach_iff_derives : Reach src tgt S e ↔
    Cascade.Inquiry.Revision.Justification.Derives (fun t => {A | ∃ o, t ∈ tgt o ∧ A = src o}) S e := by
  constructor <;> intro h
  · induction h with
    | base h => exact .asserted h
    | step o _ he ih => exact .derived ⟨o, he, rfl⟩ ih
  · induction h with
    | asserted h => exact .base h
    | derived hA _ ih => obtain ⟨o, he, rfl⟩ := hA; exact .step o ih he

theorem Reach.trans {T : Set E} (h : Reach src tgt T e) (hT : ∀ a ∈ T, Reach src tgt S a) : Reach src tgt S e := by
  induction h with
  | base h => exact hT _ h
  | step o _ he ih => exact .step o ih he

theorem reach_split : Reach (fun p : Σ o, tgt o => src p.1) (fun p => {p.2.1}) S e ↔ Reach src tgt S e := by
  constructor <;> intro h
  · induction h with
    | base h => exact .base h
    | step p _ he ih => exact .step p.1 ih (he ▸ p.2.2)
  · induction h with
    | base h => exact .base h
    | step o _ he ih => exact .step ⟨o, _, he⟩ ih rfl

theorem reach_iff_walk (a : O → E) :
    Reach (fun o => {a o}) tgt S e ↔ ∃ s ∈ S, ReflTransGen (fun x y => ∃ o, a o = x ∧ y ∈ tgt o) s e := by
  constructor
  · intro h
    induction h with
    | base h => exact ⟨_, h, .refl⟩
    | step o _ he ih =>
      obtain ⟨s, hs, h⟩ := ih _ rfl
      exact ⟨s, hs, h.tail ⟨o, rfl, he⟩⟩
  · rintro ⟨s, hs, h⟩
    induction h with
    | refl => exact .base hs
    | tail _ h ih =>
      obtain ⟨o, rfl, he⟩ := h
      exact .step o (by rintro _ rfl; exact ih) he

theorem reach_node : Reach (O := O ⊕ Σ o, tgt o)
    (Sum.elim (fun o => Sum.inl '' src o) fun p => {.inr p.1}) (Sum.elim (fun o => {.inr o}) fun p => {.inl p.2.1})
    (Sum.inl '' S) (.inl e) ↔ Reach src tgt S e := by
  constructor
  · suffices H : ∀ x, Reach (O := O ⊕ Σ o, tgt o) (Sum.elim (fun o => Sum.inl '' src o) fun p => {.inr p.1})
        (Sum.elim (fun o => {.inr o}) fun p => {.inl p.2.1}) (Sum.inl '' S) x →
        Sum.elim (Reach src tgt S) (fun o => ∀ a ∈ src o, Reach src tgt S a) x from H _
    intro x h
    induction h with
    | base h => obtain ⟨s, hs, rfl⟩ := h; exact .base hs
    | step o _ he ih =>
      rcases o with o | ⟨o, t, ht⟩
      · obtain rfl := he
        exact fun a ha => ih (.inl a) ⟨a, ha, rfl⟩
      · obtain rfl := he
        exact .step o (ih (.inr o) rfl) ht
  · intro h
    induction h with
    | base h => exact .base ⟨_, h, rfl⟩
    | @step e o _ he ih =>
      refine .step (.inr ⟨o, e, he⟩) ?_ rfl
      rintro _ rfl
      refine .step (.inl o) ?_ rfl
      rintro _ ⟨a, ha, rfl⟩
      exact ih a ha

theorem exists_routes_iff :
    (∃ (N : Type) (f : E → N) (r : N → N → Prop), ∀ S e, Reach src tgt S e ↔ ∃ s ∈ S, ReflTransGen r (f s) (f e)) ↔
      ∀ o, ∀ e ∈ tgt o, ∃ a ∈ src o, Reach src tgt {a} e := by
  constructor
  · rintro ⟨N, f, r, h⟩ o e he
    obtain ⟨a, ha, hr⟩ := (h (src o) e).1 (.step o (fun _ => .base) he)
    exact ⟨a, ha, (h _ _).2 ⟨a, rfl, hr⟩⟩
  · intro H
    refine ⟨E, id, fun a b => Reach src tgt {a} b, fun S e => ⟨fun h => ?_, ?_⟩⟩
    · induction h with
      | base h => exact ⟨_, h, .refl⟩
      | step o _ he ih =>
        obtain ⟨a, ha, h⟩ := H o _ he
        obtain ⟨s, hs, h'⟩ := ih a ha
        exact ⟨s, hs, h'.tail h⟩
    · rintro ⟨s, hs, h⟩
      change ReflTransGen (fun a b => Reach src tgt {a} b) s e at h
      induction h with
      | refl => exact .base hs
      | tail _ h ih => exact h.trans (by rintro _ rfl; exact ih)

theorem conjoining_not_routes : ¬ ∃ (N : Type) (f : Fin 3 → N) (r : N → N → Prop), ∀ S e,
    Reach (fun _ : Unit => {0, 1}) (fun _ => {2}) S e ↔ ∃ s ∈ S, ReflTransGen r (f s) (f e) := by
  rw [exists_routes_iff]
  intro H
  obtain ⟨a, ha, h⟩ := H () 2 rfl
  have key : ∀ e, Reach (fun _ : Unit => ({0, 1} : Set (Fin 3))) (fun _ => {2}) {a} e → e = a := by
    intro e h
    induction h with
    | base h => exact h
    | step _ _ _ ih => exact absurd ((ih 0 (by simp)).trans (ih 1 (by simp)).symm) (by decide)
  rcases ha with rfl | rfl <;> exact absurd (key 2 h) (by decide)

end Cascade.Organization.Occurrence.JointReach

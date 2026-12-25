import CascadeMemory.Abstraction.Bridges.UnmediatedSteps
import CascadeMemory.Form.Graph.Certificates.TranslatedObservation
import Organization.Lift

/-!
# Unmediated steps and the elements admitted between them

An unmediated step stays unmediated when fewer elements are admitted (`AdjUnmediated.restrict`).  Admitting one more
can make it mediated while every question of bounded reachability between the old elements keeps its answer
(`admitted_element_mediates`).
-/

set_option autoImplicit false

namespace Cascade.Abstraction.Bridges

open Relation
open Cascade.Form.Graph.Certificates.TranslatedObservation (NReach ReachLe)

theorem AdjUnmediated.restrict {S V : Type*} {R : V → V → Prop} {f : S → V} (hf : Function.Injective f) {x y : S}
    (h : AdjUnmediated R (f x) (f y)) : AdjUnmediated (fun a b => R (f a) (f b)) x y := by
  refine ⟨fun e => h.1 (congrArg f e), h.2.1, fun m => h.2.2 ?_⟩
  obtain ⟨c, hx, hy, hc, r⟩ := mediated_iff_exists.1 m
  exact mediated_iff_exists.2 ⟨f c, hf.ne hx, hf.ne hy,
    hc.lift f fun _ _ s => ⟨s.1, hf.ne s.2.1, hf.ne s.2.2⟩, r⟩

theorem admitted_element_mediates :
    let R := _root_.Organization.Lift.ConverseRoute.R
    let f : Fin 2 → Fin 3 := ![0, 1]
    (∀ x y l, ReachLe (fun a b => R (f a) (f b)) x y l ↔ ReachLe R (f x) (f y) l) ∧
      AdjUnmediated (fun a b => R (f a) (f b)) 0 1 ∧ ¬ AdjUnmediated R (f 0) (f 1) := by
  intro R f
  have out : ∀ z, ¬ R 1 z := by unfold R _root_.Organization.Lift.ConverseRoute.R; decide
  have h01 : R 0 1 := .inl ⟨rfl, rfl⟩
  have stay : ∀ {m z}, NReach R m 1 z → z = 1
    | 0, _, h => h.symm
    | _ + 1, _, ⟨z, h, _⟩ => (out z h).elim
  refine ⟨fun x y l => ⟨?_, ?_⟩, ⟨by decide, h01, fun m => ?_⟩, fun h => h.2.2 (mediated_iff_exists.2
    ⟨2, by decide, by decide, .single ⟨.inr (.inl ⟨rfl, rfl⟩), by unfold avoid; decide⟩, .inr (.inr ⟨rfl, rfl⟩)⟩)⟩
  · rintro ⟨m, hm, h⟩
    refine ⟨m, hm, ?_⟩
    clear hm
    induction m generalizing x with
    | zero => exact congrArg f h
    | succ m ih => obtain ⟨z, hz, h⟩ := h; exact ⟨f z, hz, ih z h⟩
  · rintro ⟨m, hm, h⟩
    by_cases e : x = y
    · exact ⟨0, l.zero_le, e⟩
    have : (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases m with
      | zero => exact absurd h (by unfold NReach; decide)
      | succ m => exact ⟨1, by omega, 1, h01, rfl⟩
    · exact absurd (stay h) (by decide)
  · obtain ⟨c, h0, h1, -⟩ := mediated_iff_exists.1 m
    revert c; decide

end Cascade.Abstraction.Bridges

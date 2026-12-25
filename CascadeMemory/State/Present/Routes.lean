import CascadeMemory.State.Present.FreeBeyondOrganization

/-!
# Which connections are free beyond an arrangement of links

Over the modes of a fixed arrangement of links, whether something in `S` is connected to `b` is free beyond the
arrangement iff its links join `S` to `b` and `b` is not in `S` (`routes_freeOf_iff`).
-/

set_option autoImplicit false

namespace Cascade.State.Present

open Relation (ReflTransGen)
open Reference.Kinds.DegreesOfFreedom (FreeOf)

theorem routes_freeOf_iff {N : Type} (L : N → N → Prop) (S : Set N) (b : N) :
    FreeOf {p : Present N | p.org = ⟨L⟩} (fun p => ∃ a ∈ S, ReflTransGen (effective p) a b) (fun p => p.org) ↔
      (∃ a ∈ S, ReflTransGen L a b) ∧ b ∉ S := by
  have up (p : Present N) (hp : p.org = ⟨L⟩) : (∃ a ∈ S, ReflTransGen (effective p) a b) → ∃ a ∈ S, ReflTransGen L a b :=
    fun ⟨a, ha, h⟩ => ⟨a, ha, ReflTransGen.mono (r := effective p) (p := L)
      (fun x y k => by have := k.1; rw [hp] at this; exact this) _ _ h⟩
  constructor
  · rintro ⟨p, hp, p', hp', -, hne⟩
    exact ⟨by_contra fun hL => hne (propext (iff_of_false (fun h => hL (up p hp h)) fun h => hL (up p' hp' h))),
      fun hb => hne (propext (iff_of_true ⟨b, hb, .refl⟩ ⟨b, hb, .refl⟩))⟩
  · rintro ⟨⟨a, ha, h⟩, hb⟩
    refine ⟨⟨⟨L⟩, fun _ _ => true⟩, rfl, ⟨⟨L⟩, fun _ _ => false⟩, rfl, rfl, fun e => ?_⟩
    obtain ⟨a', ha', h'⟩ : ∃ a ∈ S, ReflTransGen (effective (⟨⟨L⟩, fun _ _ => false⟩ : Present N)) a b :=
      (iff_of_eq e).1 ⟨a, ha, ReflTransGen.mono (r := L) (fun _ _ k => ⟨k, rfl⟩) _ _ h⟩
    rcases ReflTransGen.cases_head h' with rfl | ⟨c, hc, -⟩
    · exact hb ha'
    · exact Bool.noConfusion hc.2

end Cascade.State.Present

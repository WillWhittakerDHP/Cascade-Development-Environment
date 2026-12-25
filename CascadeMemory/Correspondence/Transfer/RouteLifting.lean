import CascadeMemory.Abstraction.Bridges.UnmediatedSteps
import CascadeMemory.Correspondence.Transfer.FamilyTransfer

/-!
# Lifting coarse routes: one pair of points, and the limit of the entry-to-exit condition

A fine route is a chain of hops, each inside a fibre to a point where a step leaves it, and then a path inside the last
fibre (`reflTransGen_iff_hops`).  Entry-to-exit reachability in every fibre is sufficient for lifting every coarse
route between distinct fibres (`push_transGen_of_entryExit`) and not necessary (`entryExit_not_necessary`, where every
coarse route lifts through `4 → 5 → 6` and the entry `1` does not reach the exit `2`).  Coarse steps inside a fibre do
not matter to coarse routes between distinct fibres (`transGen_pushOff_iff`).
-/

set_option autoImplicit false

namespace Cascade.Correspondence.Transfer.FamilyTransfer

open Relation Relational Abstraction.Bridges

variable {α β : Type}

theorem transGen_pushOff_iff {f : α → β} {R : α → α → Prop} {x y : β} (hxy : x ≠ y) :
    TransGen (pushOff f R) x y ↔ TransGen (push f R) x y := by
  refine ⟨fun h => TransGen.mono (fun _ _ h => h.2) _ _ h, fun h => ?_⟩
  have key : ReflTransGen (pushOff f R) x y := by
    clear hxy
    replace h := h.to_reflTransGen
    induction h with
    | refl => exact .refl
    | @tail b c _ hs ih =>
      by_cases e : b = c
      · exact e ▸ ih
      · exact ih.tail ⟨e, hs⟩
  exact (reflTransGen_iff_eq_or_transGen.1 key).resolve_left hxy.symm

theorem push_transGen_of_entryExit {f : α → β} {R : α → α → Prop} (h : EntryExit f R) {x y : β} (hxy : x ≠ y)
    (t : TransGen (push f R) x y) : push f (TransGen R) x y :=
  lift_of_entryExit h ((transGen_pushOff_iff hxy).2 t)

/-- From `p`, a route inside its fibre and then a step into the fibre of `q`, another one, arriving at `q`. -/
def Hop (f : α → β) (R : α → α → Prop) (p q : α) : Prop :=
  ∃ d, ReflTransGen (InBlock R f (f p)) p d ∧ R d q ∧ f d ≠ f q

theorem reflTransGen_iff_hops (f : α → β) (R : α → α → Prop) (a b : α) :
    ReflTransGen R a b ↔ ∃ e, ReflTransGen (Hop f R) a e ∧ ReflTransGen (InBlock R f (f e)) e b := by
  have mono : ∀ {y p q}, ReflTransGen (InBlock R f y) p q → ReflTransGen R p q :=
    fun h => ReflTransGen.mono (fun _ _ h => h.1) _ _ h
  constructor
  · intro h
    induction h with
    | refl => exact ⟨a, .refl, .refl⟩
    | @tail b c _ hs ih =>
      obtain ⟨e, he, hb⟩ := ih
      by_cases hbc : f b = f c
      · have hf : f b = f e := by
          rcases hb.cases_tail with rfl | ⟨_, _, h⟩
          exacts [rfl, h.2.2]
        exact ⟨e, he, hb.tail ⟨hs, hf, hbc ▸ hf⟩⟩
      · exact ⟨c, he.tail ⟨b, hb, hs, hbc⟩, .refl⟩
  · rintro ⟨e, he, hb⟩
    refine .trans ?_ (mono hb)
    clear hb
    induction he with
    | refl => exact .refl
    | tail _ h ih => obtain ⟨d, hd, hs, _⟩ := h; exact (ih.trans (mono hd)).tail hs

theorem entryExit_not_necessary :
    let R : Fin 7 → Fin 7 → Prop := fun a b => (a, b) ∈ [(0, 1), (2, 3), (4, 5), (5, 6)]
    let f : Fin 7 → Fin 3 := ![0, 1, 1, 2, 0, 1, 2]
    (∀ x y, TransGen (push f R) x y → push f (TransGen R) x y) ∧ ¬ EntryExit f R := by
  intro R f
  have h45 : R 4 5 := by decide
  have h56 : R 5 6 := by decide
  refine ⟨fun x y h => ?_, fun h => ?_⟩
  · have up : ∀ a b, R a b → f a < f b := by decide
    have lt : x < y := by
      induction h with
      | single h => obtain ⟨a, b, rfl, rfl, h⟩ := h; exact up a b h
      | tail _ h ih => obtain ⟨a, b, rfl, rfl, h⟩ := h; exact ih.trans (up a b h)
    have : ∀ x y : Fin 3, x < y → (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 0 ∧ y = 2) := by decide
    rcases this x y lt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨4, 5, rfl, rfl, .single h45⟩, ⟨5, 6, rfl, rfl, .single h56⟩, ⟨4, 6, rfl, rfl, .tail (.single h45) h56⟩]
  · have h12 : ReflTransGen R 1 2 := h 1 2 rfl ⟨0, by decide, by decide⟩ ⟨3, by decide, by decide⟩
    rcases h12.cases_head with h | ⟨c, h, _⟩
    · exact absurd h (by decide)
    · exact (by decide : ∀ c, ¬ R 1 c) c h

end Cascade.Correspondence.Transfer.FamilyTransfer

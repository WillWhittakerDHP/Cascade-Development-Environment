import CascadeMemory.Excursion.Hiding.Counterexamples

/-!
# Fixed surroundings and added operations

Two parts behave alike in every context containing a fixed background exactly when the background with either
part has the same weighted walks between ports (`background_exact_iff`).  Added operations cost no distinctions
exactly when they respect the future equivalence already retained (`future_absorption_iff`).
-/
namespace Cascade.Excursion.Hiding.TrapHorizons

open Cascade.Excursion Passage Interfaces

variable {V : Type}

theorem background_exact_iff {In Face : V → Prop} {C₀ P P' : WRel V}
    (separate : Hiding.Interfaces.Disjoint In Face) (base : CtxOf C₀ In)
    (part : PartOf P In Face) (part' : PartOf P' In Face) :
    (∀ C : WRel V, CtxOf C In → (∀ j x y, C₀ j x y → C j x y) →
      ∀ a b, ¬ In a → ¬ In b → ∀ k,
        WSteps (union C P) k a b ↔ WSteps (union C P') k a b) ↔
    (∀ x y, Face x → Face y → ∀ k,
        WSteps (union C₀ P) k x y ↔ WSteps (union C₀ P') k x y) := by
  have key {P P' : WRel V} (hP : PartOf P In Face) := background_iff (P' := P') sameLength (fun _ => rfl)
    (K := {C | CtxOf C In ∧ ∀ j x y, C₀ j x y → C j x y}) ⟨base, fun _ _ _ => id⟩ (fun _ h => h) separate hP
  have e {k} {p : ℕ → Prop} : (∃ k', (k, k') ∈ sameLength ∧ p k') ↔ p k :=
    ⟨fun ⟨_, h, hp⟩ => (show _ = k from h) ▸ hp, fun h => ⟨k, rfl, h⟩⟩
  simp only [e] at key
  exact ⟨fun h x y hx hy k => ⟨(key part).1 (fun C hC a b ha hb k => (h C hC.1 hC.2 a b ha hb k).1) x y hx hy k,
      (key part').1 (fun C hC a b ha hb k => (h C hC.1 hC.2 a b ha hb k).2) x y hx hy k⟩,
    fun h C h1 h2 a b ha hb k => ⟨(key part).2 (fun x y hx hy k => (h x y hx hy k).1) C ⟨h1, h2⟩ a b ha hb k,
      (key part').2 (fun x y hx hy k => (h x y hx hy k).2) C ⟨h1, h2⟩ a b ha hb k⟩⟩

open Inquiry.Revision
open Withdrawal.Ledgers.EntryLedger (Fut le_fut fut_act fut_mono)

theorem future_absorption_iff {S Op O : Type} (act : S → Op → S) (obs : S → O)
    (A B : Set Op) :
    (∀ s t, Fut act obs (A ∪ B) s t ↔ Fut act obs A s t) ↔
    ∀ o ∈ B, ∀ s t, Fut act obs A s t → Fut act obs A (act s o) (act t o) := by
  constructor
  · intro h o ho s t hst
    exact (h _ _).1 (fut_act ((h _ _).2 hst) (Set.mem_union_right _ ho))
  · intro stable s t
    refine ⟨fut_mono Set.subset_union_left, ?_⟩
    exact le_fut (act := act) (obs := obs) (Ω := A ∪ B) (Fut act obs A) (fun _ _ h => fut_obs h)
      (fun x y o ho h => ho.elim (fun ha => fut_act h ha) (fun hb => stable o hb x y h))

end Cascade.Excursion.Hiding.TrapHorizons

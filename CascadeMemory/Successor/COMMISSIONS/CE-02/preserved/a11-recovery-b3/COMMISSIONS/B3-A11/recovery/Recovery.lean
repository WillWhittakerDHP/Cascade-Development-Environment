import COMMISSIONS.«B3-A11».synthesis.critic.Critic

/-! Retrospective consequences over the experimental B3-A11 return, on N-r2. -/
namespace CascadeResearch.A11Recovery

open Cascade.Excursion B3A11.Passage B3A11.Interfaces

variable {V : Type}

/-- Replace one part walk by a same-weight walk in the fixed surroundings and
the replacement part. A diagonal walk of weight zero may use no edges. -/
private theorem replace_part {In Face : V → Prop} {C₀ C P P' : WRel V}
    (part : PartOf P In Face) (ctx : CtxOf C In)
    (incl : ∀ j x y, C₀ j x y → C j x y)
    (ports : ∀ x y, Face x → Face y → ∀ k,
      WSteps (union C₀ P) k x y → WSteps (union C₀ P') k x y)
    {a b : V} (ha : ¬ In a) (hb : ¬ In b) {k : Nat}
    (walk : WSteps (union C P) k a b) : WSteps (union C P') k a b := by
  apply flatten (G := union C (Trav P Face)) _ ((plug part ctx ha hb).1 walk)
  rintro j x y (edge | traversal)
  · exact single (Or.inl edge)
  · have w := ports x y traversal.1 traversal.2.1 j
        (wsteps_union_right (F := C₀) (trav_walk traversal))
    exact w.mono fun n u v h => h.imp (incl n u v) id

/-- Exact contextual equivalence above a fixed background is equality of its
weighted port walks, including the empty walk. No positivity assumption. -/
theorem background_exact_iff {In Face : V → Prop} {C₀ P P' : WRel V}
    (separate : B3A11.Interfaces.Disjoint In Face) (base : CtxOf C₀ In)
    (part : PartOf P In Face) (part' : PartOf P' In Face) :
    (∀ C : WRel V, CtxOf C In → (∀ j x y, C₀ j x y → C j x y) →
      ∀ a b, ¬ In a → ¬ In b → ∀ k,
        WSteps (union C P) k a b ↔ WSteps (union C P') k a b) ↔
    (∀ x y, Face x → Face y → ∀ k,
        WSteps (union C₀ P) k x y ↔ WSteps (union C₀ P') k x y) := by
  constructor
  · intro h x y hx hy k
    exact h C₀ base (fun _ _ _ t => t) x y (separate x hx) (separate y hy) k
  · intro h C ctx incl a b ha hb k
    exact ⟨replace_part part ctx incl (fun x y hx hy k => (h x y hx hy k).1) ha hb,
      replace_part part' ctx incl (fun x y hx hy k => (h x y hx hy k).2) ha hb⟩

open CascadeResearch.Revision
open EntryLedger (runOps Fut le_fut fut_mono)

/-- An added operation language costs no distinctions precisely when its
generators respect the already retained future equivalence. -/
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

open B3A11.Interfaces.Trap B3A11.Critic.TrapTime

/-- The finite-horizon observation partition for unit evaporation has one
cell per already observable dry time and one undistinguished tail. -/
theorem trap_horizon_iff (h d e : Nat) :
    (∀ n ≤ h, passes (runOps evaporate d (List.replicate n ())) =
      passes (runOps evaporate e (List.replicate n ()))) ↔
    d = e ∨ (h < d ∧ h < e) := by
  simp only [run_evap, passes, decide_eq_decide, Nat.sub_eq_zero_iff_le]
  constructor
  · intro agree
    by_cases hd : d ≤ h
    · have hed := (agree d hd).1 (le_refl d)
      have he := le_trans hed hd
      have hde := (agree e he).2 (le_refl e)
      exact Or.inl (le_antisymm hde hed)
    · right
      have hh := agree h (le_refl h)
      omega
  · rintro (rfl | ⟨hd, he⟩) n hn
    · rfl
    · omega

end CascadeResearch.A11Recovery

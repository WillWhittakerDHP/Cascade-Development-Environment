import CascadeMemory.FutureTests.Calculus.Interface
import CascadeMemory.Organization.Occupancy.OperationClasses

/-!
# Occupancy as the interface that role repairs read

Take the conditions as one part and the occupancy as the other.  A role repair reads the occupancy and writes a
condition, and an installation acts on the occupancy alone, so the two are the letters of `ILift` with the whole
occupancy as interface (`lift_iff`).  A report about the state of roles is a union, over occupancies, of rectangles, and
with at least two constituents and two conditions the report that one role is in a given condition is not a rectangle
(`role_report_not_rect`).  The interface theorem therefore applies on the grid whose tests of the conditions are the
report at each occupancy (`role_report_future`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.RoleInterface

open FutureTests.Calculus Replacement OperationClasses
open Family.Fibres (fibres)

variable {R K V : Type} [DecidableEq R] [DecidableEq K]

/-- A role repair, on the conditions, given the occupancy it reads. -/
def repairPart (l : R × V) (o : R → K) (c c' : K → V) : Prop := c' = Function.update c (o l.1) l.2

/-- An installation, on the occupancy. -/
def installPart (l : R × K) (o o' : R → K) : Prop := o' = Function.update o l.1 l.2

theorem lift_iff (l : R × V ⊕ R × K) (σ σ' : Config R K V) :
    ILift id repairPart installPart l (σ.cond, σ.occ) (σ'.cond, σ'.occ) ↔ σ' = Sum.elim rrAct insAct l σ := by
  obtain ⟨o, c⟩ := σ
  obtain ⟨o', c'⟩ := σ'
  rcases l with l | l <;>
    simp [ILift, repairPart, installPart, rrAct, insAct, repairRole, repair, install, and_comm]

omit [DecidableEq R] in
theorem role_report_not_rect [Nontrivial K] [Nontrivial V] (r : R) (v : V) :
    ¬ ∃ (A : Set (K → V)) (B : Set (R → K)), {p : (K → V) × (R → K) | p.1 (p.2 r) = v} = A ×ˢ B := by
  rintro ⟨A, B, h⟩
  obtain ⟨k, k', hk⟩ := exists_pair_ne K
  obtain ⟨v', hv⟩ := exists_ne v
  have h₁ : (Function.update (fun _ => v') k v, fun _ => k) ∈ A ×ˢ B := h ▸ by simp
  have h₂ : (Function.update (fun _ => v') k' v, fun _ => k') ∈ A ×ˢ B := h ▸ by simp
  have h₃ : (Function.update (fun _ => v') k v, fun _ => k') ∈ A ×ˢ B := ⟨h₁.1, h₂.2⟩
  rw [← h] at h₃
  exact hv (by simpa [hk.symm] using h₃)

theorem role_report_future (W : Set (R → V)) (D E : Set ((K → V) × (R → K)))
    (h : Same (Rect (P₁ (repairPart (R := R)) (Set.range fun o : R → K => {c | c ∘ o ∈ W}))
      (P₂ id installPart (fibres id))) D E)
    (w : List (R × V ⊕ R × K)) :
    Hit (FutureTests.Calculus.run (ILift id repairPart installPart) D w) {p | p.1 ∘ p.2 ∈ W} ↔
      Hit (FutureTests.Calculus.run (ILift id repairPart installPart) E w) {p | p.1 ∘ p.2 ∈ W} := by
  refine (hit_iff_covered _ _).2 ?_ _ _ (future_iface _ _ _ _ _ D E h w)
  rintro ⟨c, o⟩ hp
  exact ⟨_, ⟨_, ⟨o, rfl⟩, _, ⟨o, rfl⟩, rfl⟩, ⟨hp, rfl⟩, by rintro ⟨c', _⟩ ⟨h, rfl⟩; exact h⟩

end Cascade.Organization.Occupancy.RoleInterface

import CascadeMemory.Organization.Occupancy.DatedResolution

/-!
# Records by a name whose bearer varies between worlds

A record by a name `n` that keeps the as-made content of a dated report on `A`, over all condition histories with at
least two values (`name_preserves_iff` in `DatedResolution.lean`), keeps it on `A'` iff the name denotes the occupant
in the newly admitted worlds (`name_survives_iff`): excluding worlds never falsifies it, and admitting one can
(`Examples.admitting_falsifies`).

Rigidity of the occupancy is neither necessary nor sufficient for a given name (`Examples.name_and_rigidity`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.DatedResolution

variable {W T R K V : Type}

theorem name_survives_iff [Nontrivial V] {A : Set W} (A' : Set W) {h : W → T → R → K} {r : R} {t : T}
    {n : W → K} {v : V}
    (H : ∀ c : W → T → K → V, PreservesOn A (asMade h c r t v) (fun w => c w t (n w) = v)) :
    (∀ c : W → T → K → V, PreservesOn A' (asMade h c r t v) (fun w => c w t (n w) = v)) ↔
      ∀ w ∈ A' \ A, h w t r = n w := by
  rw [name_preserves_iff] at H ⊢
  exact ⟨fun H' w hw => H' w hw.1, fun H' w hw => (em (w ∈ A)).elim (H w) fun hA => H' w ⟨hw, hA⟩⟩

/- One world, in which the occupant is `false`, and then a second admitted beside it, in which it is `true`. -/
theorem Examples.admitting_falsifies :
    (∀ c : Bool → Unit → Bool → Bool, PreservesOn {false}
        (asMade (fun w (_ : Unit) (_ : Unit) => w) c () () true) (constituentContent c false () true)) ∧
      ¬ ∀ c : Bool → Unit → Bool → Bool, PreservesOn Set.univ
        (asMade (fun w (_ : Unit) (_ : Unit) => w) c () () true) (constituentContent c false () true) := by
  simp [constituent_preserves_iff]

/- Two worlds and a name that denotes `false` in one and `true` in the other. -/
theorem Examples.name_and_rigidity :
    (¬ RigidOn Set.univ (fun (w : Bool) (_ : Unit) (_ : Unit) => w) () () ∧
      ∀ c : Bool → Unit → Bool → Bool, PreservesOn Set.univ
        (asMade (fun w (_ : Unit) (_ : Unit) => w) c () () true) (fun w => c w () w = true)) ∧
    RigidOn Set.univ (fun (_ : Bool) (_ : Unit) (_ : Unit) => false) () () ∧
      ¬ ∀ c : Bool → Unit → Bool → Bool, PreservesOn Set.univ
        (asMade (fun _ (_ : Unit) (_ : Unit) => false) c () () true) (fun w => c w () w = true) := by
  simp [name_preserves_iff, RigidOn]

end Cascade.Organization.Occupancy.DatedResolution

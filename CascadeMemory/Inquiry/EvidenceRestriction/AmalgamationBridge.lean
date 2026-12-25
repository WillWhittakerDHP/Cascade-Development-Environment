import CascadeMemory.Inquiry.EvidenceRestriction.StableDescent
import CascadeMemory.Assembly.FieldLocality.LocalAmalgamation

/-!
# Field stability and field locality

For a case family, the answers stay open at each surviving reading for one injective target iff the family amalgamates
(`fieldStable_injective_iff_amalg`).  For a general target `q` the condition is local amalgamation for `q`, asked
only where the reading survives the inside evidence (`absorbing_incidence_iff`).  It does not imply the field equation
for all evidence: on the diagonal a constant question has the first and not the second (`fieldStable_not_fieldEqQ`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.EvidenceRestriction.StableDescent.Bridge

open Cascade.Assembly

variable {M X Y I : Type} {Γ : Set M}

theorem fiberRect_incidence_iff_amalg (S : PreSurgery Γ X Y I) :
    FiberRect (incidence S) S.ι ↔ Amalg S := by
  constructor
  · intro h m hm m' hm' he
    exact h _ _ _ _ ⟨m', hm', rfl, rfl⟩ ⟨m, hm, rfl, rfl⟩ ((S.compat m' hm').trans he.symm)
  · rintro h _ _ _ _ ⟨m, hm, rfl, rfl⟩ ⟨m', hm', rfl, rfl⟩ he
    exact h m' hm' m hm (he.symm.trans (S.compat m hm))

theorem fieldStable_injective_iff_amalg {A : Type*} (S : PreSurgery Γ X Y I) {q : X → A}
    (hq : Function.Injective q) : FieldStable (incidence S) S.ι S.κ q ↔ Amalg S := by
  rw [fieldStable_iff (incidence_pres1 S), ← fiberRect_incidence_iff_amalg]
  refine ⟨fun h x x' y y' hxy hx'y' hI => ?_, fun h x x' y y' hxy hx'y' hI _ => h x x' y y' hxy hx'y' hI⟩
  by_cases hx : x = x'
  · exact hx ▸ hxy
  · exact h x x' y y' hxy hx'y' hI (hq.ne hx)

theorem absorbing_incidence_iff {A : Type*} (S : PreSurgery Γ X Y I) (q : X → A) :
    Absorbing (incidence S) S.ι q ↔
      ∀ m ∈ Γ, ∀ m' ∈ Γ, S.ι (S.ins m) = S.κ (S.out m') → ∀ i : X → Prop, i (S.ins m) → i (S.ins m') →
        ∃ m'' ∈ Γ, S.out m'' = S.out m' ∧ i (S.ins m'') ∧ q (S.ins m'') = q (S.ins m) := by
  constructor
  · intro h m hm m' hm' he i hi hi'
    by_cases hq : q (S.ins m') = q (S.ins m)
    · exact ⟨m', hm', rfl, hi', hq⟩
    · obtain ⟨m'', hm'', h₁, h₂⟩ := h _ _ _ _ ⟨m', hm', rfl, rfl⟩ ⟨m, hm, rfl, rfl⟩
        ((S.compat m' hm').trans he.symm) hq
      exact ⟨m'', hm'', h₂, h₁ ▸ hi, h₁ ▸ rfl⟩
  · rintro h _ _ _ _ ⟨m, hm, rfl, rfl⟩ ⟨m', hm', rfl, rfl⟩ he hq
    obtain ⟨m'', hm'', h₁, h₂ | h₂, h₃⟩ := h m' hm' m hm (he.symm.trans (S.compat m hm))
      (fun x => x = S.ins m ∨ x = S.ins m') (.inr rfl) (.inl rfl)
    · exact absurd (h₂ ▸ h₃) hq
    · exact ⟨m'', hm'', h₂, h₁⟩

theorem fieldStable_not_fieldEqQ : ∃ S : PreSurgery (Set.univ : Set (Fin 2)) (Fin 2) (Fin 2) Unit,
    FieldStable (incidence S) S.ι S.κ (fun _ => ()) ∧
      ¬ ∀ i o, LocalAmalgamation.FieldEqQ S (fun _ => ()) i o := by
  refine ⟨⟨id, id, fun _ => (), fun _ => (), fun _ _ => rfl⟩,
    (fieldStable_iff (incidence_pres1 _) _).2 fun _ _ _ _ _ _ _ h => absurd rfl h, fun h => ?_⟩
  obtain ⟨m, -, h₀, h₁⟩ := (LocalAmalgamation.fieldEqQ_iff_amalg _ _).1 h 0 trivial 1 trivial rfl
  exact absurd (h₀.symm.trans h₁) (by decide)

end Cascade.Inquiry.EvidenceRestriction.StableDescent.Bridge

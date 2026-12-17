import Research.B007.ReferentMore

/-!
# B007 critic-5 on `ReferentMore`

(1) The non-determination of `Three.followup_not_function_of_warrant_and_own_bits` needs no
withdrawal: on the single family `Γ_W`, the verdict is not a function of the family, its warranted
set and the reply's own warrant bit.
(2) It is a function of the referent's warrant and exclusion: adding the referent restores
determination (the rival account).
-/

set_option autoImplicit false

namespace B007.Critic5Ref

open Organization.Incidence Cascade.Support B007.Referent B007.Referent.Three

/-- **Static.** No `F` of (family, warranted set, own bit) at the one family `Γ_W` reproduces the
follow-up verdict for every reply warranted there. -/
theorem static_not_function :
    ¬ ∃ F : Set St → Set V → Prop → Prop × Prop,
      ∀ a ∈ up R (Γ W), verdict (Q a) (Γ W) = F (Γ W) (up R (Γ W)) (a ∈ up R (Γ W)) := by
  rintro ⟨F, hF⟩
  obtain ⟨⟨-, hA'⟩, ⟨-, hB'⟩, -, -, hyA, hnB, -⟩ := separation
  have h1 := hF _ hA'
  have h2 := hF _ hB'
  rw [eq_true hA'] at h1
  rw [eq_true hB'] at h2
  exact hnB (cast (congrArg Prod.fst (h1.trans h2.symm)) hyA)

/-- **Rival (general, definitional).** For any referent map, the follow-up verdict is the pair
(referent warranted, referent excluded) on the current family; no history is needed. -/
theorem verdict_eq_referent_status {M A B : Type} (Rr : M → B → Prop) (f : A → B) (a : A)
    (Γ' : Set M) :
    verdict (fun m => Rr m (f a)) Γ' = (f a ∈ up Rr Γ', f a ∈ up (fun m c => ¬ Rr m c) Γ') := rfl

end B007.Critic5Ref

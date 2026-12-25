import CascadeMemory.Inquiry.ChangeVersusRevision.PresentSufficiency

/-!
# When the present settles grounds about a past several steps back

`Settles τ A ψ` is the condition under which the present after one step of `τ` determines the effect of a ground `ψ`
about a past in `A` (`present_sufficient_on_grounds_iff'`); for several steps `τ` is the composed law.  If `ψ` is
settled by the first step, it is settled by the two steps together iff the ground that the first step makes of it is
settled by the second (`settles_comp_iff`).  So the condition iterates for a family of grounds whose members are all
settled at each step and which contains the ground that each step makes of each member (`settles_iterate`).  Settling
at every single step is not enough (`settles_not_iterate`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.ChangeVersusRevision

open _root_.Organization.Incidence (exImg)

variable {W : Type} {τ σ : W → W → Prop} {A ψ : Set W}

/-- `ψ` has the same membership at any two predecessors in `A` of a common successor. -/
def Settles (τ : W → W → Prop) (A ψ : Set W) : Prop :=
  ∀ w', ∀ w ∈ A, ∀ v ∈ A, τ w w' → τ v w' → (w ∈ ψ ↔ v ∈ ψ)

/-- The ground about the next time that `ψ` becomes: every predecessor in `A` satisfies `ψ`.  When `τ` settles `ψ`,
accepting `ψ` has the same effect on the present as accepting this (`Histories.Records.R_adm_eq_inter`). -/
def carried (τ : W → W → Prop) (A ψ : Set W) : Set W := {u | A ∩ pred τ u ⊆ ψ}

theorem settles_comp_iff (h : Settles τ A ψ) :
    Settles (Relation.Comp τ σ) A ψ ↔ Settles σ (exImg τ A) (carried τ A ψ) := by
  have key {w u} (hw : w ∈ A) (hu : τ w u) : u ∈ carried τ A ψ ↔ w ∈ ψ :=
    ⟨fun hc => hc ⟨hw, hu⟩, fun hψ v hv => (h u w hw v hv.1 hu hv.2).1 hψ⟩
  constructor
  · rintro hc w' u ⟨w, hw, hu⟩ u' ⟨v, hv, hu'⟩ hs hs'
    rw [key hw hu, key hv hu']
    exact hc w' w hw v hv ⟨u, hu, hs⟩ ⟨u', hu', hs'⟩
  · rintro hc w' w hw v hv ⟨u, hu, hs⟩ ⟨u', hu', hs'⟩
    rw [← key hw hu, ← key hv hu']
    exact hc w' u ⟨w, hw, hu⟩ u' ⟨v, hv, hu'⟩ hs hs'

theorem settles_iterate {Ψ : Set (Set W)} (h : ∀ n, ∀ ψ ∈ Ψ, Settles τ ((exImg τ)^[n] A) ψ)
    (hc : ∀ n, ∀ ψ ∈ Ψ, carried τ ((exImg τ)^[n] A) ψ ∈ Ψ) (k : ℕ) :
    ∀ ψ ∈ Ψ, Settles ((Relation.Comp τ)^[k] Eq) A ψ := by
  induction k generalizing A with
  | zero => rintro ψ - _ w - v - rfl rfl; rfl
  | succ k ih =>
    intro ψ hψ
    rw [Function.iterate_succ_apply']
    exact (settles_comp_iff (h 0 ψ hψ)).2 (ih (fun n => h (n + 1)) (fun n => hc (n + 1)) _ (hc 0 ψ hψ))

theorem settles_not_iterate :
    let τ : Fin 3 → Fin 3 → Prop := fun w w' => w' = ![1, 2, 2] w
    Settles τ Set.univ {0} ∧ ¬ Settles (Relation.Comp τ τ) Set.univ {0} := by
  simp only [Settles, Relation.Comp, Set.mem_univ, Set.mem_singleton_iff, true_imp_iff, exists_eq_left]
  decide

end Cascade.Inquiry.ChangeVersusRevision

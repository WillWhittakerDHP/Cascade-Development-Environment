import CascadeMemory.Inquiry.Revision.Acts
import Cascade.Observation
import Cascade.Agreement
import CascadeMemory.Sufficiency.Descent.RepeatedChanges

/-!
# What must be kept for a declared class of later questions

**1. The canonical record.**  The view `Cascade.Agreement.view ask` of a question language `ask : Q → S → O` is every
answer in the class.  A summary resolves it iff it resolves every question (`resolves_view_iff`), and it is the coarsest
summary that does (`view_coarsest`).

**2. Future answers.**  `Fut act obs Ω` relates two states with the same answers after all words from `Ω`.  It is the
kernel of the map `futMap` (`futMap_eq_iff`), which is the canonical record with the admissible words as questions
(`futMap_eq_view`), and it answers the present question (`futMap_resolves_obs`).

**3. Updating.**  The canonical record resolves its own value after every admissible operation (`futMap_succ`), and
updates itself by a function of the record alone (`futMap_descends`).  On a family closed under the operations, every
exactly self-updating summary that answers the present question refines it (`refines_futMap`), as in Nerode's theorem.

**4. Mixtures of operation classes.**  Future equivalence for `Ω₁ ∪ Ω₂` is the meet of the two separate equivalences iff
every operation of either class preserves that meet (`fut_union_iff`).  If every `Ω₂` operation commutes with every
`Ω₁` operation and respects the kernel of the present answer, future equivalence for `Ω₁` alone suffices
(`fut_union_of_commute`, in `WordsBothPerform.lean`).  In general two states can agree for each class separately and
differ for the union (`Examples.ProductCarrier.separate_not_joint`), and a summary can suffice for each class and not
for the union (`Examples.MixedOperationClasses.lam_separate_not_joint`).

Operations are deterministic and total, `act : S → Op → S`.  Relational operations act in this way on sets of states
(`relational_record`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Retention

open Cascade.Observation
open Cascade.Agreement (view)
open Inquiry.Revision
open Withdrawal.Ledgers.EntryLedger (runOps Fut le_fut fut_act fut_mono)

/-! ## 1. Retention for a declared class of questions -/

section Class
variable {S Q O T : Type}

theorem resolves_view_iff {Γ : Set S} {ask : Q → S → O} {σ : S → T} :
    Resolves Γ σ (view ask) ↔ ∀ q, Resolves Γ σ (ask q) := by
  constructor
  · intro h q m hm m' hm' he
    exact congrFun (h m hm m' hm' he) q
  · intro h m hm m' hm' he
    funext q
    exact h q m hm m' hm' he

theorem view_coarsest {Γ : Set S} {ask : Q → S → O} {σ : S → T} :
    Restates Γ σ (view ask) ↔
      (∀ q, Resolves Γ σ (ask q)) ∧
        ∀ (T' : Type) (σ' : S → T'), (∀ q, Resolves Γ σ' (ask q)) → Resolves Γ σ' σ := by
  rw [restates_iff_coarsest]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨resolves_view_iff.1 h₁, fun T' σ' h => h₂ T' σ' (resolves_view_iff.2 h)⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨resolves_view_iff.2 h₁, fun T' σ' h => h₂ T' σ' (resolves_view_iff.1 h)⟩

end Class

/-! ## 2. The future-answer map and future equivalence -/

section Future
variable {S Op O : Type} {act : S → Op → S} {obs : S → O}

/-- Admissible operation words of a class `Ω`. -/
abbrev Words (Ω : Set Op) := {w : List Op // ∀ o ∈ w, o ∈ Ω}

/-- **The scoped future-answer map**: the answer after every admissible word. -/
def futMap (act : S → Op → S) (obs : S → O) (Ω : Set Op) (s : S) : Words Ω → O :=
  fun w => obs (runOps act s w.1)

theorem futMap_eq_view (Ω : Set Op) :
    futMap act obs Ω = view (fun (w : Words Ω) s => obs (runOps act s w.1)) := rfl

theorem futMap_eq_iff {Ω : Set Op} {s s' : S} :
    futMap act obs Ω s = futMap act obs Ω s' ↔ Fut act obs Ω s s' := by
  constructor
  · intro h w hw; exact congrFun h ⟨w, hw⟩
  · intro h; funext w; exact h w.1 w.2

theorem futMap_resolves_obs (Γ : Set S) (Ω : Set Op) : Resolves Γ (futMap act obs Ω) obs :=
  fun _ _ _ _ h => fut_obs (futMap_eq_iff.1 h)

theorem futMap_succ (Γ : Set S) {Ω : Set Op} {o : Op} (ho : o ∈ Ω) :
    Resolves Γ (futMap act obs Ω) (futMap act obs Ω ∘ fun s => act s o) :=
  fun _ _ _ _ h => futMap_eq_iff.2 (fut_act (futMap_eq_iff.1 h) ho)

theorem futMap_descends {Ω : Set Op} {o : Op} (ho : o ∈ Ω) :
    ∃ F : (Words Ω → O) → Words Ω → O, ∀ s, futMap act obs Ω (act s o) = F (futMap act obs Ω s) :=
  (Cascade.Agreement.respects_iff_descends (fun (w : Words Ω) s => obs (runOps act s w.1)) (act · o)).1
    fun _ _ h w => fut_act (fun w hw => h ⟨w, hw⟩) ho w.1 w.2

theorem refines_futMap {Γ : Set S} {Ω : Set Op} {T : Type} {σ : S → T}
    (hclosed : ∀ o ∈ Ω, ∀ s ∈ Γ, act s o ∈ Γ) (hq : Resolves Γ σ obs)
    (hself : ∀ o ∈ Ω, Resolves Γ σ (σ ∘ fun s => act s o)) :
    Resolves Γ σ (futMap act obs Ω) := by
  intro s hs s' hs' he
  apply futMap_eq_iff.2
  refine le_fut (fun s s' => s ∈ Γ ∧ s' ∈ Γ ∧ σ s = σ s') (fun s s' ⟨h1, h2, h3⟩ => hq s h1 s' h2 h3)
    (fun s s' o ho ⟨h1, h2, h3⟩ => ⟨hclosed o ho s h1, hclosed o ho s' h2, hself o ho s h1 s' h2 h3⟩)
    ⟨hs, hs', he⟩

end Future

/-! ## 4. Mixtures of operation classes -/

section Mixture
variable {S Op O : Type} {act : S → Op → S} {obs : S → O}

theorem fut_union_iff {Ω₁ Ω₂ : Set Op} :
    (∀ s s', Fut act obs (Ω₁ ∪ Ω₂) s s' ↔ Fut act obs Ω₁ s s' ∧ Fut act obs Ω₂ s s') ↔
      ∀ s s' o, o ∈ Ω₁ ∪ Ω₂ → Fut act obs Ω₁ s s' → Fut act obs Ω₂ s s' →
        Fut act obs Ω₁ (act s o) (act s' o) ∧ Fut act obs Ω₂ (act s o) (act s' o) := by
  constructor
  · intro h s s' o ho h₁ h₂
    exact (h _ _).1 (fut_act ((h s s').2 ⟨h₁, h₂⟩) ho)
  · intro h s s'
    refine ⟨fun hu => ⟨fut_mono Set.subset_union_left hu, fut_mono Set.subset_union_right hu⟩,
      fun ⟨h₁, h₂⟩ => ?_⟩
    exact le_fut (fun s s' => Fut act obs Ω₁ s s' ∧ Fut act obs Ω₂ s s')
      (fun s s' hr => fut_obs hr.1) (fun s s' o ho hr => h s s' o ho hr.1 hr.2) ⟨h₁, h₂⟩

theorem fut_union_of_cross {Ω₁ Ω₂ : Set Op}
    (h₁₂ : ∀ o ∈ Ω₁, ∀ s s', Fut act obs Ω₂ s s' → Fut act obs Ω₂ (act s o) (act s' o))
    (h₂₁ : ∀ o ∈ Ω₂, ∀ s s', Fut act obs Ω₁ s s' → Fut act obs Ω₁ (act s o) (act s' o))
    {s s' : S} (h₁ : Fut act obs Ω₁ s s') (h₂ : Fut act obs Ω₂ s s') :
    Fut act obs (Ω₁ ∪ Ω₂) s s' := by
  refine ((fut_union_iff (act := act) (obs := obs) (Ω₁ := Ω₁) (Ω₂ := Ω₂)).2 ?_ s s').2 ⟨h₁, h₂⟩
  rintro s s' o (ho | ho) hs₁ hs₂
  · exact ⟨fut_act hs₁ ho, h₁₂ o ho s s' hs₂⟩
  · exact ⟨h₂₁ o ho s s' hs₁, fut_act hs₂ ho⟩

end Mixture

end Cascade.Observation.Retention

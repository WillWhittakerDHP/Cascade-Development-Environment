import Cascade.Sufficiency
import Cascade.Observation
import Cascade.Substitution
import Cascade.Bracket
import RECOVERIES.«B1-A03».Lead
import Research.Critic1

open B1A03 (spec)


/-!
# B1-A03 critic-1 — checks on the lead's C1, C3, C4

Research Lean, not adopted.  Cascade 1.0.1.
-/

namespace B1A03C1
open Cascade.Answer Cascade.Family Cascade.Observation Cascade.Sufficiency

/-! ## C1. §9.6 replaceability is *pointwise* fibre constancy on the saturated domain -/


/-! ## C3. Without `SuffOn` the updated fields need not form an interval -/


/-! ## C4. The class-relative converse -/
section Bracket
open Cascade.Bracket
variable {M : Type*}


/-- For any class, `Tops (spec Q)` gives exactness for every member of the class. -/
theorem exact_of_tops_spec {Q : Set (M → Prop)} {Γ : Set M} {t : M}
    (h : Tops (spec Q) Γ t) : ∀ q ∈ Q, (∃ m ∈ Γ, q m) ↔ q t :=
  fun q hq => ⟨fun ⟨m, hm, hqm⟩ => h.1 m hm q hq hqm,
    fun hqt => let ⟨m, hm, htm⟩ := h.2; ⟨m, hm, htm q hq hqt⟩⟩

/-- The upper half of `Tops (spec Q)` is free: exactness alone gives it. -/
theorem below_of_exact {Q : Set (M → Prop)} {Γ : Set M} {t : M}
    (h : ∀ q ∈ Q, (∃ m ∈ Γ, q m) ↔ q t) : ∀ m ∈ Γ, spec Q m t :=
  fun m hm q hq hqm => (h q hq).1 ⟨m, hm, hqm⟩

/-- **The class-relative converse holds when the principal up-set of `t` in the class's
specialization relation is itself in the class** (e.g. `Q` closed under arbitrary meets). -/
theorem tops_spec_iff_of_principal {Q : Set (M → Prop)} {Γ : Set M} {t : M}
    (hP : spec Q t ∈ Q) :
    (∀ q ∈ Q, (∃ m ∈ Γ, q m) ↔ q t) ↔ Tops (spec Q) Γ t := by
  refine ⟨fun h => ⟨below_of_exact h, ?_⟩, exact_of_tops_spec⟩
  exact (h _ hP).2 (fun _ _ hx => hx)

/-- **Finite variant**: for a finite family, closure of `Q` under binary meets and the true question
suffices. -/
theorem tops_spec_iff_of_finite {Q : Set (M → Prop)} {Γ : Set M} {t : M} (hΓ : Γ.Finite)
    (htrue : (fun _ => True) ∈ Q) (hmeet : ∀ p ∈ Q, ∀ r ∈ Q, (fun x => p x ∧ r x) ∈ Q) :
    (∀ q ∈ Q, (∃ m ∈ Γ, q m) ↔ q t) ↔ Tops (spec Q) Γ t := by
  refine ⟨fun h => ⟨below_of_exact h, ?_⟩, exact_of_tops_spec⟩
  by_contra hno
  push Not at hno
  have key : ∀ s : Set M, s.Finite → s ⊆ Γ →
      ∃ p ∈ Q, p t ∧ ∀ m ∈ s, ¬ p m := by
    intro s hs
    refine Set.Finite.induction_on _ hs (fun _ => ⟨_, htrue, trivial, fun _ h => h.elim⟩) ?_
    intro a s _ _ ih hsub
    obtain ⟨p, hp, hpt, hps⟩ := ih (fun x hx => hsub (Set.mem_insert_of_mem _ hx))
    have := hno a (hsub (Set.mem_insert _ _))
    simp only [spec, not_forall] at this
    obtain ⟨r, hr, hrt, hra⟩ := this
    refine ⟨fun x => p x ∧ r x, hmeet p hp r hr, ⟨hpt, hrt⟩, ?_⟩
    rintro m (rfl | hm) ⟨hpm, hrm⟩
    · exact hra hrm
    · exact hps m hm hpm
  obtain ⟨p, hp, hpt, hpΓ⟩ := key Γ hΓ subset_rfl
  obtain ⟨m, hm, hpm⟩ := (h p hp).2 hpt
  exact hpΓ m hm hpm

end Bracket
end B1A03C1

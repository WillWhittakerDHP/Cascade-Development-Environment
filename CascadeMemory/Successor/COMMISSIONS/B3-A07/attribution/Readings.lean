import Cascade.Answer.Field
import Cascade.Family
import COMMISSIONS.«B3-A07».attribution.Kinds

/-!
# Intended, installed, observable and warranted readings of one bearer

**B3-A07 research module on locked N-r2.**  Nothing here is adopted.

A *reading frame* puts four maps on a common family of cases of one proposed bearer: what was **intended**
(a plan), what is **installed** (actual organization or condition), what an observer could **observe**, and
the evidence actually **accepted**.  The frame is supplied; the results say what follows once it is.
*Revised after criticism:* acceptance here restricts to cases in which a report is true, so this module models
accepted content, not warrant; a source-reliability parameter or Book I §9.1's two readings of a report would be
needed for warrant.  Several statements below are short consequences of their hypotheses (for instance
`misdesignation_leaves_target_open` is `Field.mono`); they are recorded as named boundaries, not as findings.

1. **A plan can be observed while the installation stays hidden** (`plan_observation_never_settles`).  If every
   observation factors through the plan and the installation is free within each plan fibre, no restriction
   by observation outcomes ever determines the installation.  The positive converse needs a supplied
   conformance law and an observation that separates plans (`conformance_law_settles`).
2. **A criterion of acceptable performance is not a membership condition** (`criterion_as_admission`).  Used as
   a question, conformance can be determined *no* by evidence; used to admit cases, it makes conformance
   vacuously determined and turns the same evidence into an empty family.
3. **An accurate report about the wrong candidate warrants nothing about the target**
   (`misdesignation_leaves_target_open`), and anchoring the report to the target is what makes it bear on the
   target (`anchored_report_settles`).  Report accuracy, designation and the target's condition are three
   separately variable attributions.
4. **Intended and installed organization as kinds.**  The intended/installed pair is a joint attribution;
   whether the installation is derivable from the plan is a property of the admitted family
   (`installed_derivable_iff_not_free`), and accepting a conformance law is the evidence that creates the
   derivation (`law_creates_derivation`).
-/

set_option autoImplicit false

namespace CascadeResearch.A07

open Cascade.Answer Cascade.Family

section Frame
variable {M P X O : Type}

/-- **A plan observed, an installation hidden.** -/
theorem plan_observation_never_settles (Γ : Set M) (plan : M → P) (inst : M → X) (obs : M → O) (g : P → O)
    (hobs : ∀ m ∈ Γ, obs m = g (plan m))
    (hfree : ∀ m ∈ Γ, ∃ m' ∈ Γ, plan m' = plan m ∧ inst m' ≠ inst m) (U : Set O)
    (hne : (restrict Γ fun m => obs m ∈ U).Nonempty) :
    Field.Underdetermined (restrict Γ fun m => obs m ∈ U) inst := by
  obtain ⟨m, hm, hU⟩ := hne
  obtain ⟨m', hm', ep, ne⟩ := hfree m hm
  refine ⟨m, ⟨hm, hU⟩, m', ⟨hm', ?_⟩, ne.symm⟩
  show obs m' ∈ U
  rw [hobs m' hm', ep, ← hobs m hm]; exact hU

/-- **A conformance law and a plan-separating observation settle the installation.** -/
theorem conformance_law_settles (Γ : Set M) (plan : M → P) (inst : M → X) (obs : M → O) (h : P → X)
    (hlaw : ∀ m ∈ Γ, inst m = h (plan m)) (hsep : ∀ m ∈ Γ, ∀ m' ∈ Γ, obs m = obs m' → plan m = plan m')
    (o : O) (hne : (restrict Γ fun m => obs m = o).Nonempty) :
    ∃ x, Field.Determined (restrict Γ fun m => obs m = o) inst x := by
  obtain ⟨m, hm, ho⟩ := hne
  refine ⟨inst m, ⟨⟨m, hm, ho⟩, fun m' ⟨hm', ho'⟩ => ?_⟩⟩
  rw [hlaw m' hm', hlaw m hm, hsep m' hm' m hm (ho'.trans ho.symm)]

end Frame

/-! ## Criterion as question, criterion as admission -/

section Criterion
variable {M : Type}

/-- **Admission manufactures conformance.**  Asked as a question over all cases, evidence `E` that excludes
conformance determines *no*; imposed as admission, conformance is vacuously determined on what remains and the
same evidence empties the family. -/
theorem criterion_as_admission (Γ : Set M) (κ : M → Bool) (E : M → Prop)
    (hE : ∀ m ∈ Γ, E m → κ m = false) (hne : (restrict Γ E).Nonempty) :
    Field (restrict Γ E) κ = {false} ∧ Field (restrict Γ fun m => κ m = true) κ ⊆ {true} ∧
      restrict (restrict Γ fun m => κ m = true) E = ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · ext b
    constructor
    · rintro ⟨m, ⟨hm, he⟩, rfl⟩; exact hE m hm he
    · intro hb
      rw [Set.mem_singleton_iff] at hb; subst hb
      obtain ⟨m, hm, he⟩ := hne
      exact ⟨m, ⟨hm, he⟩, hE m hm he⟩
  · rintro _ ⟨m, ⟨-, hk⟩, rfl⟩; exact hk
  · ext m
    constructor
    · rintro ⟨⟨hm, hk⟩, he⟩
      rw [hE m hm he] at hk
      exact absurd hk (by decide)
    · intro h; exact h.elim

end Criterion

/-! ## Accurate reports and their subjects -/

section Report
variable {M C : Type}

/-- Accept a report that the candidate it concerns has value `v`, with the report's subject `about m` open. -/
def acceptAbout (Γ : Set M) (about : M → C) (val : M → C → Bool) (v : Bool) : Set M :=
  restrict Γ fun m => val m (about m) = v

/-- **An accurate report about the wrong candidate leaves the target open.**  If, among accepted cases in which
the report concerns another candidate, the target's value varies, the target remains underdetermined. -/
theorem misdesignation_leaves_target_open (Γ : Set M) (about : M → C) (val : M → C → Bool) (v : Bool) (t : C)
    (h : Field.Underdetermined (restrict (acceptAbout Γ about val v) fun m => about m ≠ t) fun m => val m t) :
    Field.Underdetermined (acceptAbout Γ about val v) fun m => val m t := by
  obtain ⟨m₁, h₁, m₂, h₂, ne⟩ := h
  exact ⟨m₁, h₁.1, m₂, h₂.1, ne⟩

/-- **Anchoring the report to the target settles it.** -/
theorem anchored_report_settles (Γ : Set M) (about : M → C) (val : M → C → Bool) (v : Bool) (t : C)
    (hne : (restrict (acceptAbout Γ about val v) fun m => about m = t).Nonempty) :
    Field.Determined (restrict (acceptAbout Γ about val v) fun m => about m = t) (fun m => val m t) v :=
  ⟨hne, fun m ⟨⟨_, hv⟩, ha⟩ => by rw [← ha]; exact hv⟩

/-- **A concrete instance**: two valves, a reliable report that one was open, target valve `0`.  With the
report's subject open, the target's condition is open; anchored to the target it is determined; anchored to
the other valve it is open. -/
def valveCases : Set (Fin 2 × (Fin 2 → Bool)) := Set.univ

theorem two_valves :
    Field.Underdetermined (acceptAbout valveCases Prod.fst (fun m => m.2) true) (fun m => m.2 0) ∧
      Field.Determined (restrict (acceptAbout valveCases Prod.fst (fun m => m.2) true) fun m => m.1 = 0)
        (fun m => m.2 0) true ∧
      Field.Underdetermined (restrict (acceptAbout valveCases Prod.fst (fun m => m.2) true) fun m => m.1 = 1)
        (fun m => m.2 0) := by
  refine ⟨⟨(1, fun _ => true), ⟨trivial, rfl⟩, (1, fun i => i == 1), ⟨trivial, rfl⟩, by decide⟩,
    anchored_report_settles _ _ _ _ _ ⟨(0, fun _ => true), ⟨trivial, rfl⟩, rfl⟩,
    ⟨(1, fun _ => true), ⟨⟨trivial, rfl⟩, rfl⟩, (1, fun i => i == 1), ⟨⟨trivial, rfl⟩, rfl⟩, by decide⟩⟩

end Report

/-! ## Intended and installed as attributions -/

section Kinds
variable {M P X : Type}

theorem installed_derivable_iff_not_free (Γ : Set M) (plan : M → P) (inst : M → X) :
    Cascade.Observation.Resolves Γ plan inst ↔ ¬ FreeOf Γ inst plan := by
  rw [freeOf_iff_not_resolves, not_not]

/-- **Accepting a conformance law is the evidence that creates the derivation.** -/
theorem law_creates_derivation (Γ : Set M) (plan : M → P) (inst : M → X) (h : P → X) :
    Cascade.Observation.Resolves (restrict Γ fun m => inst m = h (plan m)) plan inst :=
  fun m hm m' hm' e => by rw [hm.2, hm'.2, e]

end Kinds

end CascadeResearch.A07

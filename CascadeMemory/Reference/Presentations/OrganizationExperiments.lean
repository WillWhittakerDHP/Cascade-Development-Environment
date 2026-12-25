import CascadeMemory.Inquiry.DisturbingTests.AdaptivePlans
import CascadeMemory.Reference.Presentations.DependentCarrier

/-!
# Experiments on candidates with different organizations

Each organization has its own experiments, readings and effects on its own configurations.  With a set of admitted
cases and an interpreted question (`IQ`) as target, the adaptive plans of `AdaptivePlans` apply to the dependent
carrier.  If a map of configurations matches one organization's experiments with another's, and a case of the first and
its image are both admitted, no adaptive plan identifies the organization (`not_adaptive_organization`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Presentations.DependentCarrier
open Cascade.Inquiry.DisturbingTests.AdaptivePlans

variable {P : Pres} {E Y : Type}

/-- For each organization, the experiments available on it (`none` where there is no such experiment), each with
its reading of a configuration and the configuration it leaves. -/
abbrev Experiments (P : Pres) (E Y : Type) := (o : P.O) → E → Option (P.Cfg o → Y × P.Cfg o)

/-- An unavailable experiment reads `none` and changes nothing.  No experiment changes the organization. -/
def Experiments.model (S : Experiments P E Y) : Model P.Case E (Option Y) where
  read e x := (S x.1 e).map fun g => (g x.2).1
  effect e x := ⟨x.1, (S x.1 e).elim x.2 fun g => (g x.2).2⟩

theorem Experiments.run_eq (S : Experiments P E Y) {o o' : P.O} (φ : P.Cfg o → P.Cfg o')
    (h : ∀ e, (S o e).map (fun g f => (g f).map id φ) = (S o' e).map fun g f => g (φ f))
    (t : Tree E (Option Y)) (f : P.Cfg o) : S.model.run t ⟨o, f⟩ = S.model.run t ⟨o', φ f⟩ := by
  induction t generalizing f with
  | done => rfl
  | ask e k ih =>
    have he := h e
    simp only [Model.run, Experiments.model] at ih ⊢
    cases h1 : S o e <;> cases h2 : S o' e <;> simp only [h1, h2, Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq] at he
    · simp [ih]
    · have := congrFun he f
      simp only [← this, Option.map_some, Option.elim_some, Prod.map_fst, Prod.map_snd, id, ih]

theorem Experiments.not_adaptive_organization (S : Experiments P E Y) {Γ : Set P.Case} {o o' : P.O} (ho : o ≠ o')
    (φ : P.Cfg o → P.Cfg o') (h : ∀ e, (S o e).map (fun g f => (g f).map id φ) = (S o' e).map fun g f => g (φ f))
    {f : P.Cfg o} (hf : ⟨o, f⟩ ∈ Γ) (hf' : ⟨o', φ f⟩ ∈ Γ) :
    ¬ S.model.adaptive (disagreements (· ∈ Γ) Sigma.fst) :=
  fun ⟨t, ht⟩ => ht _ _ ⟨hf, hf', ho⟩ (S.run_eq φ h t f)

end Cascade.Reference.Presentations.DependentCarrier

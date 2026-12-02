import Cascade.Family
import Cascade.Alternatives
import Combined.Fitting

/-!
# Cascade.Family.Fitting — generic consumers of declared families: future behaviour, restriction and expansion

* **Future behaviour.**  A consumer that wants future answers supplies a transition contract
  `next : M → Set M` (possible next situations).  The future question `q` is then answered over
  the expanded family (`future_field`).  Present answers survive if every present completion has a successor
  (`present_preserved`); without that premise a present answer can silently change
  (`Cascade.Family.expand_needs_premise`).  Different contracts give different future answers on the same
  present family (`future_needs_contract`; for a single present world with functional transitions,
  and a gate that holds after one transition and fails after the other, see
  `Combined.future_needs_transitions`).
* **Observations and laws** restrict the family (`Cascade.Family.restrict`; field shrinks,
  `Cascade.Family.restrict_field_sub`); **definitions** expand it, conservatively only under the
  every-completion-expands premise (`Cascade.Family.expand_field`).
* **Organization and present state are not orthogonal in general.**  With
  organization-free constraints the stand-in's (organization, world) family is a product
  (`product_of_orgFree`); an organization-dependent constraint can correlate them (this is not
  stated as a theorem here).
-/

namespace Cascade.Family.Fitting
open Cascade Cascade.Answer Cascade.Family Cascade.Alternatives

variable {M A : Type}

/-- The future answer field under a supplied transition contract. -/
theorem future_field (Γ : Set M) (next : M → Set M) (q : M → A) (a : A) :
    a ∈ Cascade.Answer.Field (expand Γ next) (q ∘ Prod.snd) ↔ ∃ m ∈ Γ, ∃ m' ∈ next m, q m' = a := by
  simp only [Cascade.Answer.Field, expand, Set.mem_image, Set.mem_ofPred_eq, Function.comp, Prod.exists]
  constructor
  · rintro ⟨m, m', ⟨hm, hm'⟩, rfl⟩; exact ⟨m, hm, m', hm', rfl⟩
  · rintro ⟨m, hm, m', hm', rfl⟩; exact ⟨m, m', ⟨hm, hm'⟩, rfl⟩

/-- Present answers survive the move to (present, next) pairs if no completion is blocked. -/
theorem present_preserved (Γ : Set M) (next : M → Set M) (h : ∀ m ∈ Γ, (next m).Nonempty)
    (q : M → A) : Cascade.Answer.Field (expand Γ next) (q ∘ Prod.fst) = Cascade.Answer.Field Γ q :=
  expand_field h q

/-- **The transition contract is indispensable**: on one present family, two contracts give
different future fields for the same question. -/
theorem future_needs_contract :
    ∃ (Γ : Set Bool) (next₁ next₂ : Bool → Set Bool),
      Cascade.Answer.Field (expand Γ next₁) (id ∘ Prod.snd) ≠ Cascade.Answer.Field (expand Γ next₂) (id ∘ Prod.snd) := by
  refine ⟨{true}, fun _ => {true}, fun _ => {false}, fun h => ?_⟩
  have : true ∈ Cascade.Answer.Field (expand ({true} : Set Bool) (fun _ => {true})) (id ∘ Prod.snd) :=
    ⟨(true, true), ⟨rfl, rfl⟩, rfl⟩
  rw [h] at this
  obtain ⟨⟨a, b⟩, ⟨_, hb⟩, he⟩ := this
  simp only [Set.mem_singleton_iff] at hb
  simp [hb] at he

/-- With organization-free constraints, organization and world vary independently. -/
theorem product_of_orgFree (I : Input) (Os : List Org) (hI : InputOrgFree I) :
    Cascade.Alternatives.Γ I Os = {O | O ∈ Os} ×ˢ {W | Admissible I W} := by
  ext ⟨O, W⟩
  simp only [Cascade.Alternatives.Γ, Set.mem_prod, Set.mem_ofPred_eq]
  exact and_congr_right fun _ => admissible_withOrg I O hI W

end Cascade.Family.Fitting
